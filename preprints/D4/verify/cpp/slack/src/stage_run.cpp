// The stage processes of step 26 (portable_stage.py STAGE --out DIR and portable_shared00.py --out DIR). A stage that is
// not ported fails closed.
#include <sys/time.h>
#include <unistd.h>

#include <cmath>
#include <ctime>
#include <functional>
#include <iostream>

#include "chain.hpp"
#include "layers.hpp"
#include "pyerr.hpp"
#include "shared00.hpp"
#include "stage_model.hpp"
#include "stages.hpp"
#include "util.hpp"

namespace d4s {

namespace {
std::string counts_text() {
    const tcheck::Counts& c = rounding_counts();
    return "{'boxes': " + std::to_string(c.boxes) + ", 'gram_drops': " + std::to_string(c.gram_drops) + ", 'splits': " + std::to_string(c.splits) + "}";
}

// datetime.now(timezone.utc).isoformat()
std::string utc_iso() {
    struct timeval tv;
    gettimeofday(&tv, nullptr);
    struct tm tmv;
    time_t secs = tv.tv_sec;
    gmtime_r(&secs, &tmv);
    char buffer[64];
    std::snprintf(buffer, sizeof buffer, "%04d-%02d-%02dT%02d:%02d:%02d.%06d+00:00", tmv.tm_year + 1900, tmv.tm_mon + 1, tmv.tm_mday, tmv.tm_hour, tmv.tm_min, tmv.tm_sec,
                  (int)tv.tv_usec);
    return buffer;
}

void write_json(const std::string& path, const js::Value& v) {
    js::DumpOptions o;
    o.indent = 2;
    util::write_file(path, js::dump(v, o) + "\n");
}

// portable_stage.run for the stages with rounding instrumentation: launch.json, the stage, rounding.json, terminal.json
int portable_stage(const std::string& stage, const std::string& out, const std::function<std::string(const std::string&)>& body) {
    util::mkdir_new(out);
    js::Value launch = js::Value::object();
    js::Value command = js::Value::array();
    for (const char* a : {"check_d4_slack", "--stage", stage.c_str(), "--out", out.c_str()}) command.push(js::Value::str(a));
    launch.set("command", command);
    launch.set("pid", js::Value::integer((long long)getpid()));
    launch.set("started_utc", js::Value::str(utc_iso()));
    launch.set("stage", js::Value::str(stage));
    write_json(util::join(out, "launch.json"), launch);
    const double start = util::now();
    std::cout << body(out) << std::endl;
    const tcheck::Counts& c = rounding_counts();
    if (!(c.boxes > 0 && c.splits > 0)) throw py::AssertionError("");
    js::Value counts = js::Value::object();
    counts.set("boxes", js::Value::integer(c.boxes));
    counts.set("gram_drops", js::Value::integer(c.gram_drops));
    counts.set("splits", js::Value::integer(c.splits));
    write_json(util::join(out, "rounding.json"), counts);
    js::Value terminal = js::Value::object();
    terminal.set("status", js::Value::str("PASS"));
    terminal.set("stage", js::Value::str(stage));
    terminal.set("seconds", js::Value::real(util::now() - start));
    terminal.set("completed_utc", js::Value::str(utc_iso()));
    write_json(util::join(out, "terminal.json"), terminal);
    std::cout << "PORTABLE STAGE PASS " << stage << " " << js::py_repr(js::Value::real(util::now() - start)) << std::endl;
    return 0;
}
}  // namespace

int run_stage(const std::string& name, const std::string& out_dir) {
    if (name == "shared00") {
        // portable_shared00.py: out.mkdir(parents=True, exist_ok=False), then shared00.run(out, True)
        const double start = util::now();
        util::mkdir_new(out_dir);
        std::cout << shared00_run(out_dir) << std::endl;
        const tcheck::Counts& c = rounding_counts();
        if (!(c.boxes > 0 && c.splits > 0)) throw py::AssertionError("rounding instrumentation missed the checkers");
        char buffer[32];
        std::snprintf(buffer, sizeof buffer, "%.1f", std::round((util::now() - start) * 10.0) / 10.0);
        std::cout << "PORTABLE SHARED00 PASS " << counts_text() << " " << buffer << std::endl;
        return 0;
    }
    if (name == "residuals") return portable_stage(name, out_dir, [](const std::string& out) { return residuals_run(out); });
    if (name == "contacts") return portable_stage(name, out_dir, [](const std::string& out) { return contacts_run(out); });
    if (name == "graph-anchor") return portable_stage(name, out_dir, [](const std::string& out) { return price::joint_run(out, true, "gate-1"); });
    throw py::RuntimeError("stage " + name + " is not ported yet");
}

}  // namespace d4s
