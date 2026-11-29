// Port of work/active/g-aa0defb93b9f/d4/cc27-mid/schur/fixed-receipt-5491/assemble_fixed.py (the functions
// that step 26 executes: unique/read, matches_manifest, check_receipts, exact_inputs, kernel_data,
// count_floor, with_coupled, maximum, describe, typed_refinement, apply_split) and price.py solve_range.
// `read` here is the relocated reader (reassemble_d4.relocate), because every step 26 process patches
// assemble_fixed.read with it.
#include <algorithm>

#include "assemble.hpp"
#include "d4common.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "slack.hpp"
#include "typed.hpp"
#include "util.hpp"

namespace d4s {

namespace os = d4::os;

const Q GATE(1, 1000000000000000L);

namespace {
bool truthy(const js::Value& v) {
    switch (v.k) {
        case js::Kind::Null: return false;
        case js::Kind::Bool: return v.b;
        case js::Kind::Int: return v.num != "0";
        case js::Kind::Float: return v.f != 0.0;
        case js::Kind::Str: return !v.s.empty();
        case js::Kind::Array: return !v.arr.empty();
        case js::Kind::Object: return !v.keys.empty();
    }
    return false;
}

bool eq_str(const js::Value& v, const char* s) { return js::equal(v, js::Value::str(s)); }
bool eq_int(const js::Value& v, long long n) { return js::equal(v, js::Value::integer(n)); }
bool int_in(const js::Value& v, long long lo, long long hi) {
    if (!v.is_int()) return false;
    Q x = d4::fraction_of_int(v);
    return Q((long)lo) <= x && x <= Q((long)hi);
}

size_t count_substr(const std::string& text, const std::string& needle) {
    size_t n = 0, pos = 0;
    while ((pos = text.find(needle, pos)) != std::string::npos) {
        n++;
        pos += needle.size();
    }
    return n;
}

Q qmax(const std::vector<Q>& v) {
    if (v.empty()) throw py::ValueError("max() arg is an empty sequence");
    Q m = v[0];
    for (size_t i = 1; i < v.size(); i++)
        if (v[i] > m) m = v[i];
    return m;
}

// matches_manifest(relative, entry)
void matches_manifest(const std::string& relative, const js::Value& entry) {
    const Paths& P = paths();
    std::string path = pjoin(P.package, relative);
    std::string data = util::read_file(path);
    bool ok = eq_str(entry.at("canonical"), relative_to(path, P.root).c_str()) && entry.at("bytes").is_int() &&
              eq_int(entry.at("bytes"), (long long)data.size()) && eq_str(entry.at("sha256"), util::sha256_hex(data).c_str());
    require_t(ok, "canonical input changed since the sealed replay: " + relative);
}

js::Value one_pair(long long a, long long b) {
    js::Value v = js::Value::array();
    v.push(js::Value::integer(a));
    v.push(js::Value::integer(b));
    return v;
}
}  // namespace

// The Python verifier files of the November 24 package copy. The sealed MANIFEST.json records their size and SHA-256, and the checker
// used to hash the copies and compare. The copies are gone, so the checker compares the recorded entry with the size and digest that
// the files had.
namespace {
struct FormerInput {
    const char* relative;
    long long bytes;
    const char* sha256;
};
const FormerInput FORMER_INPUTS[] = {
    {"verify/assemble.py", 13606, "073fba15efd3f364d3d2ba3f15be838e9133687dd70329c13cfdc43ed53c6c83"},
    {"verify/order_stat/verify_order_stat.py", 29210, "3d5aee01b7b42732820f7e411362a17ba79b7b5e803a4824cc3881e135eec8c4"},
    {"verify/truncated_cell/verify_typed.py", 24692, "07659dcfc2bd7d372b969d988a1d54427ea040338cefba509987ad811314d25d"},
    {"verify/truncated_cell/counts.py", 567, "323b0250c46d39f3b9a896b3b8e8a9b7e00130ee1ec20e7325195b22dd434c94"},
    {"verify/truncated_cell/exact.py", 9837, "5b966b80f252d3279e01649c7c59e2b9d661f6c3101286ff549b21bb19991434"},
    {"verify/truncated_cell/geom.py", 2216, "0925fd65fb2268625f4b326c1f90324d688dda26f45035e2719a999048714b0c"},
    {"verify/truncated_cell/bern.py", 8438, "cc84eb991cc864dff1633f257b006df14a23e0abaf3986ae885a730a1d0e7679"},
};
}  // namespace

void matches_former_input(const js::Value& entry, const std::string& relative) {
    for (const FormerInput& f : FORMER_INPUTS) {
        if (relative != f.relative) continue;
        bool ok = eq_str(entry.at("canonical"), ("work/d4/simplified-truncated-voronoi/package/" + relative).c_str()) && entry.at("bytes").is_int() &&
                  eq_int(entry.at("bytes"), f.bytes) && eq_str(entry.at("sha256"), f.sha256);
        require_t(ok, "canonical input changed since the sealed replay: " + relative);
        return;
    }
    throw py::KeyError(relative);
}

// ---------------------------------------------------------------- price.py
std::pair<std::vector<Q>, int> solve_range(const Matrix& matrix, const std::vector<Q>& rhs) {
    size_t width = rhs.size();
    bool ok = matrix.size() == width;
    for (const auto& row : matrix) ok = ok && row.size() == width;
    require_t(ok, "invalid bordered-system widths");
    Matrix augmented;
    for (size_t i = 0; i < width; i++) {
        std::vector<Q> row = matrix[i];
        row.push_back(rhs[i]);
        augmented.push_back(row);
    }
    std::vector<size_t> pivots;
    for (size_t col = 0; col < width; col++) {
        size_t top = pivots.size();
        size_t pivot = width;
        for (size_t row = top; row < width; row++)
            if (!augmented[row][col].is_zero()) {
                pivot = row;
                break;
            }
        if (pivot == width) continue;
        std::swap(augmented[top], augmented[pivot]);
        Q divisor = augmented[top][col];
        for (Q& entry : augmented[top]) entry = entry / divisor;
        for (size_t row = 0; row < width; row++) {
            if (row == top) continue;
            Q factor = augmented[row][col];
            if (factor.is_zero()) continue;
            for (size_t k = 0; k < augmented[row].size(); k++) augmented[row][k] = augmented[row][k] - factor * augmented[top][k];
        }
        pivots.push_back(col);
    }
    bool zero_rows = true;
    for (size_t row = pivots.size(); row < width; row++)
        for (const Q& entry : augmented[row])
            if (!entry.is_zero()) zero_rows = false;
    require_t(zero_rows, "z is not in the range of A[0]");
    std::vector<Q> vector(width, Q(0));
    for (size_t row = 0; row < pivots.size(); row++) vector[pivots[row]] = augmented[row].back();
    bool same = true;
    for (size_t i = 0; i < width; i++) same = same && dot(matrix[i], vector) == rhs[i];
    require_t(same, "exact range solution did not reconstruct z");
    return {vector, (int)pivots.size()};
}

// ---------------------------------------------------------------- assemble_fixed.py
Receipts check_receipts(const std::string& run, const std::string& envelope) {
    const Paths& P = paths();
    js::Value job = read_relocated(util::join(run, "job.json"));
    require_t(eq_str(job.at("owner"), "p-c03d6a13191b") && eq_str(job.at("fleet"), "f-1a298d32a872") && eq_str(job.at("goal"), "g-aa0defb93b9f") &&
                  eq_str(job.at("status"), "PASS") && job.at("child_returncode").is_int() && eq_int(job.at("child_returncode"), 0) &&
                  job.at("reason").is_null() && !truthy(job.at("signal_errors")) && !truthy(job.at("unresolved_pids")),
              "coordinator replay lacks a clean terminal receipt");
    std::string log = util::read_file(util::join(run, "run.log"));
    for (const char* marker : {"D4 VERIFICATION: PASS", "D4 OLD/NEW EXACT ASSEMBLY: PASS"})
        require_t(count_substr(log, marker) == 1, std::string("missing or repeated coordinator PASS marker: ") + marker);
    std::string checks = util::join(run, "checks");
    std::string old_dir = util::join(checks, "old"), new_dir = util::join(checks, "new");
    std::string previous = util::join(P.old, "replay-run/checks/COMPARISON.json");
    require_t(util::read_file(util::join(checks, "COMPARISON.json")) == util::read_file(previous), "author/coordinator comparison differs");
    js::Value comparison = read_relocated(util::join(checks, "COMPARISON.json"));
    require_t(eq_str(comparison.at("status"), "PASS") && eq_str(comparison.at("binding_class"), "M=27") && comparison.at("binding_a").is_int() &&
                  eq_int(comparison.at("binding_a"), 23) && comparison.at("unchanged_fresh_receipts_reused").is_int() &&
                  eq_int(comparison.at("unchanged_fresh_receipts_reused"), 42),
              "unexpected replay comparison");
    js::Value manifest = read_relocated(util::join(checks, "MANIFEST.json"));
    {
        js::Value overlay = js::Value::array();
        overlay.push(js::Value::str("data/order_stat/CC27_mid.json"));
        overlay.push(js::Value::str("data/recorded.json"));
        require_t(js::equal(manifest.at("candidate"), js::Value::str(envelope)) && js::equal(manifest.at("overlay"), overlay), "wrong replay overlay");
    }
    const js::Value& inputs = manifest.at("canonical_inputs");
    std::vector<CheckedFile> files = checked_files(old_dir);
    {
        std::vector<CheckedFile> other = checked_files(new_dir);
        bool same = other.size() == files.size();
        for (size_t i = 0; same && i < files.size(); i++)
            same = files[i].folder == other[i].folder && files[i].name == other[i].name && files[i].suffix == other[i].suffix;
        require_t(same, "inconsistent receipt sets");
    }
    // scratch = Path(read(new/.../CC27_mid.verified.json)["cert"]).parents[2]
    std::string scratch;
    {
        js::Value cc = read_relocated(util::join(new_dir, "order_stat/CC27_mid.verified.json"));
        const js::Value& cert = cc.at("cert");
        if (!cert.is_str()) throw py::TypeError("expected str, bytes or os.PathLike object");
        std::vector<std::string> parts = pparts(cert.s);
        bool absolute = !cert.s.empty() && cert.s[0] == '/';
        if (parts.size() < 3 + (absolute ? 0u : 1u) && absolute == false) throw py::IndexError("3");
        if (parts.size() < 3) throw py::IndexError("3");
        std::vector<std::string> keep(parts.begin(), parts.end() - 3);
        std::string s = absolute ? "/" : "";
        for (size_t i = 0; i < keep.size(); i++) s += (i ? "/" : "") + keep[i];
        scratch = s.empty() ? "." : s;
        std::vector<std::string> run_parts = pparts(run);
        run_parts.push_back("tmp");
        std::vector<std::string> scratch_parent(keep.begin(), keep.empty() ? keep.end() : keep.end() - 1);
        std::string name = keep.empty() ? "" : keep.back();
        const std::string want_prefix = "cc27-replay-";
        require_t(absolute && scratch_parent == run_parts && name.compare(0, want_prefix.size(), want_prefix) == 0, "unexpected coordinator receipt source");
    }
    for (const CheckedFile& f : files) {
        std::string relative = pjoin(f.folder, f.name + f.suffix);
        std::string data_relative = pjoin("data", relative);
        matches_manifest(data_relative, inputs.at(data_relative));
        js::Value old_receipt = read_relocated(util::join(old_dir, f.folder + "/" + f.name + ".verified.json"));
        js::Value new_receipt = read_relocated(util::join(new_dir, f.folder + "/" + f.name + ".verified.json"));
        const js::Value* os_ = old_receipt.get("status");
        const js::Value* ns_ = new_receipt.get("status");
        bool status_ok = os_ && ns_ && js::equal(*os_, *ns_) && eq_str(*ns_, "PASS");
        // old_receipt.pop("cert") == str(DATA / relative) and new_receipt.pop("cert") == str(scratch / "data" / relative)
        bool cert_ok = false;
        if (status_ok) {
            js::Value oc = old_receipt.at("cert");
            old_receipt.erase("cert");
            js::Value nc = new_receipt.at("cert");
            new_receipt.erase("cert");
            cert_ok = js::equal(oc, js::Value::str(pjoin(P.data, relative))) && js::equal(nc, js::Value::str(pjoin(pjoin(scratch, "data"), relative)));
        }
        require_t(status_ok && cert_ok, "receipt source/status mismatch: " + f.name);
        std::string log_name = f.folder == "families" ? f.name : "order_stat_" + f.name;
        legacy::check_log(old_dir, log_name);
        legacy::check_log(new_dir, log_name);
        if (f.name != "CC27_mid")
            require_t(js::equal(old_receipt, new_receipt) &&
                          util::read_file(util::join(old_dir, "logs/" + log_name + ".log")) == util::read_file(util::join(new_dir, "logs/" + log_name + ".log")),
                      "changed supposedly identical receipt: " + f.name);
        if (f.folder == "families") {
            size_t cut = f.name.rfind('a');
            long count = std::stol(f.name.substr(cut + 1));
            long size = f.name.compare(0, 5, "G25w_") == 0 ? 25 : 26;
            const js::Value &M = old_receipt.at("M"), &cls = old_receipt.at("cls"), &vectors = old_receipt.at("vectors");
            bool ok = M.is_int() && cls.is_array();
            if (ok)
                for (const js::Value& v : cls.arr) ok = ok && v.is_int();
            ok = ok && vectors.is_array() && vectors.arr.size() == 1;
            if (ok) {
                if (!vectors.arr[0].is_array()) throw py::TypeError("vector is not iterable");
                for (const js::Value& v : vectors.arr[0].arr) ok = ok && int_in(v, 0, size);
            }
            js::Value want = js::Value::array();
            want.push(one_pair(count, size - count));
            ok = ok && js::equal(vectors, want);
            require_t(ok, "nonintegral or wrong typed counts: " + f.name);
        } else {
            bool ok = true;
            for (const js::Value* receipt : {&old_receipt, &new_receipt})
                for (const char* key : {"D", "r"}) ok = ok && int_in(receipt->at(key), 0, 40);
            require_t(ok, "invalid kernel degrees");
        }
    }
    matches_manifest("data/recorded.json", inputs.at("data/recorded.json"));
    for (const char* name : {"assemble.py", "order_stat/verify_order_stat.py", "truncated_cell/verify_typed.py", "truncated_cell/counts.py",
                             "truncated_cell/exact.py", "truncated_cell/geom.py"}) {
        std::string relative = pjoin("verify", name);
        matches_former_input(inputs.at(relative), relative);
    }
    js::Value original = read_relocated(P.cert), candidate = read_relocated(envelope);
    {
        const js::Value& bounds = candidate.at("bounds");
        if (!bounds.is_array()) throw py::TypeError("bounds is not a list");
        for (const js::Value& row : bounds.arr)
            for (const char* key : {"lo", "hi", "m"}) d4::parse_exact_rational(row.at(key), key);
    }
    std::vector<Q> new_charges = compare_certs(original, candidate).second;
    js::Value cc_receipt = read_relocated(util::join(new_dir, "order_stat/CC27_mid.verified.json"));
    js::Value old_cc_receipt = read_relocated(util::join(old_dir, "order_stat/CC27_mid.verified.json"));
    for (const char* key : {"D", "r", "t", "dmax", "theta"})
        require_t(js::equal(cc_receipt.at(key), old_cc_receipt.at(key)), std::string("changed CC27_mid ") + key);
    {
        const js::Value& bounds = cc_receipt.at("bounds");
        if (!bounds.is_array()) throw py::TypeError("bounds is not a list");
        bool same = bounds.arr.size() == INTERVALS.size() && new_charges.size() == INTERVALS.size();
        std::vector<std::tuple<Q, Q, Q>> parsed;
        for (const js::Value& row : bounds.arr) {
            Q lo = d4::parse_exact_rational(row.at("lo"), "lo"), hi = d4::parse_exact_rational(row.at("hi"), "hi");
            const js::Value& alpha = row.at("alpha");
            (void)alpha;
            Q m = d4::parse_exact_rational(row.at("m"), "m");
            parsed.push_back({lo, hi, m});
        }
        for (size_t i = 0; same && i < parsed.size(); i++)
            same = std::get<0>(parsed[i]) == std::get<0>(INTERVALS[i]) && std::get<1>(parsed[i]) == std::get<1>(INTERVALS[i]) &&
                   eq_str(bounds.arr[i].at("alpha"), std::get<2>(INTERVALS[i]).c_str()) && std::get<2>(parsed[i]) == new_charges[i];
        std::string cc_log = util::read_file(util::join(new_dir, "logs/order_stat_CC27_mid.log"));
        same = same && cc_log.find("[PASS] exact rational LDL^T PSD checks") != std::string::npos;
        require_t(same, "new CC27_mid receipt does not match the three tuned charges");
    }
    return Receipts{old_dir, new_dir, original, candidate, comparison};
}

ExactInputs exact_inputs(const std::string& old_dir) {
    const Paths& P = paths();
    const Q near = d4::assemble::R_N(), compact = d4::assemble::R_1(), shell = d4::assemble::R_2(), far = d4::assemble::D_STAR();
    const Q low(2);
    require_t(far * far > Q(6), "radial envelope does not cover the shell");
    std::vector<std::pair<std::string, Q>> typed;
    auto typed_of = [&](const std::string& key) -> const Q& {
        for (const auto& kv : typed)
            if (kv.first == key) return kv.second;
        throw py::KeyError(key);
    };
    for (int count = d4::assemble::G25W_A_FIRST; count <= d4::assemble::G25W_A_LAST; count++)
        typed.push_back({"G25w_a" + std::to_string(count), legacy::typed_level(old_dir, P.data, "G25w", count, 25, compact, true)});
    for (int count = d4::assemble::F27B_A_FIRST; count <= d4::assemble::F27B_A_LAST; count++)
        typed.push_back({"F27b_a" + std::to_string(count), legacy::typed_level(old_dir, P.data, "F27b", count, 26, shell, true)});
    std::vector<Q> f27;
    for (int count = d4::assemble::F27B_A_FIRST; count <= d4::assemble::F27B_A_LAST; count++) f27.push_back(typed_of("F27b_a" + std::to_string(count)));
    Q typed_26 = qmax(f27);
    legacy::Radial os25 = legacy::radial(old_dir, P.data, "OS25_a14", true, compact, {{low, near, "1"}, {near, compact, "1"}}, true);
    if (os25.ms.size() != 2) throw py::ValueError("not enough values to unpack");
    const Q &nearest = os25.ms[0], &wide = os25.ms[1];
    require_t(wide <= nearest, "OS25_a14 monotone count condition failed");
    std::vector<Q> prefix;
    for (int count = 0; count < 26; count++) {
        if (count <= 14) prefix.push_back(os25.t / Q(2) + Q(14) * nearest + Q(11) * wide);
        else prefix.push_back(typed_of("G25w_a" + std::to_string(count)));
    }
    js::Value recorded = read_relocated(P.recorded);
    {
        js::Value typed_json = js::Value::object();
        for (const auto& kv : typed) typed_json.set(kv.first, js::Value::str(kv.second.str()));
        js::Value prefix_json = js::Value::array();
        for (const Q& q : prefix) prefix_json.push(js::Value::str(q.str()));
        require_t(js::equal(typed_json, recorded.at("typed_levels")) && js::equal(prefix_json, recorded.at("B25")), "reassembled typed values differ from records");
    }
    legacy::radial(old_dir, P.data, "CC27_mid", false, far,
                   {{std::get<0>(INTERVALS[0]), std::get<1>(INTERVALS[0]), std::get<2>(INTERVALS[0])},
                    {std::get<0>(INTERVALS[1]), std::get<1>(INTERVALS[1]), std::get<2>(INTERVALS[1])},
                    {std::get<0>(INTERVALS[2]), std::get<1>(INTERVALS[2]), std::get<2>(INTERVALS[2])}},
                   true);
    legacy::Radial os24 = legacy::radial(old_dir, P.data, "OS24_far", true, far, {{low, far, "1"}, {compact, far, "1"}, {shell, far, "1"}}, true);
    if (os24.ms.size() != 3) throw py::ValueError("not enough values to unpack");
    const Q &base = os24.ms[0], &extra = os24.ms[1], &separated = os24.ms[2];
    Q far24 = os24.t / Q(2) + Q(24) * base;
    std::map<int, Q> far_cases;
    for (int size = 25; size < 29; size++) far_cases[size] = far24 + extra + Q(size - 25) * separated;
    legacy::Radial os27 = legacy::radial(old_dir, P.data, "OS27_in", true, shell, {{low, shell, "1"}}, true);
    if (os27.ms.size() != 1) throw py::ValueError("not enough values to unpack");
    std::map<int, Q> inner;
    for (int size : {27, 28}) inner[size] = os27.t / Q(2) + Q(size) * os27.ms[0];
    legacy::Radial os29 = legacy::radial(old_dir, P.data, "OS29", true, far, {{low, far, "1"}}, true);
    if (os29.ms.size() != 1) throw py::ValueError("not enough values to unpack");
    const Q& charge = os29.ms[0];
    require_t(charge <= Q(0), "OS29 monotone count condition failed");
    Q cap2 = os::arb_upper_fr(os::S_arb(low)), cap_shell = os::arb_upper_fr(os::S_arb(shell));
    Q prefix_max = qmax(prefix);
    ExactInputs out;
    out.levels = {
        {"M<=23", {{"cap sum", Q(23) * cap2}}},
        {"M=24", {{"OS24_far", far24}}},
        {"M=25", {{"compact prefix", prefix_max}, {"OS24_far", far_cases.at(25)}}},
        {"M=26", {{"nu=26", typed_26}, {"compact prefix", prefix_max + cap_shell}, {"OS24_far", far_cases.at(26)}}},
        {"M=27", {{"nu=27", inner.at(27)}, {"nu=26", typed_26 + cap_shell}, {"OS24_far", far_cases.at(27)}}},
        {"M=28", {{"nu=28", inner.at(28)}, {"nu=27", inner.at(27) + cap_shell}, {"nu=26", typed_26 + Q(2) * cap_shell}, {"OS24_far", far_cases.at(28)}}},
        {"M>=29", {{"OS29", os29.t / Q(2) + Q(29) * charge}}}};
    out.prefix = prefix;
    out.recorded = recorded;
    out.cap_shell = cap_shell;
    return out;
}

Kernel kernel_data(const js::Value& candidate) {
    const js::Value& degree = candidate.at("r");
    require_t(degree.is_int() && Q(0) <= d4::fraction_of_int(degree) && d4::fraction_of_int(degree) <= Q(40), "bad radial degree");
    long width = degree.as_i64() + 1;
    Kernel k;
    const js::Value& A0 = candidate.at("A").at(0L);
    if (!A0.is_array()) throw py::TypeError("A[0] is not a list");
    for (const js::Value& row : A0.arr) {
        std::vector<Q> r;
        if (!row.is_array()) throw py::TypeError("row is not a list");
        for (const js::Value& value : row.arr) r.push_back(d4::parse_exact_rational(value, "A0"));
        k.matrix.push_back(r);
    }
    const js::Value& z = candidate.at("z");
    if (!z.is_array()) throw py::TypeError("z is not a list");
    for (const js::Value& value : z.arr) k.vector.push_back(d4::parse_exact_rational(value, "z"));
    k.offset = d4::parse_exact_rational(candidate.at("t"), "t");
    bool shape = (long)k.matrix.size() == (long)k.vector.size() && (long)k.vector.size() == width;
    for (const auto& row : k.matrix) shape = shape && (long)row.size() == width;
    for (long row = 0; shape && row < width; row++)
        for (long col = 0; col < width; col++) shape = shape && k.matrix[(size_t)row][(size_t)col] == k.matrix[(size_t)col][(size_t)row];
    require_t(shape, "bad A0 shape");
    auto psd = os::ldl_psd_exact(k.matrix);
    bool pos = psd.first && (long)psd.second.size() == width;
    if (pos) {
        Q mn = psd.second[0];
        for (const Q& p : psd.second)
            if (p < mn) mn = p;
        pos = mn > Q(0);
    }
    require_t(pos, "A0 must be positive definite");
    auto center = solve_range(k.matrix, k.vector);
    std::vector<Q> unit((size_t)width, Q(0));
    unit[0] = Q(1);
    auto direction = solve_range(k.matrix, unit);
    k.slack = k.offset - dot(k.vector, center.first);
    require_t(center.second == direction.second && direction.second == width && k.slack >= Q(0) && direction.first[0] > Q(0), "invalid Schur/completion terms");
    k.center0 = center.first[0];
    k.dual_norm = direction.first[0];
    return k;
}

Q count_floor(long size, const Kernel& kernel) {
    require_t(size >= 0, "invalid fixed count");
    Q d = Q(size) - kernel.center0;
    return (kernel.slack + d.pow(2) / kernel.dual_norm) / Q(2);
}

Branches with_coupled(const Branches& base, const std::vector<Q>& by_count, const Q& last_charge) {
    require_t(by_count.size() == 26 && last_charge < Q(0), "missing coupled counts or wrong last charge");
    Branches branches = base;
    for (long size : {27L, 28L}) {
        std::string key = "M=" + std::to_string(size);
        Group* group = nullptr;
        for (Group& g : branches)
            if (g.name == key) group = &g;
        if (!group) throw py::KeyError(key);
        Q value = qmax(by_count) + Q(size - 27) * last_charge;
        bool found = false;
        for (Row& r : group->rows)
            if (r.name == "coupled compact prefix") {
                r.value = value;
                found = true;
            }
        if (!found) group->rows.push_back({"coupled compact prefix", value});
    }
    return branches;
}

Maximum maximum(const Branches& branches) {
    bool have = false;
    Maximum best;
    for (const Group& g : branches)
        for (const Row& r : g.rows) {
            int c = cmp(r.value, best.value);
            bool greater = !have || c > 0 || (c == 0 && (g.name > best.group || (g.name == best.group && r.name > best.label)));
            if (greater) {
                best = {r.value, g.name, r.name};
                have = true;
            }
        }
    if (!have) throw py::ValueError("max() arg is an empty sequence");
    return best;
}

js::Value describe(const Branches& branches, const Q& baseline) {
    Maximum m = maximum(branches);
    Arb rho = density(m.value);
    Arb gain = density(baseline) - rho;
    js::Value out = js::Value::object();
    out.set("L", js::Value::str(m.value.str()));
    out.set("L_display", js::Value::str(py::format_f(m.value.to_double(), 15)));
    js::Value binding = js::Value::array();
    binding.push(js::Value::str(m.group));
    binding.push(js::Value::str(m.label));
    out.set("binding", binding);
    js::Value interval = js::Value::array();
    for (const std::string& s : decimal_bracket(rho, 24)) interval.push(js::Value::str(s));
    out.set("density_interval", interval);
    out.set("gain_arb", js::Value::str(gain.str()));
    out.set("passes_1e-15", js::Value::boolean(gain > os::arb_from_fr(GATE)));
    out.set("branches_exact", branches_exact_json(branches));
    return out;
}

std::pair<std::vector<Q>, std::map<int, TypedEvidence>> typed_refinement(const std::string& old_dir, const std::vector<Q>& prefix, bool pair_margin) {
    const Paths& P = paths();
    std::vector<Q> improved = prefix;
    std::map<int, TypedEvidence> evidence;
    for (int count : {22, 23}) {
        std::map<int, TypedCorner> eligible;
        for (int source = d4::assemble::G25W_A_FIRST; source <= d4::assemble::G25W_A_LAST; source++) {
            std::string name = "G25w_a" + std::to_string(source);
            js::Value checks = read_relocated(util::join(old_dir, "families/" + name + ".verified.json")).at("checks");
            js::Value cert = read_relocated(util::join(P.data, "families/" + name + "_0.cert.json"));
            TypedCorner corner;
            if (typed_corner(cert, count, checks, pair_margin, corner)) eligible[source] = corner;
        }
        require_t(eligible.count(count) && eligible.at(count).old == prefix.at((size_t)count), "typed corner baseline mismatch");
        int best = eligible.begin()->first;
        for (const auto& kv : eligible)
            if (kv.second.upper < eligible.at(best).upper) best = kv.first;
        const TypedCorner& strongest = eligible.at(best);
        require_t(Q(0) < strongest.lower && strongest.lower <= strongest.upper && strongest.upper < prefix.at((size_t)count), "no typed corner gain");
        Q lower_best = eligible.begin()->second.lower;
        for (const auto& kv : eligible)
            if (kv.second.lower < lower_best) lower_best = kv.second.lower;
        improved[(size_t)count] = strongest.upper;
        TypedEvidence ev;
        ev.source = best;
        ev.cap_gain = prefix.at((size_t)count) - strongest.upper;
        ev.pool_bound_gap = strongest.upper - lower_best;
        ev.eligible = eligible;
        evidence[count] = ev;
    }
    return {improved, evidence};
}

std::pair<Branches, js::Value> apply_split(const Branches& base, const std::vector<Q>& prefix, const std::vector<Q>& old_prefix, const Q& theta,
                                           const Kernel& kernel, const std::vector<Poly>& features, const Poly& poly,
                                           const std::vector<Q>& tuned_counts, const std::vector<Q>& charges, const Q& pair_floor) {
    Q credit = count_floor(27, kernel), pair_credit = Q(351) * pair_floor;   // comb(27, 2)
    SplitDetails sp = split_bounds(prefix, theta, kernel, features, poly, charges, credit, pair_credit);
    if (!(tuned_counts.size() == prefix.size() && prefix.size() == old_prefix.size())) throw py::ValueError("zip() arguments have different lengths");
    std::vector<Q> values;
    for (size_t i = 0; i < tuned_counts.size(); i++) values.push_back(tuned_counts[i] - credit - pair_credit + (Q(1) - theta) * (prefix[i] - old_prefix[i]));
    for (const auto& kv : sp.maxima) {
        Q& v = values.at((size_t)kv.first);
        if (kv.second < v) v = kv.second;
    }
    Branches branches = with_coupled(base, tuned_counts, charges.back());
    branch_at(branches, "M=27", "coupled compact prefix") = qmax(values);
    branch_at(branches, "M=28", "coupled compact prefix") = branch_at(branches, "M=28", "coupled compact prefix") - (count_floor(28, kernel) + Q(378) * pair_floor);   // comb(28, 2)
    branch_at(branches, "M=25", "compact prefix") = qmax(prefix);
    Arb cap_shell = os::S_arb(d4::assemble::R_2());
    branch_at(branches, "M=26", "compact prefix") = endpoint(os::arb_from_fr(qmax(prefix)) + cap_shell, true);
    Maximum m = maximum(branches);
    size_t first_max = 0;
    {
        Q mx = qmax(values);
        while (!(values[first_max] == mx)) first_max++;
    }
    require_t(m.group == "M=27" && m.label == "coupled compact prefix" && first_max == 22 && values[22] == sp.maxima.at(22) &&
                  sp.witness > branch_at(branches, "M=26", "compact prefix"),
              "unexpected split bottleneck");
    Arb unresolved = density(m.value) - density(sp.witness);
    require_t(unresolved >= 0L && unresolved < os::arb_from_fr(GATE), "split is not within the 1e-15 gap of the relaxed floor");
    js::Value details = sp.details;
    details.set("density_gap_to_relaxed_witness_arb", js::Value::str(unresolved.str()));
    details.set("M26_to_M27_density_gap_arb", js::Value::str((density(m.value) - density(branch_at(branches, "M=26", "compact prefix"))).str()));
    details.set("a22_bound", js::Value::str(values[22].str()));
    details.set("a23_bound", js::Value::str(values[23].str()));
    std::vector<Q> rest;
    for (size_t count = 0; count < values.size(); count++)
        if (count != 22 && count != 23) rest.push_back(values[count]);
    details.set("best_remaining_count", js::Value::str(qmax(rest).str()));
    return {branches, details};
}

}  // namespace d4s
