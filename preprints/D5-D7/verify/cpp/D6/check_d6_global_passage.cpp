// C++ port of verify/D6/check_d6_global_passage.py.
//   check_d6_global_passage RECEIPT.json OUT.json [CERTIFICATE.json]
// Exact arithmetic checks for the D6 nonperiodic truncated-Voronoi global passage at the exact
// certified radius, and the final assembly from the verified exact rational certificate receipt.
// A build with NDEBUG is refused, as python -O is ("run without -O").
#include <algorithm>
#include <cmath>
#include <string_view>

#include "../common/arbx.hpp"
#include "../common/cli.hpp"
#include "../common/pyfloat.hpp"
#include "../common/polylemma.hpp"

using js::Value;
using py::Arb;
using py::Q;
using py::require;

// str(x) of the Python object json.loads builds for v, as an f-string interpolates it.
static std::string py_str(const Value& v) { return v.is_str() ? v.s : js::py_repr(v); }

static const Value& get_key(const Value& d, std::string_view k) {
    if (!d.is_object()) throw py::TypeError("object is not subscriptable");
    return d.at(std::string(k));  // KeyError like dict[key]
}

// boundary_excess(shift, expected)
static Value boundary_excess(long shift, long expected) {
    long comb6[7] = {1, 6, 15, 20, 15, 6, 1};
    Value coefficients = Value::array();
    long sum = 0, p = 1;
    for (int power = 1; power <= 6; power++) {
        p *= shift;
        long value = comb6[power] * p;
        require(value > 0);
        coefficients.push(Value::integer(value));
        sum += value;
    }
    require(sum == expected);
    Value out = Value::object();
    out.set("coefficients_L_inverse_powers_1_to_6", coefficients);
    out.set("upper_bound_for_L_ge_1", Value::str(std::to_string(expected) + "/L"));
    return out;
}

// integer(value, minimum): type(value) is int and value >= minimum, returns the value.
static long long integer(const Value& v, long long minimum = 0) {
    require(v.is_int(), "invalid integer diagnostic");
    long long x = v.as_i64();
    require(x >= minimum, "invalid integer diagnostic");
    return x;
}

// finite(value): type(value) in (float, int) and math.isfinite(value), returns the value.
static const Value& finite(const Value& v) {
    require(v.is_number(), "invalid numeric diagnostic");
    require(std::isfinite(v.as_double()), "invalid numeric diagnostic");
    return v;
}
// Python comparison of a number with 0 (exact for ints, IEEE for floats).
static bool number_lt0(const Value& v) { return v.is_int() ? v.num[0] == '-' : v.f < 0; }
static bool number_le0(const Value& v) { return v.is_int() ? (v.num[0] == '-' || v.num == "0") : v.f <= 0; }
static bool number_ge0(const Value& v) { return !number_lt0(v); }

static void check_stages(const Value& receipt, const std::vector<Q>& shells) {
    const Value& checks = get_key(receipt, "checks");
    require(checks.is_object() && checks.size() == 4, "incomplete or unknown stage");
    for (const char* name : {"ldlt_psd", "condition_D", "condition_P", "condition_T"}) require(checks.contains(name), "incomplete or unknown stage");
    for (size_t i = 0; i < checks.vals.size(); i++) {
        const Value& stage = checks.vals[i];
        const Value& passed = get_key(stage, "passed");
        require(passed.is_bool() && passed.b);
        require(number_ge0(finite(get_key(stage, "seconds"))));
    }
    require(number_ge0(finite(get_key(receipt, "total_seconds"))));
    const Value& diagonal = checks.at("condition_D");
    require(integer(get_key(diagonal, "boxes"), (long long)shells.size() + 1) != 0 && number_lt0(finite(get_key(diagonal, "max_upper_bound"))));
    const Value& pairs = checks.at("condition_P");
    const Value& rects = get_key(pairs, "rects");
    std::vector<std::pair<long long, long long>> expected;
    for (size_t a = 0; a <= shells.size(); a++)
        for (size_t b = 0; b <= shells.size(); b++)
            if (a <= b) expected.push_back({(long long)a, (long long)b});
    require(rects.is_array() && rects.arr.size() == expected.size());
    long long total = 0;
    for (const auto& row : rects.arr) {
        const Value& rect = get_key(row, "rect");
        require(rect.is_array() && rect.arr.size() == 2);
        std::pair<long long, long long> key = {integer(rect.arr[0]), integer(rect.arr[1])};
        long long count = integer(get_key(row, "boxes"), 1);
        auto it = std::find(expected.begin(), expected.end(), key);
        require(it != expected.end(), "duplicate or invalid rectangle");
        expected.erase(it);
        require(number_le0(finite(get_key(row, "max_ub"))));
        total += count;
    }
    require(expected.empty() && total == integer(get_key(pairs, "total_boxes"), 1));
    const Value& triples = checks.at("condition_T");
    const Value& rows = get_key(triples, "shells");
    require(rows.is_array() && rows.arr.size() == shells.size());
    std::vector<long long> remaining;
    for (size_t i = 0; i < shells.size(); i++) remaining.push_back((long long)i);
    total = 0;
    for (const auto& row : rows.arr) {
        long long index = integer(get_key(row, "shell_index"));
        long long count = integer(get_key(row, "boxes"), 1);
        long long active = integer(get_key(row, "active_pocket_checks"));
        auto it = std::find(remaining.begin(), remaining.end(), index);
        require(it != remaining.end(), "duplicate or invalid shell");
        remaining.erase(it);
        Q lower = index ? shells[index - 1] : Q(2L);
        const Q& upper = shells[index];
        Value want_lo = Value::str(lower.str()), want_hi = Value::str(upper.str());
        Value want_um = Value::str((Q(1L) - Q(2L) / upper.pow(2)).str());
        require(js::equal(get_key(row, "d_lo"), want_lo) && js::equal(get_key(row, "d_hi"), want_hi) && js::equal(get_key(row, "umax"), want_um));
        require(active <= count && number_le0(finite(get_key(row, "max_zero_region_ub"))));
        total += count;
    }
    require(remaining.empty() && total == integer(get_key(triples, "total_boxes"), 1));
}

static std::string relpath(const std::string& path, const std::string& start) {
    auto split = [](const std::string& p) {
        std::vector<std::string> parts;
        size_t i = 0;
        while (i < p.size()) {
            size_t j = p.find('/', i);
            if (j == std::string::npos) j = p.size();
            if (j > i) parts.push_back(p.substr(i, j - i));
            i = j + 1;
        }
        return parts;
    };
    auto a = split(path), b = split(start);
    size_t k = 0;
    while (k < a.size() && k < b.size() && a[k] == b[k]) k++;
    std::vector<std::string> out;
    for (size_t i = k; i < b.size(); i++) out.push_back("..");
    for (size_t i = k; i < a.size(); i++) out.push_back(a[i]);
    if (out.empty()) return ".";
    std::string r;
    for (size_t i = 0; i < out.size(); i++) r += (i ? "/" : "") + out[i];
    return r;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("run without -O: the checker uses assertions (C++: built with NDEBUG)");
        std::vector<std::string> args(argv + 1, argv + argc);
        const std::string usage = "usage: check_d6_global_passage RECEIPT.json OUT.json [CERTIFICATE.json]";
        if (args.size() == 1 && (args[0] == "-h" || args[0] == "--help")) {
            std::cout << usage << std::endl;
            return 0;
        }
        if (args.size() != 2 && args.size() != 3) throw cli::SystemExit(usage);
        py::ctx.set_dps(65);
        std::string package = polylemma::package_root();
        std::string receipt_path = util::resolve(args[0]);
        std::string output_path = util::resolve(args[1]);

        // 1. Finite-volume boundary-layer excess in R^6 for any L >= 1.
        Value centre_excess = boundary_excess(2, 728);
        Value occupied_excess = boundary_excess(3, 4095);

        // 3. Exact 6D ball volume normalization at the E6 lattice benchmark.
        Arb pi = Arb::pi();
        Arb v6_1 = py::pow(pi, 3L) / Arb(6L);
        Arb e6_cell = Arb(8L) * Arb(3L).sqrt();
        Arb e6_dens = v6_1 / e6_cell;
        Arb e6_ref = py::pow(pi, 3L) / (Arb(48L) * Arb(3L).sqrt());
        Arb diff = e6_dens - e6_ref;
        require(arb_contains_zero(diff.v));

        // 4. Load the verified certificate receipt and cross-check the final global density bound.
        std::string receipt_bytes = util::read_file(receipt_path);
        js::ParseOptions po;
        po.reject_duplicate_keys = true;
        po.reject_constants = true;
        po.duplicate_message = "duplicate JSON field";
        po.constant_message = "nonstandard JSON number";
        Value receipt = js::parse_bytes(receipt_bytes, po);
        require(js::equal(get_key(receipt, "status"), Value::str("VERIFIED")), "Receipt not VERIFIED: " + py_str(receipt.at("status")));
        const Value& version_v = get_key(receipt, "verifier_version");
        std::string version = version_v.is_str() ? version_v.s : "";
        require(version_v.is_str() && (version == "d6-certification-repair-v2" || version == "d6-certification-v3" || version == "d6-certification-v4"));
        std::string certificate_path = args.size() == 3 ? util::resolve(args[2]) : util::resolve(util::join(package, "data/D6/D6_BONF_R8_5_2BLK.json"));
        require(util::is_file(certificate_path) && !util::read_file(certificate_path).empty(), certificate_path);
        const Value& rcp = get_key(receipt, "certificate_path");
        if (!rcp.is_str()) throw py::TypeError("argument should be a str, bytes or os.PathLike object");
        std::string receipt_certificate_path = rcp.s;
        bool absolute = !receipt_certificate_path.empty() && receipt_certificate_path[0] == '/';
        if (version == "d6-certification-v3" || version == "d6-certification-v4") {
            require(js::equal(get_key(receipt, "certificate_path_base"), Value::str("package")) && !absolute);
            receipt_certificate_path = util::join(package, receipt_certificate_path);
        } else if (!absolute) {
            receipt_certificate_path = util::join(util::parent(receipt_path), receipt_certificate_path);
        }
        require(util::resolve(receipt_certificate_path) == util::resolve(certificate_path), "receipt certificate_path does not identify the bundled certificate");
        std::string certificate_bytes = util::read_file(certificate_path);
        std::string certificate_sha256 = util::sha256_hex(certificate_bytes);
        require(js::equal(get_key(receipt, "certificate_sha256"), Value::str(certificate_sha256)), "certificate hash does not match VERIFIED receipt");
        Value certificate = js::parse_bytes(certificate_bytes, po);
        require(js::equal(get_key(certificate, "dimension"), Value::integer(6)) && get_key(certificate, "dimension").is_int());
        const Value& R_sq_v = get_key(certificate, "R_sq");
        require(R_sq_v.is_int() || R_sq_v.is_str(), "Exact rational R_sq required");
        Q R_sq_fr = cli::fraction(R_sq_v);
        require(Q(3L, 2L) < R_sq_fr && R_sq_fr < Q(2L), "R_sq outside certified geometry range");
        require(R_sq_fr < Q(4L), "Boundary passage requires R < 2");
        Q outer_shell = cli::fraction(get_key(certificate, "shells").at(-1L));
        require(outer_shell.pow(2) >= Q(12L) - Q(4L) / (R_sq_fr - Q(1L)), "Outer triple-disjoint threshold failed");
        require(outer_shell.pow(2) < Q(4L) * R_sq_fr, "Outer shell must be below 2R");
        require(cli::fraction(get_key(certificate, "d_end_basis")).pow(2) >= Q(4L) * R_sq_fr, "Radial basis endpoint below 2R");
        for (const char* field : {"certificate_type", "dimension", "R_sq", "shells", "d_end_basis", "degs", "D", "rs", "claimed_density_bound"})
            require(js::dump(get_key(receipt, field)) == js::dump(get_key(certificate, field)), std::string("receipt field ") + field + " does not match certificate");
        require(js::equal(get_key(receipt, "exact_U6_bound"), get_key(certificate, "claimed_U6_bound")), "receipt field exact_U6_bound does not match certificate");
        require(js::equal(get_key(receipt, "exact_U6_bound"), Value::str((cli::fraction(get_key(certificate, "M0").at(-1L).at(-1L)) / Q(2L)).str())));
        std::vector<Q> shells;
        for (const auto& s : get_key(certificate, "shells").arr) shells.push_back(cli::fraction(s));
        check_stages(receipt, shells);
        require(cli::fraction(get_key(receipt, "R_sq")) == R_sq_fr);
        Q U6_fr = cli::fraction(get_key(receipt, "exact_U6_bound"));
        Q claimed_dens_fr = cli::fraction(get_key(receipt, "claimed_density_bound"));

        Arb R_arb = Arb::frac(R_sq_fr).sqrt();
        Arb v6_R = v6_1 * py::pow(R_arb, 6L);
        Arb U6_arb = Arb::frac(U6_fr);
        Arb cell_lb = v6_R - U6_arb;
        require(cell_lb > Arb(0L));
        Arb dens_arb = v6_1 / cell_lb;
        Arb claimed_arb = Arb::frac(claimed_dens_fr);
        require(dens_arb < claimed_arb);
        require(js::equal(get_key(receipt, "arb_cell_volume_lb"), Value::str(cell_lb.str())) &&
                js::equal(get_key(receipt, "arb_density_enclosure"), Value::str(dens_arb.str())));
        require(js::equal(finite(get_key(receipt, "exact_U6_float")), Value::real(U6_fr.to_double())));
        require(js::equal(finite(get_key(receipt, "claimed_density_float")), Value::real(claimed_dens_fr.to_double())));
        double upper = finite(get_key(receipt, "arb_density_upper_f64")).as_double();
        require(Arb::from_double(upper) >= dens_arb.upper() && Arb::from_double(py::nextafter(upper, -INFINITY)) < dens_arb.upper());

        Arb gap_to_e6 = claimed_arb - e6_dens;

        Value result = Value::object();
        result.set("status", Value::str("PASS"));
        result.set("dimension", Value::integer(6));
        result.set("min_separation", Value::integer(2));
        result.set("truncation_radius_squared", Value::str(R_sq_fr.str()));
        result.set("unit_ball_volume", Value::str("pi^3/6"));
        result.set("truncated_ball_volume", Value::str("(pi^3/6)*(" + R_sq_fr.str() + ")^3"));
        result.set("finite_volume_factor", Value::str("((L+2)/L)^6"));
        result.set("limit_excess_bound_for_L_ge_1", Value::str("728/L"));
        result.set("centre_count_excess", centre_excess);
        result.set("occupied_volume_excess", occupied_excess);
        result.set("geometric_implication", Value::str("Written proof in the paper: disjoint cell interiors, observation-ball containment, then the upper-density limit. No saturation is required."));
        result.set("certificate_receipt", Value::str(relpath(receipt_path, util::parent(output_path))));
        result.set("certificate_receipt_base", Value::str("result_directory"));
        result.set("receipt_sha256", Value::str(util::sha256_hex(receipt_bytes)));
        result.set("verifier_version", Value::str(version));
        result.set("certificate_sha256", Value::str(certificate_sha256));
        result.set("exact_U6_bound", Value::str(U6_fr.str()));
        result.set("arb_cell_volume_lb", Value::str(cell_lb.str()));
        result.set("arb_density_enclosure", Value::str(dens_arb.str()));
        result.set("claimed_density_bound", Value::str(claimed_dens_fr.str()));
        result.set("claimed_density_decimal", Value::real(claimed_dens_fr.to_double()));
        result.set("remaining_gap_to_E6", Value::str(gap_to_e6.str()));
        js::DumpOptions o;
        o.indent = 2;
        o.sort_keys = true;
        std::cout << js::dump(result, o) << std::endl;
        util::mkdirs(util::parent(output_path));
        util::write_file(output_path, js::dump(result, o) + "\n");
        return 0;
    });
}
