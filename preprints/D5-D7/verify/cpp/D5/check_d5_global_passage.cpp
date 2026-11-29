// C++ port of verify/D5/check_d5_global_passage.py.
//   check_d5_global_passage RECEIPT CERTIFICATE --out OUT
#include <cmath>
#include <string_view>

#include "../common/arbx.hpp"
#include "../common/cli.hpp"
#include "../common/pyfloat.hpp"

using js::Value;
using py::Arb;
using py::Q;
using py::require;

static void assert_receipt_matches_certificate(const Value& receipt, const Value& certificate) {
    for (const char* field : {"certificate_type", "dimension", "R_sq", "shells", "d_end_basis", "degs", "D", "rs"}) {
        require(receipt.contains(field), std::string("Receipt is missing ") + field);
        require(certificate.contains(field), std::string("Certificate is missing ") + field);
        require(js::dump(receipt.at(field)) == js::dump(certificate.at(field)), std::string("Receipt ") + field + " does not match certificate");
    }
    Q exact_u5 = cli::fraction(certificate.at("M0").at(-1L).at(-1L)) / Q(2L);
    require(exact_u5 == cli::fraction(certificate.at("claimed_U5_bound")), "Cap bound differs from t/2");
    Q claimed_density = cli::fraction(certificate.at("claimed_density_bound"));
    require(js::equal(receipt.at("exact_U5_bound"), Value::str(exact_u5.str())), "Receipt exact_U5_bound does not match certificate claimed_U5_bound");
    require(js::equal(receipt.at("claimed_density_bound"), Value::str(claimed_density.str())),
            "Receipt claimed_density_bound does not match certificate claimed_density_bound");
    const Value* f1 = receipt.get("exact_U5_float");
    require(f1 && js::equal(*f1, Value::real(exact_u5.to_double())), "Receipt exact_U5_float does not match certificate claimed_U5_bound");
    const Value* f2 = receipt.get("claimed_density_float");
    require(f2 && js::equal(*f2, Value::real(claimed_density.to_double())), "Receipt claimed_density_float does not match certificate claimed_density_bound");
}

static long verify_boundary_excess(long shift) {
    const long comb5[6] = {1, 5, 10, 10, 5, 1};
    long sum = 0, p = 1;
    for (int degree = 1; degree <= 5; degree++) {
        p *= shift;
        long value = comb5[degree] * p;
        require(value > 0);
        sum += value;
    }
    return sum;
}

static const Value& get(const Value& d, std::string_view k) {
    static const Value none;
    if (!d.is_object()) throw py::Exception("AttributeError: object has no attribute 'get'");
    const Value* p = d.get(std::string(k));
    return p ? *p : none;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("run without -O: the checker uses assertions (C++: built with NDEBUG)");
        std::string receipt_arg, certificate_arg, out_arg;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--out" && i + 1 < argc) out_arg = argv[++i];
            else if (receipt_arg.empty()) receipt_arg = a;
            else if (certificate_arg.empty()) certificate_arg = a;
            else throw cli::SystemExit("usage: check_d5_global_passage RECEIPT CERTIFICATE --out OUT", 2);
        }
        if (receipt_arg.empty() || certificate_arg.empty() || out_arg.empty())
            throw cli::SystemExit("usage: check_d5_global_passage RECEIPT CERTIFICATE --out OUT", 2);
        py::ctx.set_dps(65);
        require(verify_boundary_excess(2) == 242);
        require(verify_boundary_excess(3) == 1023);
        Arb pi = Arb::pi();
        Arb v5_1 = (Arb(8L) * pi * pi) / Arb(15L);
        Arb d5_cell = Arb(8L) * Arb(2L).sqrt();
        Arb d5_dens = v5_1 / d5_cell;
        Arb d5_ref = (pi * pi * Arb(2L).sqrt()) / Arb(30L);
        Arb diff = d5_dens - d5_ref;
        require(arb_contains_zero(diff.v));
        std::string certificate_path = util::resolve(util::join(cli::package_root(), "data/D5/D5_BONF_R8_5_2BLK.json"));
        std::string receipt_path = util::resolve(receipt_arg);
        require(util::resolve(certificate_arg) == certificate_path, "The certificate argument must name the bundled package certificate");
        std::string certificate_bytes = util::read_file(certificate_path);
        js::ParseOptions po;
        po.reject_duplicate_keys = true;
        po.hook_assertion = true;  // read_object asserts
        po.duplicate_formatter = [](const std::string&) { return std::string("Duplicate JSON field"); };
        Value certificate = js::parse_bytes(certificate_bytes, po);  // json.loads(bytes)
        Value receipt = js::parse(util::read_file(receipt_path), po);
        require(js::equal(receipt.at("status"), Value::str("VERIFIED")), "Receipt not VERIFIED: " + js::dump(receipt.at("status")));
        require(js::equal(get(receipt, "verifier_version"), Value::str("d5-exact-domains-v2-finite-guards")), "Wrong verifier version");
        require(js::equal(get(receipt, "certificate_sha256"), Value::str(util::sha256_hex(certificate_bytes))), "Receipt is not tied to certificate bytes");
        require(js::equal(get(receipt, "certificate_path"), Value::str(certificate_path)), "Receipt certificate path mismatch");
        assert_receipt_matches_certificate(receipt, certificate);
        require(js::equal(get(certificate, "dimension"), Value::integer(5)));
        require(certificate.at("R_sq").is_int() || certificate.at("R_sq").is_str(), "Exact rational R_sq required");
        Q R_sq_fr = cli::fraction(certificate.at("R_sq"));
        require(Q(3L, 2L) < R_sq_fr && R_sq_fr < Q(2L), "R_sq outside certified geometry range");
        require(R_sq_fr < Q(4L), "Boundary passage requires R < 2");
        Q outer_shell = cli::fraction(certificate.at("shells").at(-1L));
        require(outer_shell.pow(2) >= Q(12L) - Q(4L) / (R_sq_fr - Q(1L)), "Outer triple-disjoint threshold failed");
        require(outer_shell.pow(2) < Q(4L) * R_sq_fr, "Outer shell must be below 2R");
        require(cli::fraction(certificate.at("d_end_basis")).pow(2) >= Q(4L) * R_sq_fr, "Radial basis endpoint below 2R");
        for (const char* stage : {"ldlt_psd", "condition_D", "condition_P", "condition_T"}) {
            const Value& checks = receipt.contains("checks") ? receipt.at("checks") : Value::object();
            const Value& st = get(checks, stage);
            const Value& passed = st.is_null() ? Value() : get(st, "passed");
            require(passed.is_bool() && passed.b, std::string("Stage ") + stage + " is not VERIFIED");
        }
        const Value& checks = receipt.at("checks");
        const Value& orientations = get(checks.at("condition_P"), "covered_witness_orientations");
        require(orientations.is_int() && orientations.as_i64() == 2, "Invalid covered witness orientation count");
        long nseg = (long)certificate.at("rs").size();
        const Value& rects = checks.at("condition_P").at("rects");
        for (const auto& row : rects.arr) {
            const Value& r = row.at("rect");
            bool ok = r.is_array() && r.arr.size() == 2;
            if (ok) for (const auto& x : r.arr) ok = ok && x.is_int();
            require(ok, "Invalid rectangle indices");
        }
        Value expected_rects = Value::array();
        for (long l = 0; l < nseg; l++)
            for (long rr = 0; rr < nseg; rr++)
                if (l <= rr) { Value p = Value::array(); p.push(Value::integer(l)); p.push(Value::integer(rr)); expected_rects.push(p); }
        Value got_rects = Value::array();
        for (const auto& row : rects.arr) got_rects.push(row.at("rect"));
        require(js::equal(got_rects, expected_rects), "Pair rectangle coverage mismatch");
        const Value& shells = checks.at("condition_T").at("shells");
        Value want_lo = Value::array();
        want_lo.push(Value::str("2"));
        const Value& cshells = certificate.at("shells");
        for (size_t i = 0; i + 1 < cshells.arr.size(); i++) want_lo.push(cshells.arr[i]);
        Value got_lo = Value::array(), got_hi = Value::array();
        for (const auto& row : shells.arr) { got_lo.push(row.at("d_lo")); got_hi.push(row.at("d_hi")); }
        require(js::equal(got_lo, want_lo));
        require(js::equal(got_hi, cshells));
        for (size_t i = 0; i < shells.arr.size(); i++) {
            const Value& si = shells.arr[i].at("shell_index");
            require(si.is_int() && si.as_i64() == (long)i, "Invalid shell index");
        }
        std::vector<const Value*> counts = {&checks.at("condition_D").at("boxes")};
        for (const auto& row : rects.arr) counts.push_back(&row.at("boxes"));
        for (const auto& row : shells.arr) counts.push_back(&row.at("boxes"));
        for (const Value* c : counts) require(c->is_int() && c->as_i64() > 0, "Invalid box count");
        for (const char* stage : {"condition_P", "condition_T"}) {
            const Value& rows = std::string(stage) == "condition_P" ? rects : shells;
            const Value& total = checks.at(stage).at("total_boxes");
            long s = 0;
            for (const auto& row : rows.arr) s += row.at("boxes").as_i64();
            require(total.is_int() && total.as_i64() == s, "Box total mismatch");
        }
        for (const auto& row : shells.arr) {
            require(js::equal(row.at("umax"), Value::str((Q(1L) - Q(2L) / cli::fraction(row.at("d_hi")).pow(2)).str())), "Shell angular ceiling mismatch");
            const Value& active = row.at("active_pocket_checks");
            require(active.is_int() && active.as_i64() >= 0 && active.as_i64() <= row.at("boxes").as_i64(), "Invalid pocket count");
        }
        std::vector<const Value*> uppers = {&checks.at("condition_D").at("max_upper_bound")};
        for (const auto& row : rects.arr) uppers.push_back(&row.at("max_ub"));
        for (const auto& row : shells.arr) uppers.push_back(&row.at("max_zero_region_ub"));
        for (const Value* u : uppers) {
            bool ok = u->is_number() && std::isfinite(u->as_double()) && u->as_double() <= 0;
            if (u->is_int()) ok = Q::from_integer_string(u->num) <= Q(0L);
            require(ok, "Invalid residual upper bound");
        }
        require(cli::fraction(receipt.at("R_sq")) == R_sq_fr);
        Q U5_fr = cli::fraction(certificate.at("claimed_U5_bound"));
        Q claimed_dens_fr = cli::fraction(certificate.at("claimed_density_bound"));
        Arb R_arb = Arb::frac(R_sq_fr).sqrt();
        Arb v5_R = v5_1 * py::pow(R_arb, 5L);
        Arb U5_arb = Arb::frac(U5_fr);
        Arb cell_lb = v5_R - U5_arb;
        require(cell_lb > Arb(0L));
        Arb dens_arb = v5_1 / cell_lb;
        Arb claimed_arb = Arb::frac(claimed_dens_fr);
        require(dens_arb < claimed_arb);
        Arb gap_to_d5 = claimed_arb - d5_dens;
        Value result = Value::object();
        result.set("status", Value::str("PASS"));
        result.set("verifier_version", receipt.at("verifier_version"));
        result.set("covered_witness_orientations", orientations);
        result.set("dimension", Value::integer(5));
        result.set("min_separation", Value::integer(2));
        result.set("truncation_radius_squared", Value::str(R_sq_fr.str()));
        result.set("unit_ball_volume", Value::str("8*pi^2/15"));
        result.set("truncated_ball_volume", Value::str("(8*pi^2/15)*(" + R_sq_fr.str() + ")^(5/2)"));
        result.set("finite_volume_factor", Value::str("((L+2)/L)^5"));
        result.set("limit_excess_bound_for_L_ge_1", Value::str("242/L"));
        result.set("occupied_volume_factor", Value::str("((L+3)/L)^5"));
        result.set("occupied_volume_limit_excess_bound_for_L_ge_1", Value::str("1023/L"));
        result.set("separation_statement", Value::str("Truncated Voronoi cells have disjoint interiors for every packing of unit balls; centre separation is at least 2. No saturation is required."));
        result.set("certificate_receipt", Value::str(receipt_path));
        result.set("exact_U5_bound", Value::str(U5_fr.str()));
        result.set("arb_cell_volume_lb", Value::str(cell_lb.str()));
        result.set("arb_density_enclosure", Value::str(dens_arb.str()));
        result.set("claimed_density_bound", Value::str(claimed_dens_fr.str()));
        result.set("claimed_density_decimal", Value::real(claimed_dens_fr.to_double()));
        result.set("remaining_gap_to_D5", Value::str(gap_to_d5.str()));
        js::DumpOptions o;
        o.indent = 2;
        o.sort_keys = true;
        std::cout << js::dump(result, o) << std::endl;
        util::write_file(util::resolve(out_arg), js::dump(result, o) + "\n");
        return 0;
    });
}
