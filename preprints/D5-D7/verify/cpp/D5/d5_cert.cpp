// verify_certificate() and main() of verify/D5/verify_d5_bonferroni.py, with the wrapper the
// module installs after loading quadratic_triple.py (it adds triple_geometry_extension to the
// receipt and writes it with json.dumps(result, indent=2) + "\n").
#include <cstdio>
#include <iostream>
#include <string_view>

#include "../common/polylemma.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"
#include "d5.hpp"

namespace d5 {

using py::ValueError;

static polylemma::Namespace lemma_namespace() {
    polylemma::Namespace V;
    V.build_RB_monomial_3d = build_RB_monomial_3d;
    V.convert = [](const QT3& C, const Q& lo0, const Q& hi0, const Q& lo1, const Q& hi1, const Q& lo2, const Q& hi2) {
        return tensor3_monomial_to_bernstein_f64_with_err(C, frac_to_arb(lo0), frac_to_arb(hi0), frac_to_arb(lo1), frac_to_arb(hi1),
                                                          frac_to_arb(lo2), frac_to_arb(hi2));
    };
    V.arb_upper_f64 = arb_upper_f64;
    V.arb_lower_f64 = arb_lower_f64;
    V.frac_to_arb = frac_to_arb;
    return V;
}

js::Value prove_polynomial_lemma(long dim, const Arb& R, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs,
                                 const std::vector<Block>& Bs) {
    return polylemma::prove(lemma_namespace(), dim, R, R_sq, shells, degs, Bs);
}

std::string exact_polynomial_digest(long dim, const std::vector<Q>& shells, const std::vector<long>& degs, const std::vector<Block>& Bs) {
    return polylemma::exact_input_digest(dim, shells, degs, Bs);
}

js::Value require_polynomial_lemma(const js::Value& lemma, long dim, const std::vector<Q>& shells, const std::vector<long>& degs,
                                   const std::vector<Block>& Bs, bool optimized) {
    return polylemma::require_lemma(lemma, dim, shells, degs, Bs, optimized);
}

static const js::Value& get_or_null(const js::Value& d, std::string_view k) {
    static const js::Value none;
    const js::Value* p = d.get(std::string(k));
    return p ? *p : none;
}

js::Value verify_certificate(const std::string& cert_path, const std::string* receipt_path, bool verbose, const Hooks& hooks) {
    double t0 = util::now();
    check_runtime_binary64_arrays();
    std::string cert_file = util::resolve(cert_path);
    std::string payload = util::read_file(cert_file);
    std::string certificate_sha256 = util::sha256_hex(payload);
    js::ParseOptions po;
    po.reject_duplicate_keys = true;
    po.duplicate_formatter = [](const std::string&) { return std::string("duplicate JSON field"); };
    js::Value data = js::parse_bytes(payload, po);  // json.loads(read_bytes())
    if (!data.is_object()) throw ValueError("Certificate JSON root must be an object");
    const js::Value& ctype = get_or_null(data, "certificate_type");
    if (!(ctype.is_str() && ctype.s == "d5_coupled_nested_bonferroni_v1"))
        throw ValueError("Unsupported certificate_type: " + js::py_repr(ctype));
    if (parse_pos_int(get_or_null(data, "dimension"), "dimension") != 5) throw ValueError("dimension must be 5");
    Q R_sq_fr = parse_rat(get_or_null(data, "R_sq"), "R_sq");
    if (!(Q(3L, 2L) < R_sq_fr && R_sq_fr < Q(2L, 1L))) throw ValueError("R_sq must lie in (3/2, 2), got " + R_sq_fr.str());
    const js::Value& raw_shells = get_or_null(data, "shells");
    if (!raw_shells.is_array() || raw_shells.arr.empty()) throw ValueError("shells must be a non-empty list");
    std::vector<Q> shells;
    for (size_t i = 0; i < raw_shells.arr.size(); i++) shells.push_back(parse_rat(raw_shells.arr[i], "shells[" + std::to_string(i) + "]"));
    if (shells[0] <= Q(2L)) throw ValueError("shells[0] must be > 2");
    for (size_t i = 0; i + 1 < shells.size(); i++)
        if (shells[i] >= shells[i + 1]) throw ValueError("shells must be strictly increasing");
    Q d3_sq_exact = Q(12L, 1L) - Q(4L, 1L) / (R_sq_fr - Q(1L));
    if (shells.back() * shells.back() < d3_sq_exact)
        throw ValueError("Outer shell^2 " + shells.back().pow(2).str() + " < d3^2 = " + d3_sq_exact.str());
    if (shells.back() * shells.back() >= Q(4L) * R_sq_fr) throw ValueError("Outer shell must be < 2R");
    Q d_end_basis = parse_rat(get_or_null(data, "d_end_basis"), "d_end_basis");
    if (d_end_basis <= Q(0L) || d_end_basis * d_end_basis < Q(4L) * R_sq_fr) throw ValueError("d_end_basis must be >= 2R");
    long n_blk = (long)shells.size();
    const js::Value& raw_degs = get_or_null(data, "degs");
    if (!raw_degs.is_array() || (long)raw_degs.arr.size() != n_blk) throw ValueError("degs must match len(shells)");
    std::vector<long> degs;
    for (size_t i = 0; i < raw_degs.arr.size(); i++) degs.push_back(parse_pos_int(raw_degs.arr[i], "degs[" + std::to_string(i) + "]", true));
    long D = parse_pos_int(get_or_null(data, "D"), "D", true);
    const js::Value& raw_rs = get_or_null(data, "rs");
    if (!raw_rs.is_array() || (long)raw_rs.arr.size() != n_blk + 1) throw ValueError("rs must have length len(shells) + 1");
    std::vector<long> rs;
    for (size_t i = 0; i < raw_rs.arr.size(); i++) rs.push_back(parse_pos_int(raw_rs.arr[i], "rs[" + std::to_string(i) + "]"));
    long r_tot = 0;
    for (long r : rs) r_tot += r;
    Matrix M0 = parse_sym_matrix(get_or_null(data, "M0"), r_tot + 1, "M0");
    const js::Value& raw_As = get_or_null(data, "As");
    if (!raw_As.is_array() || (long)raw_As.arr.size() != D + 1) throw ValueError("As must have length D+1=" + std::to_string(D + 1));
    std::vector<Matrix> As;
    for (long k = 0; k <= D; k++) As.push_back(parse_sym_matrix(raw_As.arr[k], r_tot, "As[" + std::to_string(k) + "]"));
    for (long i = 0; i < r_tot; i++)
        for (long j = 0; j < r_tot; j++)
            if (As[0][i][j] != M0[i][j]) throw ValueError("As[0] != M0[:r,:r] at (" + std::to_string(i) + "," + std::to_string(j) + ")");
    std::vector<Q> z;
    for (long i = 0; i < r_tot; i++) z.push_back(M0[i][r_tot]);
    Q t_fr = M0[r_tot][r_tot];
    const js::Value& raw_Bs = get_or_null(data, "Bs");
    if (!raw_Bs.is_array() || (long)raw_Bs.arr.size() != n_blk) throw ValueError("Bs must have length " + std::to_string(n_blk));
    std::vector<Block> Bs;
    for (long j = 0; j < n_blk; j++) {
        const js::Value& blk_raw = raw_Bs.arr[j];
        if (!blk_raw.is_array() || (long)blk_raw.arr.size() != degs[j] + 1)
            throw ValueError("Bs[" + std::to_string(j) + "] must have length " + std::to_string(degs[j] + 1));
        Block blk;
        for (long k = 0; k <= degs[j]; k++)
            blk.push_back(parse_sym_matrix(blk_raw.arr[k], degs[j] + 1 - k, "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]"));
        Bs.push_back(blk);
    }
    Q claimed_U5 = parse_rat(get_or_null(data, "claimed_U5_bound"), "claimed_U5_bound");
    Q claimed_dens = parse_rat(get_or_null(data, "claimed_density_bound"), "claimed_density_bound");
    if (t_fr / Q(2L) != claimed_U5)
        throw ValueError("t/2 = " + py::format_f((t_fr / Q(2L)).to_double(), 12) + " does not equal claimed_U5_bound = " + py::format_f(claimed_U5.to_double(), 12));
    Arb R_sq_arb = frac_to_arb(R_sq_fr);
    Arb R_arb = R_sq_arb.sqrt();
    Arb cell_vol_lb = V5_arb(R_arb) - frac_to_arb(t_fr / Q(2L));
    if (!(cell_vol_lb > Arb(0L))) throw ValueError("Non-positive truncated cell volume lower bound");
    Arb dens_arb = V5_arb(Arb(1L)) / cell_vol_lb;
    if (!(dens_arb < frac_to_arb(claimed_dens)))
        throw ValueError("Exact 200-bit Arb density " + dens_arb.str() + " is NOT strictly below claimed " + claimed_dens.str());

    double t_psd = util::now();
    exact_ldlt_psd(M0, "M0");
    for (long k = 1; k <= D; k++) exact_ldlt_psd(As[k], "As[" + std::to_string(k) + "]");
    long nb = 0;
    for (long j = 0; j < n_blk; j++)
        for (long k = 0; k <= degs[j]; k++) { exact_ldlt_psd(Bs[j][k], "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]"); nb++; }
    double psd_time = util::now() - t_psd;
    if (verbose) std::printf("[1/5] Exact rational LDL^T PSD PASSED for M0, %ld As, %ld Bs (%.2fs)\n", D, nb, psd_time), std::fflush(stdout);

    std::vector<Poly> H_Bs;
    std::vector<Q> c_Bs;
    for (long j = 0; j < n_blk; j++) {
        auto [Hj, cj] = build_HB_poly_rat(Bs[j], degs[j]);
        H_Bs.push_back(Hj);
        c_Bs.push_back(cj);
    }
    double t_d = util::now();
    js::Value res_D = verify_condition_D(R_arb, shells, d_end_basis, rs, As, z, c_Bs);
    if (hooks.captured) hooks.captured("D", res_D);
    double d_time = util::now() - t_d;
    if (verbose)
        std::printf("[2/5] Condition (D) PASSED (boxes=%lld, max_ub=%s, %.2fs)\n", res_D.at("boxes").as_i64(),
                    py::format_e(res_D.at("max_upper_bound").f, 3).c_str(), d_time), std::fflush(stdout);
    double t_p = util::now();
    std::vector<Witness> witnesses;
    if (shells[0] == Q(107L, 50L)) witnesses = coverage_witnesses();
    js::Value res_P = verify_condition_P(R_arb, shells, d_end_basis, rs, D, As, H_Bs, witnesses, hooks.pair_max_depth);
    if (hooks.captured) hooks.captured("P", res_P);
    double p_time = util::now() - t_p;
    if (verbose) std::printf("[3/5] Condition (P) PASSED (total_boxes=%lld, %.2fs)\n", res_P.at("total_boxes").as_i64(), p_time), std::fflush(stdout);
    double t_t = util::now();
    js::Value res_T = hooks.condition_T ? hooks.condition_T(R_arb, R_sq_arb, shells, degs, Bs) : verify_condition_T(R_arb, R_sq_arb, shells, degs, Bs);
    double t_time = util::now() - t_t;
    if (verbose) {
        std::printf("[4/5] Condition (T) PASSED (total_boxes=%lld, %.2fs)\n", res_T.at("total_boxes").as_i64(), t_time);
        for (const auto& st : res_T.at("shells").arr)
            std::printf("      shell %lld [%s, %s] umax=%s: boxes=%lld, active=%lld\n", st.at("shell_index").as_i64(), st.at("d_lo").s.c_str(),
                        st.at("d_hi").s.c_str(), st.at("umax").s.c_str(), st.at("boxes").as_i64(), st.at("active_pocket_checks").as_i64());
        std::fflush(stdout);
    }
    double total_time = util::now() - t0;
    auto seconds = [](js::Value v, double s) { v.set("seconds", js::Value::real(s)); return v; };
    js::Value receipt = js::Value::object();
    receipt.set("status", js::Value::str("VERIFIED"));
    receipt.set("verifier_version", js::Value::str(VERIFIER_VERSION));
    receipt.set("certificate_path", js::Value::str(cert_file));
    receipt.set("certificate_sha256", js::Value::str(certificate_sha256));
    receipt.set("certificate_type", js::Value::str("d5_coupled_nested_bonferroni_v1"));
    receipt.set("dimension", js::Value::integer(5));
    receipt.set("R_sq", js::Value::str(R_sq_fr.str()));
    js::Value sh = js::Value::array();
    for (const auto& s : shells) sh.push(js::Value::str(s.str()));
    receipt.set("shells", sh);
    receipt.set("d_end_basis", js::Value::str(d_end_basis.str()));
    js::Value dg = js::Value::array();
    for (long d : degs) dg.push(js::Value::integer(d));
    receipt.set("degs", dg);
    receipt.set("D", js::Value::integer(D));
    js::Value rv = js::Value::array();
    for (long r : rs) rv.push(js::Value::integer(r));
    receipt.set("rs", rv);
    receipt.set("exact_U5_bound", js::Value::str((t_fr / Q(2L)).str()));
    receipt.set("exact_U5_float", js::Value::real((t_fr / Q(2L)).to_double()));
    receipt.set("claimed_density_bound", js::Value::str(claimed_dens.str()));
    receipt.set("claimed_density_float", js::Value::real(claimed_dens.to_double()));
    receipt.set("arb_cell_volume_lb", js::Value::str(cell_vol_lb.str()));
    receipt.set("arb_density_enclosure", js::Value::str(dens_arb.str()));
    receipt.set("arb_density_upper_f64", js::Value::real(arb_upper_f64(dens_arb)));
    js::Value checks = js::Value::object();
    js::Value psd = js::Value::object();
    psd.set("passed", js::Value::boolean(true));
    psd.set("seconds", js::Value::real(psd_time));
    checks.set("ldlt_psd", psd);
    checks.set("condition_D", seconds(res_D, d_time));
    checks.set("condition_P", seconds(res_P, p_time));
    checks.set("condition_T", seconds(res_T, t_time));
    receipt.set("checks", checks);
    receipt.set("total_seconds", js::Value::real(total_time));
    if (verbose)
        std::printf("[5/5] VERIFIED! %ld-bit Arb density = %s < %s = %s (total %.2fs)\n", (long)py::ctx.prec, dens_arb.str().c_str(),
                    claimed_dens.str().c_str(), py::format_f(claimed_dens.to_double(), 12).c_str(), total_time), std::fflush(stdout);
    check_runtime_binary64_arrays();
    // quadratic wrapper
    js::Value ext = triple_geometry_extension();
    ext.set("module_sha256", js::Value::str(quadratic_module_sha256()));
    receipt.set("triple_geometry_extension", ext);
    if (receipt_path) util::write_file(*receipt_path, js::dump_indent2(receipt) + "\n");
    return receipt;
}

}  // namespace d5
