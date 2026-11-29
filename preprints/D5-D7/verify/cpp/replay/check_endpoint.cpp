// C++ port of verify/check_endpoint.py: cross-check a fresh D5 or D6 replay and recompute the
// density bound in 400-bit Arb.
//   check_endpoint N REPLAY_OUTPUT_DIR
// Records name the C++ checker source verify/cpp/D{N}/d{N}.cpp where the Python names
// verify/D{N}/verify_d{N}_bonferroni.py. Positive semidefiniteness is checked as in Python, by
// the signs of the characteristic polynomial coefficients of -A (FLINT fmpq_mat_charpoly).
#include <flint/fmpq_mat.h>
#include <flint/fmpq_poly.h>

#include <cmath>
#include <map>
#include <set>

#include "../common/arbx.hpp"
#include "../common/cli.hpp"
#include "canon5.hpp"
#include "dims.hpp"
#include "polymeta.hpp"
#include "stages.hpp"

using js::Value;
using py::Arb;
using py::Q;
using py::require;

static const std::map<long, std::string> DISPLAY = {{5, "0.504437299023207"}, {6, "0.400340550250618"}};
static const std::map<long, std::vector<long>> EXPECTED_COUNTS = {{5, {16, 174998, 12042}}, {6, {74, 1493156, 7423}}};
static const std::map<long, long> POLYNOMIAL_BOXES = {{5, 102983}, {6, 1948951}};
static const long D5_COMPONENTS = 858;

static Value read(const std::string& path) {
    js::ParseOptions o;
    o.reject_duplicate_keys = true;
    o.reject_constants = true;
    o.duplicate_formatter = [path](const std::string&) { return "duplicate field in " + path; };
    o.constant_message = "nonfinite token";
    return js::parse_bytes(util::read_file(path), o);  // json.loads(Path.read_bytes(), ...)
}
static std::string digest(const std::string& p) { return util::sha256_file(p); }
static Q exact(const Value& v) {
    require(v.is_int() || v.is_str(), "non-exact value " + js::dump(v));
    return cli::fraction(v);
}
static Arb ball(const Value& v) { return Arb::from_fmpq(exact(v)); }
static long count(const Value& v, long expected = -1) {
    require(v.is_int() && v.as_i64() >= 0, "non-integral count " + js::dump(v));
    require(expected < 0 || v.as_i64() == expected);
    return v.as_i64();
}

static void independent_cover(const Value& leaves, const Value& roots, const Value& shells) {
    require(roots.size() == shells.size());
    for (size_t index = 0; index < roots.size(); index++) {
        std::vector<Q> root;
        for (const auto& x : roots.at((long)index).arr) root.push_back(exact(x));
        Q top = Q(1L) - Q(2L) / exact(shells.at((long)index)).pow(2);
        for (int i = 0; i < 3; i++) require(root[2 * i] == Q(-1L) && root[2 * i + 1] >= top);
        std::vector<std::vector<Q>> boxes;
        for (const auto& leaf : leaves.arr)
            if (js::equal(leaf.at("shell_index"), Value::integer((long)index))) {
                std::vector<Q> b;
                for (const auto& x : leaf.at("box").arr) b.push_back(exact(x));
                boxes.push_back(b);
            }
        require(!boxes.empty());
        Q volume(0L);
        for (const auto& box : boxes) {
            for (int i = 0; i < 3; i++) require(root[2 * i] <= box[2 * i] && box[2 * i] < box[2 * i + 1] && box[2 * i + 1] <= root[2 * i + 1]);
            volume += (box[1] - box[0]) * (box[3] - box[2]) * (box[5] - box[4]);
        }
        require(volume == (root[1] - root[0]) * (root[3] - root[2]) * (root[5] - root[4]));
        for (size_t i = 0; i < boxes.size(); i++)
            for (size_t j = i + 1; j < boxes.size(); j++) {
                const auto &a = boxes[i], &b = boxes[j];
                bool apart = false;
                for (int k = 0; k < 3 && !apart; k++) apart = a[2 * k + 1] <= b[2 * k] || b[2 * k + 1] <= a[2 * k];
                require(apart, "leaves overlap");
            }
    }
}

static void psd(const Value& matrix, long width) {
    require((long)matrix.size() == width);
    for (const auto& row : matrix.arr) require((long)row.size() == width);
    fmpq_mat_t negative, transpose;
    fmpq_mat_init(negative, width, width);
    fmpq_mat_init(transpose, width, width);
    for (long i = 0; i < width; i++)
        for (long j = 0; j < width; j++) {
            Q q = -cli::fraction(matrix.at(i).at(j));
            fmpq_set(fmpq_mat_entry(negative, i, j), q.v);
        }
    fmpq_mat_transpose(transpose, negative);
    bool symmetric = fmpq_mat_equal(negative, transpose);
    fmpq_poly_t cp;
    fmpq_poly_init(cp);
    fmpq_mat_charpoly(cp, negative);
    bool nonneg = true;
    fmpq_t c;
    fmpq_init(c);
    for (slong k = 0; k < fmpq_poly_length(cp); k++) {
        fmpq_poly_get_coeff_fmpq(c, cp, k);
        if (fmpq_sgn(c) < 0) nonneg = false;
    }
    fmpq_clear(c);
    fmpq_poly_clear(cp);
    fmpq_mat_clear(negative);
    fmpq_mat_clear(transpose);
    require(symmetric);
    require(nonneg);
}

static Value check(long dim, const std::string& directory_in) {
    require(dim == 5 || dim == 6);
    std::string directory = util::resolve(directory_in);
    std::string package = cli::package_root();
    std::string path = util::join(package, "data/D" + std::to_string(dim) + "/D" + std::to_string(dim) + "_BONF_R8_5_2BLK.json");
    dims::Ops ops = dims::ops(dim);
    std::string verifier = ops.verifier_source;
    Value certificate = read(path);
    Value fresh = read(util::join(directory, "FRESH_COMPLETE.json"));
    require(fresh.at("verifier_sha256").s == digest(verifier));
    require(fresh.at("status").s == std::string("COMPLETE_FRESH_") + (dim == 5 ? "PARTITIONED" : "MONOLITHIC") + "_ALL_PACKINGS_PROOF_PASS");
    require(fresh.at("archived_numerical_signs_consumed").is_bool() && !fresh.at("archived_numerical_signs_consumed").b);
    std::string lemma_name = dim == 5 ? "T/CANONICAL_T_LEMMA.json" : "fresh_T.json";
    std::vector<std::pair<std::string, std::string>> files = {
        {"complete", "complete/COMPLETE.json"}, {"receipt", "complete/receipt.json"}, {"global", "complete/global_passage.json"}, {"T_lemma", lemma_name}};
    std::vector<Value> recs;
    for (const auto& [key, filename] : files) {
        require(fresh.at(key + "_sha256").s == digest(util::join(directory, filename)));
        recs.push_back(read(util::join(directory, filename)));
    }
    const Value &complete = recs[0], &receipt = recs[1], &passage = recs[2], &triple = recs[3];
    require(complete.at("status").s == "COMPLETE_FACTORED_PROOF_PASS" && receipt.at("status").s == "VERIFIED" && passage.at("status").s == "PASS" &&
            triple.at("status").s == "CANONICAL_T_ONLY_PASS");
    for (const Value* item : std::initializer_list<const Value*>{&fresh, &complete, &receipt, &triple}) require(item->at("certificate_sha256").s == digest(path));
    for (const Value* item : std::initializer_list<const Value*>{&certificate, &fresh, &complete, &receipt, &passage}) require(js::equal(item->at("dimension"), Value::integer(dim)));
    require(complete.at("receipt_sha256").s == fresh.at("receipt_sha256").s);
    if (dim == 5) {
        std::string reference = passage.at("certificate_receipt").s;
        require(reference == util::join(directory, "complete/receipt.json") && digest(reference) == complete.at("receipt_sha256").s);
        require(count(passage.at("covered_witness_orientations")) == 2);
    } else {
        require(passage.at("receipt_sha256").s == complete.at("receipt_sha256").s && passage.at("certificate_sha256").s == digest(path));
    }
    require(complete.at("global_sha256").s == fresh.at("global_sha256").s && count(complete.at("identity_negative_controls_passed")) == 5);
    for (const Value* item : std::initializer_list<const Value*>{&fresh, &complete, &receipt, &passage}) require(js::equal(item->at("claimed_density_bound"), certificate.at("claimed_density_bound")));
    Value controls = read(util::join(directory, "domain_controls.json"));
    Value counts_want = Value::object();
    counts_want.set("D", Value::integer(4));
    counts_want.set("P", Value::integer(10));
    counts_want.set("T", Value::integer(3));
    require(controls.at("status").s == "PASS" && js::equal(controls.at("counts"), counts_want));
    require(controls.at("controls").size() == 17);
    for (const auto& item : controls.at("controls").arr) require(item.at("status").s == "EXPECTED_REJECTION");
    require(controls.at("candidate").s == path && controls.at("verifier").s == verifier);
    for (size_t i = 0; i < 17; i++) require(controls.at("controls").at((long)i).at("stage").s == (i < 4 ? "D" : i < 14 ? "P" : "T"));
    require(triple.at("canonical_verifier_sha256").s == digest(verifier));
    const Value& dependency = receipt.at("T_proof_dependency");
    require(receipt.at("proof_mode").s == "FRESH_PSD_D_P_AND_EXACT_T_INPUT_IDENTITY");
    require(dependency.at("source_T_lemma_sha256").s == fresh.at("T_lemma_sha256").s && dependency.at("source_T_lemma").s == util::join(directory, lemma_name));
    require(dependency.at("source_certificate_sha256").s == digest(path) && dependency.at("T_boxes_are_inherited_from_source").is_bool() &&
            dependency.at("T_boxes_are_inherited_from_source").b);
    Value receipt_T = receipt.at("checks").at("condition_T");
    if (receipt_T.contains("seconds")) receipt_T.erase("seconds");
    require(js::equal(receipt_T, triple.at("checks").at("condition_T")));
    Value inputs = stages::normalized_T(certificate);
    require(js::equal(triple.at("T_inputs"), inputs));
    js::DumpOptions compact;
    compact.sort_keys = true;
    compact.compact = true;
    require(triple.at("T_input_sha256").s == util::sha256_hex(js::dump(inputs, compact)));
    const Value& shells_T = triple.at("checks").at("condition_T").at("shells");
    long tsum = 0;
    for (const auto& row : shells_T.arr) tsum += count(row.at("boxes"));
    require(shells_T.size() == certificate.at("shells").size() && count(triple.at("checks").at("condition_T").at("total_boxes")) == tsum);
    for (size_t j = 0; j < shells_T.arr.size(); j++) {
        const Value& row = shells_T.arr[j];
        require(count(row.at("shell_index")) == (long)j && exact(row.at("d_hi")) == exact(certificate.at("shells").at((long)j)));
        require(exact(row.at("d_lo")) == (j == 0 ? Q(2L) : exact(certificate.at("shells").at((long)j - 1))));
        require(exact(row.at("umax")) == Q(1L) - Q(2L) / exact(certificate.at("shells").at((long)j)).pow(2) &&
                count(row.at("active_pocket_checks")) <= row.at("boxes").as_i64());
    }
    Value lemma_report = Value::object();
    auto bound_lemma = [&](const Value& lemma) -> std::string {
        long precision = py::ctx.prec;  // loading the checker resets the global Arb precision
        std::string identity;
        try {
            ops.init();
            Value data;
            Q rho;
            std::vector<Q> shells;
            std::vector<long> degs;
            std::vector<py::Block> Bs;
            ops.parse_inputs(path, data, rho, shells, degs, Bs);
            identity = polymeta::exact_identity(data);
            require(lemma.at("exact_polynomial_input_sha256").s == identity);
            require(polymeta::audit(data, ops.lemma_namespace, shells, degs, Bs, lemma));
        } catch (...) {
            py::ctx.prec = precision;
            throw;
        }
        py::ctx.prec = precision;
        return identity;
    };
    if (dim == 6) {
        Value global_tests = read(util::join(directory, "global_controls.json"));
        require(global_tests.at("status").s == "PASS" && global_tests.at("receipt_sha256").s == fresh.at("receipt_sha256").s);
        Value poly = read(util::join(directory, "polynomial_input_audit.json"));
        require(poly.at("receipt_sha256").s == fresh.at("T_lemma_sha256").s && poly.at("root_arrays_and_errors_recomputed").b);
        require(js::equal(poly.at("polynomial_boxes"), fresh.at("polynomial_boxes")) && poly.at("polynomial_boxes").as_i64() == POLYNOMIAL_BOXES.at(6));
        std::set<std::string> distinct;
        for (const auto& c : poly.at("negative_controls").arr) distinct.insert(c.s);
        require(distinct.size() == 8);
        require(poly.at("status").s == "INDEPENDENT_POLYNOMIAL_LEMMA_INPUT_BINDING_PASS" && poly.at("complete_T_present").b);
        require(poly.at("certificate_sha256").s == digest(path) && poly.at("verifier_sha256").s == digest(verifier));
        require(js::equal(poly.at("T_boxes"), triple.at("checks").at("condition_T").at("total_boxes")));
        for (const auto& [key, filename] : std::vector<std::pair<std::string, std::string>>{
                 {"domain_controls", "domain_controls.json"}, {"global_controls", "global_controls.json"}, {"polynomial_metadata", "polynomial_input_audit.json"}})
            require(fresh.at(key + "_sha256").s == digest(util::join(directory, filename)));
        require(count(fresh.at("T_boxes")) == triple.at("checks").at("condition_T").at("total_boxes").as_i64() && fresh.at("package_inputs_unchanged").b);
        const Value& lemma = triple.at("checks").at("condition_T").at("polynomial_nonpositivity_lemma");
        std::string identity = bound_lemma(lemma);
        require(poly.at("exact_polynomial_input_sha256").s == identity && lemma.at("total_boxes").as_i64() == POLYNOMIAL_BOXES.at(6));
        lemma_report.set("exact_input_sha256", Value::str(identity));
        lemma_report.set("polynomial_boxes", lemma.at("total_boxes"));
        lemma_report.set("records_checked", Value::integer(1));
        lemma_report.set("root_arrays_recomputed", Value::boolean(true));
    } else {
        long nparts = 0;
        for (const auto& name : util::list_dir(util::join(directory, "T/components")))
            if (name.rfind("part-", 0) == 0 && name.size() > 5 && name.substr(name.size() - 5) == ".json") nparts++;
        require(fresh.at("component_count").as_i64() == nparts && nparts == D5_COMPONENTS);
        require(fresh.at("exact_cover_rechecked").b && fresh.at("all_T_components_reproved_in_this_output_directory").b);
        std::string logtext = util::read_file(util::join(directory, "global_controls.log"));
        std::vector<std::string> log;
        size_t p0 = 0;
        while (p0 < logtext.size()) {
            size_t e = logtext.find('\n', p0);
            if (e == std::string::npos) e = logtext.size();
            log.push_back(logtext.substr(p0, e - p0));
            p0 = e + 1;
        }
        require(!log.empty() && log.back() == "D5 GLOBAL-PASSAGE REGRESSIONS PASSED");
        require(js::parse(log[0]).at(-1L).s == util::join(directory, "complete/receipt.json"));
        std::string manifest_path = util::join(directory, "T/partition.json");
        std::string partition_hash = digest(manifest_path);
        Value manifest = read(manifest_path);
        const Value& leaves = manifest.at("components");
        require((long)leaves.size() == D5_COMPONENTS);
        std::map<std::string, Value> polynomial_inputs;
        std::vector<std::string> order;
        long total = 0;
        size_t nsh = certificate.at("shells").size();
        std::vector<long> sb(nsh, 0), sa(nsh, 0);
        std::vector<std::vector<Value>> su(nsh);
        js::DumpOptions sorted;
        sorted.sort_keys = true;
        for (size_t index = 0; index < leaves.arr.size(); index++) {
            const Value& leaf = leaves.arr[index];
            require(leaf.at("index").is_int() && leaf.at("index").as_i64() == (long)index);
            char name[32];
            std::snprintf(name, sizeof name, "part-%05zu.json", index);
            Value rec = read(util::join(directory, std::string("T/components/") + name));
            require(rec.at("status").s == "CANONICAL_T_COMPONENT_PASS" && js::equal(rec.at("component"), leaf));
            require(rec.at("partition_sha256").s == partition_hash && js::equal(rec.at("certificate_sha256"), fresh.at("certificate_sha256")));
            require(js::equal(rec.at("verifier_sha256"), fresh.at("verifier_sha256")) && rec.at("condition_T").at("passed").b);
            const Value& lemma = rec.at("condition_T").at("polynomial_nonpositivity_lemma");
            require(lemma.at("status").s == "COMPLETE_OUTWARD_POLYNOMIAL_NONPOSITIVITY_PASS" && lemma.at("total_boxes").as_i64() == POLYNOMIAL_BOXES.at(5));
            require(lemma.at("compile_and_environment").at("IEEE754_environment_pass").b);
            Value stable = lemma;
            stable.erase("elapsed_seconds");
            Value ce = stable.at("compile_and_environment");
            ce.erase("binary_sha256");
            stable.set("compile_and_environment", ce);
            std::string key = js::dump(stable, sorted);
            if (!polynomial_inputs.count(key)) { polynomial_inputs[key] = lemma; order.push_back(key); }
            total += count(rec.at("condition_T").at("total_boxes"));
            const Value& row = rec.at("condition_T").at("shells");
            require(row.size() == 1 && count(row.at(0L).at("shell_index")) == leaf.at("shell_index").as_i64() &&
                    count(row.at(0L).at("boxes")) == rec.at("condition_T").at("total_boxes").as_i64());
            long s = leaf.at("shell_index").as_i64();
            sb[s] += row.at(0L).at("boxes").as_i64();
            sa[s] += count(row.at(0L).at("active_pocket_checks"));
            su[s].push_back(row.at(0L).at("max_zero_region_ub"));
        }
        require(polynomial_inputs.size() == 1 && total == triple.at("checks").at("condition_T").at("total_boxes").as_i64());
        const Value& finals = triple.at("checks").at("condition_T").at("shells");
        require(finals.size() == nsh);
        for (size_t s = 0; s < nsh; s++) {
            const Value& fr = finals.at((long)s);
            require(fr.at("boxes").as_i64() == sb[s] && fr.at("active_pocket_checks").as_i64() == sa[s]);
            bool have = false;
            double upper = 0;
            for (const auto& u : su[s])
                if (!u.is_null()) { double x = u.as_double(); if (!have || x > upper) upper = x; have = true; }
            require(have && js::equal(fr.at("max_zero_region_ub"), Value::real(upper)));
        }
        const Value& lemma = polynomial_inputs.at(order[0]);
        std::string identity = bound_lemma(lemma);
        long precision = py::ctx.prec;
        ops.init();
        std::vector<canon5::Box> roots;
        for (const auto& s : certificate.at("shells").arr) roots.push_back(canon5::root_bounds(cli::fraction(s)));
        py::ctx.prec = precision;
        const Value& mroots = manifest.at("roots");
        require(mroots.size() == roots.size());
        for (size_t j = 0; j < roots.size(); j++)
            for (int k = 0; k < 6; k++) require(cli::fraction(mroots.at((long)j).at(k)) == roots[j][k]);
        require(canon5::verify_cover(leaves, roots));
        independent_cover(leaves, mroots, certificate.at("shells"));
        lemma_report.set("exact_input_sha256", Value::str(identity));
        lemma_report.set("polynomial_boxes", lemma.at("total_boxes"));
        lemma_report.set("records_checked", Value::integer((long)leaves.size()));
        lemma_report.set("root_arrays_recomputed", Value::boolean(true));
        lemma_report.set("exact_cover_rechecked", Value::boolean(true));
    }
    const Value& stages_ = receipt.at("checks");
    for (const char* key : {"ldlt_psd", "condition_D", "condition_P", "condition_T"}) require(stages_.at(key).at("passed").is_bool() && stages_.at(key).at("passed").b);
    std::vector<long> counts = {count(stages_.at("condition_D").at("boxes")), count(stages_.at("condition_P").at("total_boxes")),
                                count(stages_.at("condition_T").at("total_boxes"))};
    require(counts == EXPECTED_COUNTS.at(dim), "box counts differ");
    require(triple.at("checks").at("condition_T").at("passed").b && triple.at("checks").at("condition_T").at("total_boxes").as_i64() == counts[2]);
    long width = 0;
    for (const auto& r : certificate.at("rs").arr) width += r.as_i64();
    const Value& bordered = certificate.at("M0");
    Value top = Value::array();
    for (size_t i = 0; i + 1 < bordered.size(); i++) {
        Value row = Value::array();
        for (size_t j = 0; j + 1 < bordered.arr[i].size(); j++) row.push(bordered.arr[i].arr[j]);
        top.push(row);
    }
    require(js::equal(top, certificate.at("As").at(0L)));
    psd(bordered, width + 1);
    require((long)certificate.at("As").size() == certificate.at("D").as_i64() + 1);
    for (size_t k = 1; k < certificate.at("As").size(); k++) psd(certificate.at("As").at((long)k), width);
    require(certificate.at("degs").size() == certificate.at("Bs").size());
    long nblocks = 0;
    for (size_t j = 0; j < certificate.at("degs").size(); j++) {
        long degree = certificate.at("degs").at((long)j).as_i64();
        const Value& block = certificate.at("Bs").at((long)j);
        require((long)block.size() == degree + 1);
        for (size_t index = 0; index < block.size(); index++) psd(block.at((long)index), degree + 1 - (long)index);
        nblocks += (long)block.size();
    }
    Q loss = exact(bordered.at(-1L).at(-1L)) / Q(2L);
    require(loss == exact(certificate.at("claimed_U" + std::to_string(dim) + "_bound")) && loss == exact(passage.at("exact_U" + std::to_string(dim) + "_bound")));
    Q radius_sq = exact(certificate.at("R_sq"));
    require(Q(3L, 2L) < radius_sq && radius_sq < Q(2L));
    require(exact(certificate.at("shells").at(-1L)).pow(2) >= Q(12L) - Q(4L) / (radius_sq - Q(1L)));
    require(exact(certificate.at("shells").at(-1L)).pow(2) < Q(4L) * radius_sq);
    require(exact(certificate.at("d_end_basis")).pow(2) >= Q(4L) * radius_sq);
    Arb unit = dim == 5 ? 8L * py::pow(Arb::pi(), 2L) / 15L : py::pow(Arb::pi(), 3L) / 6L;
    Arb denominator = unit * py::pow(Arb::from_fmpq(radius_sq).sqrt(), dim) - Arb::from_fmpq(loss);
    require(denominator > 0L);
    Arb value = unit / denominator;
    Arb enclosure;
    require(arb_set_str(enclosure.v, passage.at("arb_density_enclosure").s.c_str(), py::ctx.prec) == 0, "invalid string for arb()");
    require(arb_overlaps(value.v, enclosure.v));
    require(value < ball(certificate.at("claimed_density_bound")) && ball(certificate.at("claimed_density_bound")) < ball(Value::str(DISPLAY.at(dim))));
    Value result = Value::object();
    result.set("status", Value::str("PASS"));
    result.set("scope", Value::str("all packings"));
    result.set("dimension", Value::integer(dim));
    result.set("strict_ceiling", Value::str(DISPLAY.at(dim)));
    result.set("density", Value::str(value.str()));
    result.set("radius_squared", Value::str(radius_sq.str()));
    result.set("cap_loss", Value::str(loss.str()));
    Value cv = Value::array();
    for (long c : counts) cv.push(Value::integer(c));
    result.set("D_P_T_boxes", cv);
    result.set("exact_PSD_blocks", Value::integer(1 + certificate.at("D").as_i64() + nblocks));
    result.set("certificate_sha256", Value::str(digest(path)));
    result.set("polynomial_lemma", lemma_report);
    Value stored = read(util::join(package, "data/D" + std::to_string(dim) + "/endpoint-2026-11-25.json"));
    for (const char* key : {"status", "scope", "dimension", "strict_ceiling", "density", "radius_squared", "cap_loss", "D_P_T_boxes", "exact_PSD_blocks",
                            "certificate_sha256"})
        require(js::equal(stored.at(key), result.at(key)), key);
    return result;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("run without -O: every check here is an assertion (C++: built with NDEBUG)");
        if (argc != 3 || (std::string(argv[1]) != "5" && std::string(argv[1]) != "6")) throw cli::SystemExit("usage: check_endpoint 5|6 REPLAY_OUTPUT_DIR");
        py::ctx.prec = 400;
        long dim = std::atol(argv[1]);
        Value result = check(dim, argv[2]);
        std::cout << js::dump_indent2(result) << std::endl;
        std::cout << "ENDPOINT D" << dim << ": PASS" << std::endl;
        return 0;
    });
}
