// C++ port of verify/D7/endpoint7.py: the endpoint consumer for the D7 certificate. It binds the
// verifier receipt to the certificate and rechecks the endpoint arithmetic with code that shares
// nothing with the verifier module d7.cpp (it uses only the shared layer: JSON, Fraction, Arb).
//   endpoint_d7 [--receipt-from-earlier-verifier] [--seeded-from-earlier-verifier]
//               CERT RECEIPT OUT_JSON [COMPONENT_DIR [SEEDED_DIR]]
// Fresh receipts must name the SHA-256 of the verifier source manifest. The quick tier passes
// --receipt-from-earlier-verifier, because the
// shipped receipt was written by the earlier Python verifier, whose digest is pinned in
// earlier_verifier.hpp. The fast tier's six seeded component records were written by that verifier
// too; --seeded-from-earlier-verifier lets exactly those six records carry its digest.
#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string_view>

#include "earlier_verifier.hpp"
#include "identity.hpp"
#include "../common/arbx.hpp"
#include "../common/cli.hpp"
#include "../common/json.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/rational.hpp"
#include "../common/util.hpp"

using py::Arb;
using py::Q;

namespace {
struct AttributeError : py::Exception {
    explicit AttributeError(const std::string& m) : py::Exception(m) {}
    const char* type_name() const override { return "AttributeError"; }
};
}  // namespace

[[noreturn]] static void fail(const std::string& msg) { throw cli::SystemExit("ENDPOINT FAILED: " + msg); }

static const js::Value& get_or_null(const js::Value& d, std::string_view k) {
    static const js::Value none;
    if (!d.is_object()) throw AttributeError("'" + std::string(d.is_array() ? "list" : d.is_str() ? "str" : d.is_null() ? "NoneType" : d.is_bool() ? "bool" : d.is_float() ? "float" : "int") + "' object has no attribute 'get'");
    const js::Value* p = d.get(std::string(k));
    return p ? *p : none;
}

static std::string py_repr_value(const js::Value& v) {
    if (v.is_str()) return js::py_repr_str(v.s);
    if (v.is_float()) return py::float_repr(v.f);
    if (v.is_bool()) return v.b ? "True" : "False";
    if (v.is_null()) return "None";
    return js::dump(v);
}

// rat(x): a string only, then Fraction(x).
static Q rat(const js::Value& x) {
    if (!x.is_str()) fail("non-string rational " + py_repr_value(x));
    return Q::parse(x.s);
}

static std::string path_str(const std::string& p) {  // str(Path(p)): drop '.' parts and repeated slashes
    std::vector<std::string> parts;
    std::stringstream ss(p);
    std::string tok;
    while (std::getline(ss, tok, '/'))
        if (!tok.empty() && tok != ".") parts.push_back(tok);
    std::string out = !p.empty() && p[0] == '/' ? "/" : "";
    for (size_t i = 0; i < parts.size(); i++) out += (i ? "/" : "") + parts[i];
    return out.empty() ? "." : out;
}

// Faddeev-LeVerrier over Q: true iff every coefficient of det(xI + M) is >= 0.
static bool charpoly_nonneg(const std::vector<std::vector<Q>>& M) {
    size_t n = M.size();
    std::vector<std::vector<Q>> Mk(n, std::vector<Q>(n, Q(0L)));
    std::vector<Q> c{Q(1L)};
    for (size_t k = 1; k <= n; k++) {
        std::vector<std::vector<Q>> T(n, std::vector<Q>(n));
        for (size_t i = 0; i < n; i++)
            for (size_t j = 0; j < n; j++) T[i][j] = Mk[i][j] + (i == j ? c.back() : Q(0L) * c.back());
        std::vector<std::vector<Q>> N(n, std::vector<Q>(n));
        for (size_t i = 0; i < n; i++)
            for (size_t j = 0; j < n; j++) {
                Q s(0L);
                for (size_t l = 0; l < n; l++) s += M[i][l] * T[l][j];
                N[i][j] = s;
            }
        Mk = N;
        Q tr(0L);
        for (size_t i = 0; i < n; i++) tr += Mk[i][i];
        c.push_back(-tr / Q((long)k));
    }
    for (size_t k = 0; k <= n; k++) {
        Q v = (k % 2 == 0) ? c[k] : -c[k];
        if (v < Q(0L)) return false;
    }
    return true;
}

static Q amax(const Q& x, const Q& y) { return (x * x + y * y - Q(4L)) / (Q(2L) * x * y); }

using Cell = std::pair<Q, Q>;
// intervals[i] for i < n must be the exact equal split of [lo, top]; returns top.
static Q check_grid(const std::map<long, Cell>& intervals, const Q& lo, long n, const std::string& what) {
    bool keys_ok = (long)intervals.size() == n;
    if (keys_ok) {
        long i = 0;
        for (const auto& kv : intervals) keys_ok = keys_ok && kv.first == i++;
    }
    if (!keys_ok) fail(what + ": grid indices");
    Q top = intervals.at(n - 1).second;
    for (long i = 0; i < n; i++) {
        const Cell& c = intervals.at(i);
        if (!(c.first == lo + (top - lo) * Q(i, n) && c.second == lo + (top - lo) * Q(i + 1, n))) fail(what + ": slice " + std::to_string(i) + " is not the exact grid cell");
    }
    return top;
}

using Key = std::vector<long>;  // kind ('P' or 'T') followed by the indices

static std::string key_tuple_repr(const Key& k) {  // ('P', 0, 0, 0, 0, 0)
    std::string s = std::string("('") + (char)k[0] + "'";
    for (size_t i = 1; i < k.size(); i++) s += ", " + std::to_string(k[i]);
    return s + ")";
}

static long to_index(const js::Value& v) {
    if (v.is_bool()) return v.b ? 1 : 0;
    if (v.is_int()) return v.as_i64();
    throw py::TypeError("'" + std::string(v.is_float() ? "float" : "object") + "' object cannot be interpreted as an integer");
}

struct VerifierHashes {
    std::string main_hash;    // the receipt's verifier
    std::string seeded_hash;  // the seeded records' verifier
};

static long check_components(const js::Value& cert, const js::Value& rec, const std::string& comp_dir, const std::set<std::string>& seeded_names,
                             const VerifierHashes& vh) {
    std::vector<Q> shells;
    for (const auto& s : cert.at("shells").arr) shells.push_back(rat(s));
    Q R_sq = rat(cert.at("R_sq"));
    const js::Value& partition = rec.at("partition");
    long n_pd = to_index(partition.at("n_pd")), n_pu = to_index(partition.at("n_pu")), n_t = to_index(partition.at("n_t"));
    long nseg = (long)shells.size() + 1;
    std::set<Key> expected;
    for (long a = 0; a < nseg; a++)
        for (long b = a; b < nseg; b++)
            for (long i1 = 0; i1 < n_pd; i1++)
                for (long i2 = 0; i2 < n_pd; i2++)
                    for (long iu = 0; iu < n_pu; iu++) expected.insert({'P', a, b, i1, i2, iu});
    for (long s = 0; s < (long)shells.size(); s++)
        for (long ia = 0; ia < n_t; ia++)
            for (long ib = 0; ib < n_t; ib++)
                for (long ic = 0; ic < n_t; ic++) expected.insert({'T', s, ia, ib, ic});
    std::map<std::string, js::Value> stamp;
    for (const char* k : {"certificate_sha256", "verifier_sha256"}) stamp[k] = rec.at(k);
    std::map<Key, std::pair<std::vector<Q>, long>> seen;
    for (const auto& name : util::list_dir(comp_dir)) {  // sorted names
        const auto bytes = util::read_file(util::join(comp_dir, name));
        const bool seeded = seeded_names.count(name.substr(0, name.size() - 5)) > 0;
        if (seeded && util::sha256_hex(bytes) != d7::shipped_components.at(name)) fail("reused record " + name + " differs from the shipped record");
        js::Value r = js::parse(bytes);
        Key key;
        std::string want_name;  // "_".join(str(x) for x in key) + ".json"
        const js::Value& comp = get_or_null(r, "component");
        bool key_ok = comp.is_array() && !comp.arr.empty() && comp.arr[0].is_str() && comp.arr[0].s.size() == 1;
        if (key_ok) {
            key.push_back((unsigned char)comp.arr[0].s[0]);
            want_name = comp.arr[0].s;
            for (size_t i = 1; i < comp.arr.size() && key_ok; i++) {
                const js::Value& e = comp.arr[i];
                // Python tuples compare 1 == 1.0 == True, so such elements still find their key; the file name check
                // then compares str(x) ("1.0", "True").
                if (e.is_int() && e.num.size() <= 18) { key.push_back(e.as_i64()); want_name += "_" + e.num; }
                else if (e.is_bool()) { key.push_back(e.b ? 1 : 0); want_name += std::string("_") + (e.b ? "True" : "False"); }
                else if (e.is_float() && std::isfinite(e.f) && e.f == std::floor(e.f) && std::fabs(e.f) < 1e15) { key.push_back((long)e.f); want_name += "_" + py::float_repr(e.f); }
                else key_ok = false;
            }
        }
        if (!key_ok || !expected.count(key) || seen.count(key)) fail("unexpected or duplicate component record " + name);
        want_name += ".json";
        if (name != want_name) fail("record name " + name + " does not match its component");
        std::string key_repr = key_tuple_repr(key);
        if (!js::equal(get_or_null(r, "status"), js::Value::str("PASS")) || !js::equal(get_or_null(r, "partition"), partition))
            fail("component " + key_repr + " status or partition");
        for (const auto& [k, v] : stamp) {
            js::Value want = v;
            if (k == "verifier_sha256" && seeded) want = js::Value::str(vh.seeded_hash);
            if (!js::equal(get_or_null(r, k), want) || !js::equal(get_or_null(r, "worker_" + k), want)) fail("component " + key_repr + " ran on a different certificate or verifier");
        }
        const js::Value& boxes = get_or_null(r, "boxes");
        if (!boxes.is_int() || boxes.as_i64() < 0 || boxes.as_i64() > 5972646) fail("component " + key_repr + " box count");
        std::vector<Q> box;
        for (const auto& x : r.at("box").arr) box.push_back(rat(x));
        bool box_ok = box.size() == 6;
        for (int i = 0; box_ok && i < 3; i++) box_ok = box[2 * i] < box[2 * i + 1];
        if (!box_ok) fail("component " + key_repr + " box");
        seen[key] = {box, boxes.as_i64()};
    }
    {
        long missing = 0;
        for (const auto& k : expected) if (!seen.count(k)) missing++;
        if (missing) fail(std::to_string(missing) + " components missing");
    }
    long p_boxes = 0;
    std::vector<long> t_by_shell(shells.size(), 0);
    for (const auto& [k, v] : seen) {
        if (k[0] == 'P') p_boxes += v.second;
        else t_by_shell[k[1]] += v.second;
    }
    const js::Value& cp = rec.at("checks").at("condition_P");
    const js::Value& ct = rec.at("checks").at("condition_T");
    js::Value want_shell = js::Value::array();
    for (long b : t_by_shell) want_shell.push(js::Value::integer(b));
    if (!js::equal(js::Value::integer(p_boxes), cp.at("total_boxes")) || !js::equal(want_shell, ct.at("boxes_by_shell")))
        fail("component box counts do not sum to the receipt totals");
    // (T): each shell's n_t^3 boxes tile [-1, top]^3 with top >= 1 - 2/s^2 (a binary64 value).
    for (long s = 0; s < (long)shells.size(); s++) {
        bool have_top = false;
        Q top;
        for (int axis = 0; axis < 3; axis++) {
            std::map<long, Cell> cells;
            for (const auto& [k, v] : seen) {
                if (k[0] == 'T' && k[1] == s) {
                    Cell cell{v.first[2 * axis], v.first[2 * axis + 1]};
                    auto it = cells.find(k[2 + axis]);
                    if (it == cells.end()) cells.emplace(k[2 + axis], cell);
                    else if (!(it->second.first == cell.first && it->second.second == cell.second)) fail("T shell " + std::to_string(s) + ": inconsistent cell on axis " + std::to_string(axis));
                }
            }
            Q t = check_grid(cells, Q(-1L), n_t, "T shell " + std::to_string(s) + " axis " + std::to_string(axis));
            if (have_top && t != top) fail("T shell " + std::to_string(s) + ": axes differ");
            top = t;
            have_top = true;
        }
        if (top < Q(1L) - Q(2L) / (shells[s] * shells[s]) || Q::from_double(top.to_double()) != top)
            fail("T shell " + std::to_string(s) + ": root cube misses the legal inner products");
    }
    // (P): segment a is [anchor_a, anchor_{a+1}], the last anchor >= 2R; u runs over [-1, top] with top >= amax(upper ends).
    std::map<std::pair<long, long>, Cell> ends;
    for (const auto& [k, v] : seen) {
        if (k[0] != 'P') continue;
        for (int j = 0; j < 2; j++) {
            long seg = j == 0 ? k[1] : k[2], idx = j == 0 ? k[3] : k[4];
            Cell cell{v.first[2 * j], v.first[2 * j + 1]};
            auto it = ends.find({seg, idx});
            if (it == ends.end()) ends.emplace(std::make_pair(seg, idx), cell);
            else if (!(it->second.first == cell.first && it->second.second == cell.second)) fail("P segment " + std::to_string(seg) + ": inconsistent radial cell");
        }
    }
    std::vector<Q> anchors{Q(2L)};
    for (const auto& s : shells) anchors.push_back(s);
    std::map<long, Q> seg_top;
    for (long seg = 0; seg < nseg; seg++) {
        std::map<long, Cell> cells;
        for (long i = 0; i < n_pd; i++) cells.emplace(i, ends.at({seg, i}));
        Q t = check_grid(cells, anchors[seg], n_pd, "P segment " + std::to_string(seg));
        if (seg < nseg - 1 && t != shells[seg]) fail("P segment " + std::to_string(seg) + " does not end at its shell");
        if (seg == nseg - 1 && t * t < Q(4L) * R_sq) fail("last P segment does not reach 2R");
        seg_top[seg] = t;
    }
    for (long a = 0; a < nseg; a++)
        for (long b = a; b < nseg; b++)
            for (long i1 = 0; i1 < n_pd; i1++)
                for (long i2 = 0; i2 < n_pd; i2++) {
                    std::map<long, Cell> cells;
                    for (const auto& [k, v] : seen)
                        if (k[0] == 'P' && k[1] == a && k[2] == b && k[3] == i1 && k[4] == i2) cells[k[5]] = Cell{v.first[4], v.first[5]};
                    Q t = check_grid(cells, Q(-1L), n_pu, "P rectangle (" + std::to_string(a) + ", " + std::to_string(b) + ", " + std::to_string(i1) + ", " + std::to_string(i2) + ")");
                    if (t < amax(seg_top[a], seg_top[b])) fail("P rectangle (" + std::to_string(a) + ", " + std::to_string(b) + ") misses legal inner products");
                }
    return (long)seen.size();
}

// Python numbers for the component-count formula: int (exact) or float, with CPython's mixed arithmetic.
struct Num {
    bool fl = false;
    Q q;
    double d = 0;
};
static Num num_of(const js::Value& v) {
    Num n;
    if (v.is_bool()) n.q = Q(v.b ? 1L : 0L);
    else if (v.is_int()) n.q = Q::from_integer_string(v.num);
    else if (v.is_float()) { n.fl = true; n.d = v.f; }
    else throw py::TypeError("unsupported operand type(s) for ** or *");
    return n;
}
static double as_f(const Num& n) { return n.fl ? n.d : n.q.to_double(); }
static Num mul(const Num& a, const Num& b) {
    Num r;
    if (!a.fl && !b.fl) { r.q = a.q * b.q; return r; }
    r.fl = true;
    r.d = as_f(a) * as_f(b);
    return r;
}
static Num add(const Num& a, const Num& b) {
    Num r;
    if (!a.fl && !b.fl) { r.q = a.q + b.q; return r; }
    r.fl = true;
    r.d = as_f(a) + as_f(b);
    return r;
}
static Num pow_int(const Num& a, long e) {
    Num r;
    if (!a.fl) { r.q = a.q.pow(e); return r; }
    r.fl = true;
    r.d = py::pow(a.d, (double)e);
    return r;
}
static Num from_long(long n) { Num r; r.q = Q(n); return r; }
static bool num_eq(const js::Value& intval, const Num& n) {  // int == number
    Q i = Q::from_integer_string(intval.num);
    return n.fl ? py::eq(i, n.d) : i == n.q;
}
static bool num_le0(const Num& n) { return n.fl ? n.d <= 0 : n.q <= Q(0L); }

static int run(int argc, char** argv) {
    if (cli::optimized_build()) fail("run without -O (this binary was built with NDEBUG)");
    bool receipt_earlier = false, seeded_earlier = false;
    std::vector<std::string> pos;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--receipt-from-earlier-verifier") receipt_earlier = true;
        else if (a == "--seeded-from-earlier-verifier") seeded_earlier = true;
        else pos.push_back(a);
    }
    if (pos.size() < 3 || pos.size() > 5)
        fail("usage: endpoint_d7 [--receipt-from-earlier-verifier] [--seeded-from-earlier-verifier] CERT RECEIPT OUT_JSON [COMPONENT_DIR [SEEDED_DIR]]");
    std::string cert_path = path_str(pos[0]), receipt_path = path_str(pos[1]), out_path = path_str(pos[2]);
    bool have_comp = pos.size() >= 4;
    if (have_comp && receipt_earlier) fail("historical receipt is receipt-only");
    if (seeded_earlier && pos.size() != 5) fail("seeded flag needs the six shipped records");
    std::string comp_dir = have_comp ? path_str(pos[3]) : "";
    std::vector<std::string> seeded;  // sorted stems
    if (pos.size() == 5) {
        // Fast tier: exactly the named records were reused, and the reused files are the shipped bytes.
        std::string seeded_dir = path_str(pos[4]);
        for (const auto& name : util::list_dir(seeded_dir))
            if (name.size() >= 5 && name.compare(name.size() - 5, 5, ".json") == 0) seeded.push_back(name.substr(0, name.size() - 5));
        std::vector<std::string> want;
        for (const auto& record : d7::shipped_components) want.push_back(record.first.substr(0, record.first.size() - 5));
        if (seeded != want) fail("seeded records differ from the fast-tier list");
        if (!seeded_earlier) fail("the fast tier needs --seeded-from-earlier-verifier (the shipped records come from the earlier verifier)");
        for (const auto& stem : seeded)
            if (util::sha256_file(util::join(seeded_dir, stem + ".json")) != d7::shipped_components.at(stem + ".json"))
                fail("reused record " + stem + ".json differs from the shipped record");
    }
    std::string cert_bytes = util::read_file(cert_path);
    js::Value cert = js::parse_bytes(cert_bytes);  // json.loads(cert_bytes): the bytes form
    const std::string receipt_bytes = util::read_file(receipt_path);
    js::Value rec = js::parse(receipt_bytes);
    if (!js::equal(get_or_null(rec, "status"), js::Value::str("VERIFIED")) || !js::equal(get_or_null(rec, "dimension"), js::Value::integer(7)))
        fail("receipt status/dimension");
    if (!js::equal(get_or_null(rec, "certificate_sha256"), js::Value::str(util::sha256_hex(cert_bytes)))) fail("certificate digest");
    const std::string main_hash = receipt_earlier ? std::string(d7::EARLIER_VERIFIER_SHA256) : d7::verifier_identity();
    if (!js::equal(get_or_null(rec, "verifier_sha256"), js::Value::str(main_hash))) fail("verifier digest");
    for (const char* key : {"R_sq", "shells", "d_end_basis", "degs", "D", "rs"})
        if (!js::equal(get_or_null(rec, key), get_or_null(cert, key))) fail(std::string("receipt field ") + key);
    if (!js::equal(get_or_null(rec, "exact_U7_bound"), cert.at("claimed_U7_bound")) ||
        !js::equal(get_or_null(rec, "claimed_density_bound"), cert.at("claimed_density_bound")))
        fail("bound fields");
    static const js::Value empty_obj = js::Value::object();
    const js::Value* part_p = rec.get("partition");
    const js::Value& part = part_p ? *part_p : empty_obj;
    long nshell = (long)cert.at("shells").size();
    long nseg = nshell + 1;
    {
        auto part_get = [&](const char* k) -> Num {
            const js::Value& v = get_or_null(part, k);
            return v.is_null() && !part.get(k) ? from_long(0) : num_of(v);
        };
        Num expected = add(mul(mul(from_long(nseg * (nseg + 1) / 2), pow_int(part_get("n_pd"), 2)), part_get("n_pu")),
                           mul(from_long(nshell), pow_int(part_get("n_t"), 3)));
        const js::Value& comps = get_or_null(rec, "components");
        if (!comps.is_int() || !num_eq(comps, expected) || num_le0(expected)) fail("component count");
    }
    const auto& reused_count = get_or_null(rec, "components_reused_from_checkpoint");
    if (!reused_count.is_int() || reused_count.as_i64() != (long long)seeded.size())
        fail(seeded.empty() ? "final receipt must come from a fresh run (no reused components)" : "fast-tier receipt must reuse exactly the shipped records");
    for (const char* key : {"condition_P", "condition_T"}) {
        const js::Value& chk = rec.at("checks").at(key);
        const js::Value& boxes = chk.at("total_boxes");
        const js::Value* passed = chk.get("passed");
        if (!boxes.is_int() || num_le0(num_of(boxes)) || !(passed && passed->is_bool() && passed->b)) fail(std::string(key) + " record");
    }
    js::Value expected_partition = js::Value::object();
    expected_partition.set("n_pd", js::Value::integer(1));
    expected_partition.set("n_pu", js::Value::integer(8));
    expected_partition.set("n_t", js::Value::integer(12));
    if (!js::equal(part, expected_partition)) fail("partition differs from the published run");
    const js::Value& checks = rec.at("checks");
    {
        const js::Value* dpass = checks.at("condition_D").get("passed");
        js::Value by_shell = js::Value::array();
        by_shell.push(js::Value::integer(5843296));
        by_shell.push(js::Value::integer(129350));
        const js::Value* dboxes = checks.at("condition_D").get("boxes");
        if (!(dpass && dpass->is_bool() && dpass->b) || !js::equal(dboxes ? *dboxes : js::Value(), js::Value::integer(13)) ||
            !js::equal(checks.at("condition_P").at("total_boxes"), js::Value::integer(393294)) ||
            !js::equal(checks.at("condition_T").at("total_boxes"), js::Value::integer(5972646)) ||
            !js::equal(get_or_null(checks.at("condition_T"), "boxes_by_shell"), by_shell) || 5843296 + 129350 != 5972646)
            fail("box counts differ from the published run");
    }
    VerifierHashes vh;
    vh.main_hash = main_hash;
    if (seeded_earlier) vh.seeded_hash = d7::EARLIER_VERIFIER_SHA256;
    long components_reread = -1;
    if (have_comp) components_reread = check_components(cert, rec, comp_dir, std::set<std::string>(seeded.begin(), seeded.end()), vh);
    if (have_comp && components_reread != 3504) fail("published component count");
    // exact data
    long r_tot = 0;
    for (const auto& r : cert.at("rs").arr) r_tot += to_index(r);
    std::vector<std::vector<Q>> M0;
    for (const auto& row : cert.at("M0").arr) {
        std::vector<Q> rr;
        for (const auto& x : row.arr) rr.push_back(rat(x));
        M0.push_back(rr);
    }
    std::vector<std::vector<std::vector<Q>>> As;
    for (const auto& A : cert.at("As").arr) {
        std::vector<std::vector<Q>> m;
        for (const auto& row : A.arr) {
            std::vector<Q> rr;
            for (const auto& x : row.arr) rr.push_back(rat(x));
            m.push_back(rr);
        }
        As.push_back(m);
    }
    bool m0_ok = (long)M0.size() == r_tot + 1;
    for (const auto& row : M0) m0_ok = m0_ok && (long)row.size() == r_tot + 1;
    if (!m0_ok) fail("M0 shape");
    for (long i = 0; i < r_tot; i++)
        for (long j = 0; j < r_tot; j++)
            if (As.at(0).at(i).at(j) != M0[i][j]) fail("As[0] != M0 block");
    Q t = M0[r_tot][r_tot];
    if (t / Q(2L) != rat(cert.at("claimed_U7_bound"))) fail("t/2");
    std::vector<std::pair<std::string, std::vector<std::vector<Q>>>> blocks;
    blocks.push_back({"M0", M0});
    for (size_t k = 1; k < As.size(); k++) blocks.push_back({"A" + std::to_string(k), As[k]});
    for (size_t j = 0; j < cert.at("Bs").arr.size(); j++) {
        const js::Value& blk = cert.at("Bs").arr[j];
        for (size_t k = 0; k < blk.arr.size(); k++) {
            std::vector<std::vector<Q>> m;
            for (const auto& row : blk.arr[k].arr) {
                std::vector<Q> rr;
                for (const auto& x : row.arr) rr.push_back(rat(x));
                m.push_back(rr);
            }
            blocks.push_back({"B" + std::to_string(j) + "," + std::to_string(k), m});
        }
    }
    for (const auto& [name, M] : blocks) {
        size_t n = M.size();
        bool sq = true;
        for (const auto& row : M) sq = sq && row.size() == n;
        for (size_t i = 0; sq && i < n; i++)
            for (size_t j = 0; j < n; j++) sq = sq && M[i][j] == M[j][i];
        if (!sq) fail(name + " not square symmetric");
        if (!charpoly_nonneg(M)) fail(name + " not PSD (characteristic polynomial test)");
    }
    py::ctx.prec = 400;
    Q R_sq_q = rat(cert.at("R_sq"));
    Arb R = (Arb::from_fmpz(fmpq_numref(R_sq_q.v)) / Arb::from_fmpz(fmpq_denref(R_sq_q.v))).sqrt();
    auto vol = [](const Arb& r) { return Arb(16L) * py::pow(Arb::pi(), 3L) / Arb(105L) * py::pow(r, 7L); };
    // arb(t.numerator) / (2 * t.denominator): the divisor is one exact integer
    Arb cell;
    {
        fmpz_t twod;
        fmpz_init(twod);
        fmpz_mul_ui(twod, fmpq_denref(t.v), 2);
        cell = vol(R) - Arb::from_fmpz(fmpq_numref(t.v)) / Arb::from_fmpz(twod);
        fmpz_clear(twod);
    }
    if (!(cell > Arb(0L))) fail("cell volume");
    Arb dens = vol(Arb(1L)) / cell;
    Q claim = rat(cert.at("claimed_density_bound"));
    if (claim != Q::parse("7968534799/25000000000")) fail("claim differs from publication ceiling");
    if (receipt_earlier && util::sha256_hex(receipt_bytes) != "06695e6817481e87fcd77991354d1b379453795e285e3b8f826dde8411e41426") fail("historical receipt bytes");
    if (!(dens < Arb::from_fmpz(fmpq_numref(claim.v)) / Arb::from_fmpz(fmpq_denref(claim.v)))) fail("density not below claim");
    std::string gp_out;
    {
        const js::Value& rsq = cert.at("R_sq");
        if (!rsq.is_str()) throw py::TypeError("expected str, bytes or os.PathLike object, not " + std::string(rsq.is_int() ? "int" : "object"));
        int rc = util::run_capture({util::join(cli::bin_dir(), "check_d7_global_passage"), rsq.s}, gp_out);
        if (rc != 0) fail("global passage");
    }
    while (!gp_out.empty() && (gp_out.back() == '\n' || gp_out.back() == ' ' || gp_out.back() == '\t' || gp_out.back() == '\r')) gp_out.pop_back();
    size_t lead = 0;
    while (lead < gp_out.size() && (gp_out[lead] == '\n' || gp_out[lead] == ' ' || gp_out[lead] == '\t' || gp_out[lead] == '\r')) lead++;
    gp_out = gp_out.substr(lead);
    js::Value out = js::Value::object();
    out.set("status", js::Value::str(!have_comp ? "ENDPOINT_RECEIPT_ONLY_PASS" : seeded.empty() ? "ENDPOINT_PASS" : "ENDPOINT_FAST_TIER_PASS"));
    js::Value reused = js::Value::array();
    for (const auto& s : seeded) reused.push(js::Value::str(s));
    out.set("components_reused_from_shipped_records", reused);
    out.set("dimension", js::Value::integer(7));
    out.set("covered_family", js::Value::str("all packings of congruent balls in R^7"));
    out.set("certificate", js::Value::str(cert_path));
    out.set("certificate_sha256", rec.at("certificate_sha256"));
    out.set("verifier_sha256", rec.at("verifier_sha256"));
    out.set("receipt", js::Value::str(receipt_path));
    out.set("R_sq", cert.at("R_sq"));
    out.set("shells", cert.at("shells"));
    out.set("d_end_basis", cert.at("d_end_basis"));
    out.set("degs", cert.at("degs"));
    out.set("D", cert.at("D"));
    out.set("rs", cert.at("rs"));
    out.set("U7_bound", cert.at("claimed_U7_bound"));
    out.set("density_enclosure_400bit", js::Value::str(dens.str()));
    out.set("claimed_density_bound", cert.at("claimed_density_bound"));
    out.set("claimed_density_float", js::Value::real(claim.to_double()));
    out.set("psd_blocks_checked_by_charpoly", js::Value::integer((long long)blocks.size()));
    js::Value bx = js::Value::object();
    bx.set("D", checks.at("condition_D").at("boxes"));
    bx.set("P", checks.at("condition_P").at("total_boxes"));
    bx.set("T", checks.at("condition_T").at("total_boxes"));
    out.set("boxes", bx);
    out.set("global_passage", js::Value::str(gp_out));
    out.set("component_records_reread", components_reread < 0 ? js::Value::null() : js::Value::integer(components_reread));
    std::string text = js::dump_indent2(out);
    util::write_file(out_path, text + "\n");
    std::cout << text << std::endl;
    return 0;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() { return run(argc, argv); });
}
