// Differential-test entry points (not part of the package check): read queries on stdin, print the
// values of the producer functions in the format of tests/golden/rules_ref.txt.
#include <iostream>
#include <map>
#include <memory>
#include <sstream>

#include "census.hpp"
#include "rules.hpp"
#include "bank.hpp"
#include "sat.hpp"
#include "steps.hpp"
#include "util.hpp"

namespace d4g {

int rules_check(const std::vector<std::string>&) {
    Census c;
    c.load(false);
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        i64 e, t, d;
        in >> e >> t;
        Degrees seq;
        while (in >> d) seq.push_back(d);
        try {
            int a = anchor_clique_contradiction(e, seq, c.floors) ? 1 : 0;
            i64 induced = induced_triangle_bound(c.table9, e, seq, c.floors);
            i64 cls = triangle_bound(e, seq, c.floors.at(20), c.floors.at(19));
            i64 amp = deletion_amplified_bound(c.table9, e, seq, c.floors);
            std::string bits = predicate_bits(c, e, seq, t);
            std::cout << a << " " << induced << " " << cls << " " << amp << " " << bits << "\n";
        } catch (const std::exception&) {
            std::cout << "EXC\n";
        }
    }
    return 0;
}

// census_kinds: queries `e t d1..d22` on stdin; prints the rule that fires first with all 49 rules on and
// with the 20 audited rules on (check_d4_census_rules.py), or EXC.
int census_kinds(const std::vector<std::string>&) {
    Census c;
    c.load(false);
    std::set<std::string> keep = keep20();
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        i64 e, t, d;
        in >> e >> t;
        Degrees seq;
        while (in >> d) seq.push_back(d);
        try {
            std::string a = classify_one(c, e, seq, t, nullptr);
            std::string b = classify_one(c, e, seq, t, &keep);
            std::cout << a << " " << b << "\n";
        } catch (const std::exception&) {
            std::cout << "EXC\n";
        }
    }
    return 0;
}

// census_single: queries as above; prints 49 bits, bit k = 1 when the chain with only rule k switched on returns
// the label of rule k.
int census_single(const std::vector<std::string>&) {
    Census c;
    c.load(false);
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        i64 e, t, d;
        in >> e >> t;
        Degrees seq;
        while (in >> d) seq.push_back(d);
        try {
            std::string bits;
            for (int k = 0; k < 49; ++k) {
                std::set<std::string> only = {KINDS[k]};
                bits += classify_one(c, e, seq, t, &only) == KINDS[k] ? '1' : '0';
            }
            std::cout << bits << "\n";
        } catch (const std::exception&) {
            std::cout << "EXC\n";
        }
    }
    return 0;
}

// census_dump DIR: writes rows.txt (rebuilt), kinds-49.txt and kinds-20.txt (every case of the transcript with
// the rule that fires and its price) into DIR.
int census_dump(const std::vector<std::string>& args) {
    py::require(args.size() == 1, "usage: census_dump DIR");
    Census c;
    c.load(true);
    std::map<std::pair<i64, i64>, std::pair<i64, i64>> contexts;
    i64 ew = 0;
    util::write_file(util::join(args[0], "rows.txt"), build_rows(c, contexts, ew));
    std::set<std::string> keep = keep20();
    for (int pass = 0; pass < 2; ++pass) {
        Classification r = classify_transcript(c, pass ? &keep : nullptr);
        std::string text;
        for (const ClassifiedCase& k : r.cases) {
            text += std::to_string(k.e) + " " + std::to_string(k.w) + " " + std::to_string(k.t);
            for (i64 d : k.seq) text += " " + std::to_string(d);
            text += " " + k.kind + " " + k.price.str() + "\n";
        }
        util::write_file(util::join(args[0], pass ? "kinds-20.txt" : "kinds-49.txt"), text);
    }
    return 0;
}

// seed_cnf N A Q: the CNF of check_d4_seeds.write_cnf on stdout.
int seed_cnf(const std::vector<std::string>& args) {
    py::require(args.size() == 3, "usage: seed_cnf N A Q");
    std::cout << seed_cnf_text(std::stoi(args[0]), std::stoi(args[1]), std::stoi(args[2])) << std::flush;
    return 0;
}

// seqcounter: lines `bound top lit1 lit2 ...` on stdin; prints `nv` and the clauses of CardEnc.atmost(..., seqcounter).
int seqcounter_check(const std::vector<std::string>&) {
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        int bound, top, lit;
        in >> bound >> top;
        std::vector<int> lits;
        while (in >> lit) lits.push_back(lit);
        std::vector<Clause> clauses;
        int nv = seqcounter_atmost(lits, bound, top, clauses);
        std::cout << nv << " " << clauses.size() << "\n";
        for (const Clause& c : clauses) {
            for (int l : c) std::cout << l << " ";
            std::cout << "0\n";
        }
    }
    return 0;
}

// bank_validate: JSON lines {"anchors": a, "index": i, "match": bool, "prior": bool, "record": {...}} on stdin; prints
// ACCEPT or "REJECT <exception type>" for w286_batch.validate on that record.
int bank_validate(const std::vector<std::string>&) {
    std::map<int, std::unique_ptr<Prepared>> prepared;
    std::string line;
    while (std::getline(std::cin, line)) {
        try {
            js::Value in = js::parse(line);
            int anchors = (int)in.at("anchors").as_i64();
            if (!prepared.count(anchors)) prepared[anchors] = std::make_unique<Prepared>(prepare(anchors));
            Prepared& P = *prepared[anchors];
            i64 index = in.at("index").as_i64();
            const js::Value* prior = nullptr;
            if (in.at("prior").b) {
                auto it = P.old.find(index);
                if (it != P.old.end()) prior = &it->second;
            }
            validate(index, P.cases.at(index), P, prior, in.at("record"), in.at("match").b);
            std::cout << "ACCEPT\n";
        } catch (const py::Exception& e) {
            std::cout << "REJECT " << e.type_name() << "\n";
        } catch (const std::exception&) {
            std::cout << "REJECT std::exception\n";
        }
    }
    return 0;
}

int set_order(const std::vector<std::string>&) {   // list(set(values)) of CPython, one list per line
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        std::vector<i64> v;
        i64 x;
        while (in >> x) v.push_back(x);
        std::vector<i64> out = pyset_order(v);
        for (size_t i = 0; i < out.size(); ++i) std::cout << (i ? " " : "") << out[i];
        std::cout << "\n";
    }
    return 0;
}

}  // namespace d4g
