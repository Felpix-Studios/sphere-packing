// Checks the own canonical form of core_orbits.cpp against the pynauty dump in tests/golden/core_orbits.txt:
//   core_orbits_test DUMP.txt
// For every (size, degree) the C++ classes must be in bijection with the pynauty classes (same count, and the pynauty
// representatives map onto the C++ keys). For the tagged graphs the map pynauty key -> C++ key must be a bijection.
// Also: the key is invariant under 200 pseudo-random relabelings of every tagged graph.
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>

#include "core_orbits.hpp"
#include "pyerr.hpp"

using namespace d4s::price;

namespace {
Rows parse_rows(const std::string& text) {
    std::istringstream in(text);
    Rows rows;
    unsigned long x;
    while (in >> x) rows.push_back(x);
    return rows;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: core_orbits_test DUMP.txt\n";
        return 2;
    }
    std::ifstream file(argv[1]);
    std::string line;
    long blocks = 0, graphs = 0, failures = 0;
    while (std::getline(file, line)) {
        std::istringstream head(line);
        std::string word;
        head >> word;
        if (word == "CORES") {
            long size, degree, count;
            head >> size >> degree >> count;
            std::set<Rows> theirs;
            for (long i = 0; i < count; i++) {
                std::getline(file, line);
                Rows rows = parse_rows(line);
                if ((long)rows.size() != size) rows.resize((size_t)size);   // size 0: an empty line
                theirs.insert(graph_key(rows));
            }
            const std::vector<Rows>& mine = core_graphs(size, degree);
            std::set<Rows> mine_set(mine.begin(), mine.end());
            const bool ok = (long)mine.size() == count && mine_set.size() == mine.size() && theirs == mine_set;
            std::cout << "CORES size " << size << " degree " << degree << ": pynauty " << count << " classes, own " << mine.size() << (ok ? " EQUAL" : " DIFFERENT") << "\n";
            if (!ok) failures++;
            blocks++;
        } else if (word == "TAGGED") {
            long count;
            head >> count;
            std::map<Rows, Rows> forward, backward;
            unsigned long seed = 12345;
            for (long i = 0; i < count; i++) {
                std::getline(file, line);
                const size_t bar = line.find('|');
                Rows rows = parse_rows(line.substr(0, bar)), theirs = parse_rows(line.substr(bar + 1));
                Rows mine = graph_key(rows);
                auto f = forward.emplace(theirs, mine);
                auto b = backward.emplace(mine, theirs);
                if (!f.second && f.first->second != mine) failures++;
                if (!b.second && b.first->second != theirs) failures++;
                for (int trial = 0; trial < 200; trial++) {
                    std::vector<int> order(rows.size());
                    for (size_t k = 0; k < order.size(); k++) order[k] = (int)k;
                    for (size_t k = order.size(); k > 1; k--) {
                        seed = seed * 6364136223846793005UL + 1442695040888963407UL;
                        std::swap(order[k - 1], order[(seed >> 33) % k]);
                    }
                    if (graph_key(relabel(rows, order)) != mine) failures++;
                }
                graphs++;
            }
            std::cout << "TAGGED " << count << " graphs: " << forward.size() << " pynauty classes, " << backward.size() << " own classes, relabel trials 200 each\n";
            if (forward.size() != backward.size()) failures++;
        }
    }
    std::cout << blocks << " core tables, " << graphs << " tagged graphs, " << failures << " failures\n";
    return failures == 0 ? 0 : 1;
}
