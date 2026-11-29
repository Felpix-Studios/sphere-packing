// Entry points of the graph steps. Each prints what the Python script prints and returns its exit code.
#pragma once
#include <string>
#include <vector>

#include "frontier_api.hpp"
#include "json.hpp"

namespace d4g {

// frontier.py: the audit result (also used by reconstruct.py), declared in frontier_api.hpp

int step06(const std::vector<std::string>& args);
int step07(const std::vector<std::string>& args);
int step08(const std::vector<std::string>& args);
int step09(const std::vector<std::string>& args);
int step10(const std::vector<std::string>& args);
int step11(const std::vector<std::string>& args);
int step12(const std::vector<std::string>& args);
int step13(const std::vector<std::string>& args);
int step14(const std::vector<std::string>& args);
int step15(const std::vector<std::string>& args);
int step16(const std::vector<std::string>& args);
int step17(const std::vector<std::string>& args);
int step18(const std::vector<std::string>& args);
int step19(const std::vector<std::string>& args);
int step20(const std::vector<std::string>& args);
int step21(const std::vector<std::string>& args);
int step22(const std::vector<std::string>& args);
int w287_cnf(const std::vector<std::string>& args);
int streamed_check(const std::vector<std::string>& args);   // differential test of the streamed JSON reader of step 22
int step23(const std::vector<std::string>& args);
int step24(const std::vector<std::string>& args);
int step25(const std::vector<std::string>& args);
int s25_dump(const std::vector<std::string>& args);   // differential test entries of step 25
int rules_check(const std::vector<std::string>& args);   // differential tests
int census_kinds(const std::vector<std::string>& args);
int census_single(const std::vector<std::string>& args);
int seed_cnf(const std::vector<std::string>& args);
int seqcounter_check(const std::vector<std::string>& args);
int bank_validate(const std::vector<std::string>& args);
int census_dump(const std::vector<std::string>& args);
int set_order(const std::vector<std::string>& args);

size_t count_substr(const std::string& text, const std::string& needle);   // str.count (non-overlapping)
std::string replace_all(std::string text, const std::string& from, const std::string& to);

}  // namespace d4g
