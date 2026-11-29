// C++ port of the test functions of verify/D6/test_global_passage.py and of the version-correct
// controls of verify/replay/check_d6_fresh_global_controls.py. Each test runs the checker program
// check_d6_global_passage on forged receipts, as the Python tests run check_d6_global_passage.py.
#pragma once
#include <string>

namespace d6tests {

// test_external_receipt_directory, test_tampered_receipt_numeric_fields_are_rejected and
// test_stage_structure of test_global_passage.py. archival_receipt stands for ARCHIVAL_RECEIPT;
// positive_d_boxes is the D box count of the synthetic positive receipt (the Python literal 3).
// Each throws py::AssertionError on failure.
void test_external_receipt_directory(const std::string& archival_receipt);
void test_tampered_receipt_numeric_fields_are_rejected(const std::string& archival_receipt);
void test_stage_structure(const std::string& archival_receipt, long positive_d_boxes);

// The body of check_d6_fresh_global_controls.main for the package and the fresh receipt; returns
// the record it writes to OUT.
struct Fresh;
std::string fresh_global_controls(const std::string& package, const std::string& receipt, const std::string& out);

}  // namespace d6tests
