// test_d6_global_passage: the __main__ of verify/D6/test_global_passage.py.
//   test_d6_global_passage --receipt RECEIPT [--d-boxes N] [--only external|tampered|structure]
// RECEIPT stands for ARCHIVAL_RECEIPT (certs/D6_BONF_R8_5_2BLK.repaired.verified.json in the
// Python source, a file the package does not ship). --d-boxes is the D box count of the synthetic
// positive receipt in test_stage_structure (the Python literal 3; a three-shell receipt needs 4).
#include <iostream>

#include "../common/cli.hpp"
#include "global_tests.hpp"

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("run without -O: the tests use assertions (C++: built with NDEBUG)");
        std::string receipt, only;
        long boxes = 3;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--receipt" && i + 1 < argc) receipt = argv[++i];
            else if (a == "--d-boxes" && i + 1 < argc) boxes = std::atol(argv[++i]);
            else if (a == "--only" && i + 1 < argc) only = argv[++i];
            else throw cli::SystemExit("usage: test_d6_global_passage --receipt RECEIPT [--d-boxes N] [--only external|tampered|structure]", 2);
        }
        if (receipt.empty()) throw cli::SystemExit("usage: test_d6_global_passage --receipt RECEIPT [--d-boxes N] [--only external|tampered|structure]", 2);
        receipt = util::resolve(receipt);
        if (only.empty() || only == "external") d6tests::test_external_receipt_directory(receipt);
        if (only.empty() || only == "tampered") d6tests::test_tampered_receipt_numeric_fields_are_rejected(receipt);
        if (only.empty() || only == "structure") d6tests::test_stage_structure(receipt, boxes);
        std::cout << "GLOBAL_PASSAGE_REGRESSIONS_PASS" << std::endl;
        return 0;
    });
}
