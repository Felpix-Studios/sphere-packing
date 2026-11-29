// The 15 triangle-seed claims that step 21 checks when it gets no argument, in the order of the DEFAULT list of
// check_d4_seeds.py (a Python checker that earlier versions of the package shipped). Each claim is "N,A,Q" with a
// trailing ",sat" for a satisfiable control. The driver includes this header to check that the four processes of step 21
// together cover exactly this list.
#pragma once

namespace d4g {

inline constexpr const char* const DEFAULT_SEED_CLAIMS[15] = {
    "9,2,13",  "9,2,14,sat", "10,3,4", "10,3,5,sat", "11,3,7",  "11,3,8,sat", "12,3,10", "14,4,4",
    "14,4,5,sat", "15,4,7", "16,4,6", "13,3,15", "13,3,16", "16,4,9", "17,4,11"};

}  // namespace d4g
