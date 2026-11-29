// sign-5746/shared00.py (replay mode) and the setup of portable_shared00.py.
#pragma once
#include <string>

namespace d4s {
// shared00.run(output, True): writes output/result.json; returns the summary line the Python prints
std::string shared00_run(const std::string& output);
}  // namespace d4s
