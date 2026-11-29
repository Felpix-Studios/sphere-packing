// Process wrapper for the checker executables: Python's SystemExit and uncaught-exception
// behaviour (exit status 1 and a message on stderr) and the shared startup guards.
#pragma once
#include <functional>

namespace d4 {

// Runs body; SystemExit{code} returns code, an uncaught exception prints
// "Traceback (most recent call last):\n<Type>: message" to stderr and returns 1.
int guarded_main(const std::function<int()>& body);

// ctx.prec = 200 (every Python module of steps 1 to 3 sets it on import; steps 4 and 5 keep the
// python-flint default of 53 bits until they set their own) and the IEEE checks.
void init_environment(bool set_prec_200 = true);

}  // namespace d4
