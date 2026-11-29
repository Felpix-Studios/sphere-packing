// Small helpers: SHA-256 (FIPS 180-4), files, paths, time, subprocesses.
#pragma once
#include <cstdint>
#include <string>
#include <vector>

namespace util {

std::string sha256_hex(const std::string& bytes);
std::string sha256_file(const std::string& path);

std::string read_file(const std::string& path);            // Path.read_bytes / read_text
void write_file(const std::string& path, const std::string& data);
void write_atomic(const std::string& path, const std::string& data);  // path.tmp then rename
bool exists(const std::string& path);
bool is_file(const std::string& path);
bool is_dir(const std::string& path);
void mkdirs(const std::string& path);                       // parents=True, exist_ok=True
void mkdir_new(const std::string& path);                    // parents=True, exist_ok=False
std::string resolve(const std::string& path);              // Path.resolve() (non-strict)
std::string parent(const std::string& path);
std::string join(const std::string& a, const std::string& b);
std::string basename(const std::string& path);
std::vector<std::string> list_dir(const std::string& path); // sorted names
void remove_file(const std::string& path, bool missing_ok = true);
bool create_exclusive(const std::string& path);             // os.open(O_CREAT|O_EXCL); false if it exists

double now();                                                // time.time()

// Run argv with stdout and stderr appended to log_path (or inherited when empty). Returns the
// exit code; a signal death returns 128 + signal.
int run(const std::vector<std::string>& argv, const std::string& log_path, bool append = false);
// Start without waiting; returns the pid.
int spawn(const std::vector<std::string>& argv, const std::string& log_path, bool append = false);
// Poll a pid: returns -1 while running, else the exit code as in run().
int poll(int pid);
int wait(int pid);
void terminate(int pid);
// Run and capture stdout and stderr together.
int run_capture(const std::vector<std::string>& argv, std::string& output);
// Run and capture stdout and stderr separately (subprocess.run(capture_output=True)).
int run_capture_split(const std::vector<std::string>& argv, std::string& out, std::string& err);
// tempfile.gettempdir(): $TMPDIR, else /tmp.
std::string temp_dir();
// A new directory STEM + six random characters inside temp_dir(), mode 0700. Throws if it cannot be made.
std::string make_temp_dir(const std::string& stem);

std::string self_exe_path();                                // the running binary, symlinks resolved
std::string self_exe_dir();                                 // directory of the running binary

}  // namespace util
