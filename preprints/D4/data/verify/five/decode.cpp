// Regenerate one XCOVER_DUMP from immutable guarded TASKS and RECORDS.
// No driver, decoder or floating point code is linked here.
#include "geometry.hpp"
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <fcntl.h>
#include <string>
#include <string_view>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

namespace {
using namespace exact;
using std::string;
using View = std::string_view;
using std::vector;

[[noreturn]] void reject(const string &why) { throw std::runtime_error(why); }
void require(bool ok, const char *why) { if (!ok) reject(why); }

constexpr unsigned max_tasks = 41959, max_records = 30000000, max_depth = 90;

struct Source {
    View data;
    explicit Source(const char *file) {
        int fd = open(file, O_RDONLY);
        if (fd < 0) reject("cannot open " + string(file));
        struct stat st;
        if (fstat(fd,&st) || !S_ISREG(st.st_mode) || st.st_size <= 0) {
            close(fd);
            reject("expected nonempty regular input " + string(file));
        }
        void *ptr = mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
        close(fd);
        if (ptr == MAP_FAILED) reject("cannot map " + string(file));
        data = {static_cast<const char*>(ptr), size_t(st.st_size)};
    }
    ~Source() { munmap(const_cast<char*>(data.data()),data.size()); }
    Source(const Source&) = delete;
    Source& operator=(const Source&) = delete;

    template<class F> void lines(F f) const {
        View rest = data;
        unsigned line = 0;
        while (!rest.empty()) {
            ++line;
            try {
                size_t n = rest.find('\n');
                require(n != View::npos, "missing final newline");
                // 64 calls of 4 pairs of at most 23 bytes per endpoint.
                require(n && n <= 16384, "bad line size");
                f(rest.substr(0,n));
                rest.remove_prefix(n+1);
            } catch (const std::exception &e) {
                reject("line " + std::to_string(line) + ": " + e.what());
            }
        }
    }
};

struct Output {
    const char *target;
    string temp;
    FILE *out = nullptr;
    explicit Output(const char *path) : target(path), temp(string(path)+".tmp.XXXXXX") {
        struct stat st;
        require(*path && lstat(path,&st) < 0 && errno == ENOENT, "DUMP must be a new file");
        int fd = mkstemp(temp.data());
        if (fd < 0) reject("cannot create temporary dump");
        out = fdopen(fd,"wb");
        if (!out) { close(fd); unlink(temp.c_str()); reject("cannot open dump stream"); }
    }
    void write(const string &s) {
        require(fwrite(s.data(),1,s.size(),out) == s.size(),"dump write failed");
    }
    void finish() {
        bool ok = !ferror(out);
        int closed = fclose(out);
        out = nullptr;
        require(ok && !closed, "dump close failed");
        require(rename(temp.c_str(),target) == 0,"cannot publish dump");
        temp.clear();
    }
    ~Output() {
        if (out) fclose(out);
        if (!temp.empty()) unlink(temp.c_str());
    }
    Output(const Output&) = delete;
    Output& operator=(const Output&) = delete;
};

unsigned decimal(View s, unsigned bound) {
    require(!s.empty() && (s.size() == 1 || s.front() != '0'),"noncanonical integer");
    unsigned v = 0;
    auto r = std::from_chars(s.begin(),s.end(),v);
    require(r.ec == std::errc{} && r.ptr == s.end() && v <= bound,"invalid or out-of-range integer");
    return v;
}

struct Fields {
    View rest;
    explicit Fields(View s) : rest(s) {
        require(!s.empty() && s.back() != ' ', "empty or trailing field");
    }
    View word() {
        size_t n = rest.find(' ');
        View token = rest.substr(0,n);
        require(!token.empty(),"missing field");
        rest.remove_prefix(n == View::npos ? rest.size() : n+1);
        return token;
    }
    unsigned number(unsigned maximum) { return decimal(word(),maximum); }
    View path(unsigned limit) {
        View s = word();
        if (s == "-") return {};
        require(s.size() <= limit && s.find_first_not_of("01") == View::npos,"invalid binary path");
        return s;
    }
    void end() const { require(rest.empty(), "extra field"); }
};

struct Endpoint {
    // Normalized positive dyadic m * 2^(e-52), m in [2^52,2^53).
    // Rank order is exact. Keep its already validated spelling for output.
    std::uint64_t rank;
    View text;

    explicit Endpoint(View token) : text(token) {
        require(token.starts_with("0x1"), "bad slab mantissa");
        token.remove_prefix(3);
        auto p = token.find('p');
        require(p != View::npos, "missing binary exponent");
        View fraction = token.substr(0,p);
        std::uint64_t tail = 0;
        if (!fraction.empty()) {
            require(fraction.front() == '.' && fraction.size() >= 2 &&
                    fraction.size() <= 14 && fraction.back() != '0', "noncanonical slab fraction");
            fraction.remove_prefix(1);
            for (char c : fraction) {
                int digit = c >= '0' && c <= '9' ? c-'0' : c >= 'a' && c <= 'f' ? c-'a'+10 : -1;
                require(digit >= 0,"invalid hex digit");
                tail = (tail << 4) + unsigned(digit);
            }
            tail <<= 4 * (13 - fraction.size());
        }
        token.remove_prefix(p+1);
        require(token.size() >= 2 && (token[0]=='+' || token[0]=='-'), "bad exponent sign");
        int exponent = int(decimal(token.substr(1),100));
        if (token[0] == '-') {
            require(exponent != 0, "negative zero exponent");
            exponent = -exponent;
        }
        require(exponent < 20 || (exponent == 20 && !tail),"slab outside [2^-100,2^20]");
        rank = (std::uint64_t(exponent+101) << 52) | tail;
    }

    // Compare against Q = 2^44 P via exact floor and ceiling. The guard
    // implies -108 <= e-8 <= 12. Use 128 bits even at e=20.
    Wide scaled(bool round_up) const {
        int shift = int(rank >> 52) - 109;
        Wide one = 1;
        Wide m = (one << 52) | (rank & ((one << 52)-1));
        if (shift >= 0) return m << shift;
        unsigned k = unsigned(-shift);
        return (m + (round_up ? (one << k)-1 : 0)) >> k;
    }
};
struct Slab { Endpoint a, b; };
using Union = vector<Slab>;

struct Counts {
    std::array<unsigned long long,128> kind{};
    unsigned long long calls = 0, marked = 0, gaps = 0, implicit = 0;
};

bool add_calls(Fields &f, bool split, Union &paid, Counts &count) {
    unsigned calls = f.number(64);
    require(calls || !split, "S requires calls");
    count.calls += calls;
    for (unsigned call = 0; call < calls; ++call) {
        unsigned n = f.number(4);
        require(n > 0, "empty call");
        unsigned mask = f.number((1u << n)-1);
        require(mask > 0, "empty mask");
        for (unsigned i = 0; i < n; ++i) {
            Endpoint a(f.word()), b(f.word());
            require(a.rank < b.rank, "unordered slab");
            if ((mask >> i) & 1u) {
                paid.push_back({a,b});
                ++count.marked;
            }
        }
    }
    std::sort(paid.begin(),paid.end(),[](const Slab &l, const Slab &r){return l.a.rank < r.a.rank;});
    size_t used = 0;
    for (const Slab &s : paid) {
        if (!used || paid[used-1].b.rank < s.a.rank) paid[used++] = s;
        else if (paid[used-1].b.rank < s.b.rank) paid[used-1].b = s.b;
    }
    paid.erase(paid.begin()+used,paid.end());
    return calls != 0;
}

void verify_slabs(const Box &box, const Union &paid, int j, bool leaf) {
    static const DeterminantRange determinant;
    auto [value,derivative] = determinant(box,j);
    if (j >= 0) require(derivative.lo > 0 || derivative.hi < 0, "unresolved derivative sign");
    if (!leaf) return;
    auto [lo,hi] = value;
    if (hi < 0) return; // Closed intersection with [0,+infinity) is empty.
    if (lo > 0) for (const auto &s : paid)
        if (s.a.scaled(true) <= Wide(lo) && Wide(hi) <= s.b.scaled(false)) return;
    reject("P not covered by proved masks, enclosure times 2^44 = [" +
           std::to_string(lo) + "," + std::to_string(hi) + "]");
}

struct Task {
    unsigned root;
    View prefix;
    Box box;
};
vector<Task> read_tasks(const Source &source) {
    vector<Task> tasks;
    source.lines([&](View line) {
        require(tasks.size() < max_tasks, "too many tasks");
        Fields f(line);
        Task t{};
        for (int i = 0; i < edges; ++i) {
            int x = int(f.number(7));
            require(x >= 4, "root below 4");
            t.root = 4*t.root + x - 4;
            t.box.lo[i] = x * unit;
            t.box.hi[i] = (x+1) * unit;
        }
        t.prefix = f.path(max_depth);
        f.end();
        for (char bit : t.prefix) {
            auto halves = t.box.split(t.box.widest());
            t.box = bit == '0' ? halves.first : halves.second;
        }
        tasks.push_back(t);
    });
    vector<std::pair<unsigned,View>> order;
    for (const Task &t : tasks) order.emplace_back(t.root, t.prefix);
    std::sort(order.begin(),order.end());
    for (size_t i = 1; i < order.size(); ++i)
        require(order[i-1].first != order[i].first || !order[i].second.starts_with(order[i-1].second),
                "duplicate or nested task");
    return tasks;
}

// The input stays mapped. Only 16 bytes per record are needed for sorting.
struct Entry {
    const char *start;
    std::uint16_t task, length;
    std::uint8_t addr_start, addr_length;
    View addr() const { return {start+addr_start,addr_length}; }
    View body() const {
        unsigned n = addr_start + std::max(1,int(addr_length)) + 1;
        return {start+n,length-n};
    }
};
static_assert(sizeof(Entry) == 16);

vector<Entry> index_records(const Source &source, const vector<Task> &tasks) {
    vector<Entry> index;
    size_t n = std::count(source.data.begin(),source.data.end(),'\n');
    require(n && n <= max_records,"record count outside limits");
    index.reserve(n);
    source.lines([&](View line) {
        Fields f(line);
        unsigned task = f.number(unsigned(tasks.size()-1));
        size_t offset = line.size()-f.rest.size();
        View path = f.path(max_depth - tasks[task].prefix.size());
        require(!f.rest.empty(),"record has no body");
        index.push_back({line.data(),std::uint16_t(task),std::uint16_t(line.size()),
                         std::uint8_t(offset),std::uint8_t(path.size())});
    });
    std::sort(index.begin(),index.end(),[](const Entry &a,const Entry &b){
        return a.task == b.task ? a.addr() < b.addr() : a.task < b.task;
    });
    for (size_t i = 1; i < index.size(); ++i)
        require(index[i-1].task != index[i].task || index[i-1].addr() != index[i].addr(),
                "duplicate record");
    return index;
}

void append_number(string &s, std::uint64_t n) {
    char buffer[24];
    auto end = std::to_chars(buffer,buffer+sizeof(buffer),n);
    require(end.ec == std::errc{}, "formatting integer");
    s.append(buffer,end.ptr);
}

struct Walk {
    Output &dump;
    Counts count{};
    string buffer{};
    const Entry *current = nullptr;

    void emit(const Entry &r, char kind, const Box &b, const Union &paid) {
        string &s = buffer;
        s.clear();
        append_number(s,r.task);
        s += ' ';
        s += r.addr_length ? r.addr() : View("-");
        s += ' ';
        s += kind;
        for (int i = 0; i < edges; ++i) {
            s += ' '; append_number(s,unsigned(b.lo[i]) << 11);
            s += ' '; append_number(s,unsigned(b.hi[i]) << 11);
        }
        if (kind == 'P') {
            count.gaps += paid.size()+1;
            s += " rest ";
            append_number(s,paid.size()+1);
            s += " 0 0x0p+0 ";
            for (const auto &slab : paid) {
                s += slab.a.text;
                s += " 1 1 ";
                s += slab.b.text;
                s += ' ';
            }
            s += "inf 0";
        }
        s += '\n';
        dump.write(s);
    }

    // The half-open range is precisely the records below the current prefix,
    // including the prefix itself if present. Split disjoint sorted ranges.
    Wide visit(const Entry *first, const Entry *end, unsigned depth, const Box &box,
               const Union &inherited) {
        current = first != end ? first : nullptr;
        require(current != nullptr, "empty branch");
        int axis = -1;
        const Union *paid = &inherited;
        Union local;
        if (first->addr_length == depth) {
            const Entry &r = *first++;
            Fields f(r.body());
            View tag = f.word();
            require(tag.size() == 1 && View("012456XSP").find(tag[0]) != View::npos, "unknown kind");
            char kind = tag[0];
            ++count.kind[unsigned(kind)];
            if (kind == '0') require(box.misses_representatives(),"unjustified symmetry prune");
            if (kind == '1' || kind == '6') require(box.empty_by_gram(),"legal lower corner at prune");
            if (kind == 'X') axis = int(f.number(9));
            if (kind == 'S' || kind == 'P') {
                int j = int(f.number(9));
                if (kind == 'S') axis = int(f.number(9));
                local = inherited;
                bool calls = add_calls(f,kind=='S',local,count);
                paid = &local;
                verify_slabs(box,*paid,calls ? j : -1,kind == 'P');
            }
            f.end();
            emit(r,kind,box,*paid);
            if (axis < 0) {
                require(first == end, "record below a leaf");
                return box.volume();
            }
        } else {
            axis = box.widest();
            ++count.implicit;
        }
        // A record at this prefix was consumed above. Every remaining address
        // in this range thus has a bit at 'depth'.
        require(first != end && first->addr_length > depth, "split without children");
        auto middle = std::partition_point(first,end,[depth](const Entry &e){
            return e.addr()[depth] == '0';
        });
        require(middle != first && middle != end,"uncovered child");
        auto [left,right] = box.split(axis);
        Wide a = visit(first,middle,depth+1,left,*paid);
        Wide b = visit(middle,end,depth+1,right,*paid);
        require(a+b == box.volume(), "subtree volume mismatch");
        return a+b;
    }

    void run(const vector<Task> &tasks, const vector<Entry> &rows) {
        const Entry *p = rows.data(), *end = p+rows.size();
        for (unsigned i = 0; i < tasks.size(); ++i) {
            const Entry *begin = p;
            while (p != end && p->task == i) ++p;
            try {
                const auto &t = tasks[i];
                Wide v = visit(begin,p,0,t.box,{});
                require(v == (Wide(1) << (max_depth - t.prefix.size())), "task volume mismatch");
            } catch (const std::exception &e) {
                string addr = current ? (current->addr_length ? string(current->addr()) : "-") : "(none)";
                reject("task " + std::to_string(i) + " at " + addr + ": " + e.what());
            }
        }
        require(p == end,"unused records");
        unsigned long long total = 0;
        for (auto n : count.kind) total += n;
        auto splits = count.kind['X'] + count.kind['S'] + count.implicit;
        require(total == rows.size() && total+count.implicit == 2*splits+tasks.size(),"count mismatch");
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 4) {
        std::fprintf(stderr,"usage: decode TASKS RECORDS DUMP\n");
        return 2;
    }
    try {
        Source task_file(argv[1]);
        auto tasks = read_tasks(task_file);
        Source records_file(argv[2]);
        auto rows = index_records(records_file,tasks);
        Output dump(argv[3]);
        Walk walk{dump};
        walk.run(tasks,rows);
        dump.finish();
        const auto &c = walk.count;
        std::printf("DECODE PASSED tasks %zu records %zu",tasks.size(),rows.size());
        for (unsigned char k : View("012456XSP")) std::printf(" %c %llu",k,c.kind[k]);
        std::printf(" implicit %llu calls %llu marked %llu gaps %llu\n",c.implicit,c.calls,c.marked,c.gaps);
        if (std::fflush(stdout) || std::ferror(stdout)) return 1;
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr,"DECODE FAILED: %s\n",e.what());
        return 1;
    }
}
