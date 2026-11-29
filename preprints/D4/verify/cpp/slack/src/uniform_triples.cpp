#include "stage_model.hpp"

#include <algorithm>
#include <cstdint>

namespace d4s {
namespace {

using Fixed = __int128_t;
using Box = std::array<std::array<Q, 2>, 3>;

Fixed upper_fixed(const Q& value) {
    Q scaled;
    fmpq_mul_2exp(scaled.v, value.v, 96);
    Q integer;
    auto numerator = fmpq_numref(integer.v);
    fmpz_cdiv_q(numerator, fmpq_numref(scaled.v), fmpq_denref(scaled.v));
    require_v(fmpz_bits(numerator) <= 125, "uniform triple coefficient outside fixed-point range");
    bool negative = fmpz_sgn(numerator) < 0;
    fmpz_abs(numerator, numerator);
    ulong high, low;
    fmpz_get_uiui(&high, &low, numerator);
    static_assert(FLINT_BITS == 64, "uniform triple fixed-point conversion requires 64-bit limbs");
    Fixed magnitude = (Fixed(high) << 64) + low;
    return negative ? -magnitude : magnitude;
}

Fixed upper_half(Fixed first, Fixed second) {
    Fixed sum = first + second;
    return (sum + (sum > 0)) / 2;
}

struct Coefficient { Fixed residual, gram; };
using Net = std::vector<Coefficient>;

struct Ratio { Fixed num, den; };

bool less_ratio(Ratio first, Ratio second) {
    bool reversed = false;
    for (;;) {
        Fixed left = first.num / first.den, right = second.num / second.den;
        if (left != right) return reversed ? left > right : left < right;
        Fixed rem_left = first.num % first.den, rem_right = second.num % second.den;
        if (!rem_left || !rem_right) return reversed ? rem_left > rem_right : rem_left < rem_right;
        first = {first.den, rem_left};
        second = {second.den, rem_right};
        reversed = !reversed;
    }
}

bool closed(const Net& net) {
    if (std::all_of(net.begin(), net.end(), [](const auto& value) { return value.residual <= 0; })) return true;
    if (std::all_of(net.begin(), net.end(), [](const auto& value) { return value.gram < 0; })) return true;
    Ratio lower{0, 1}, upper{0, 1};
    bool bounded = false;
    for (const auto& value : net) {
        if (value.residual > 0) {
            if (value.gram >= 0) return false;
            Ratio needed{value.residual, -value.gram};
            if (less_ratio(lower, needed)) lower = needed;
        } else if (value.gram > 0) {
            Ratio allowed{-value.residual, value.gram};
            if (!bounded || less_ratio(allowed, upper)) upper = allowed;
            bounded = true;
        }
        if (bounded && less_ratio(upper, lower)) return false;
    }
    return true;
}

void cover(const Net& net, int side, const Pt3& widths, int depth, long& visited) {
    require_v(++visited <= 750000, "uniform triple Bernstein box budget exhausted");
    if (closed(net)) return;
    require_v(depth < 180, "unresolved uniform triple Bernstein cell");
    size_t axis = std::max_element(widths.begin(), widths.end()) - widths.begin();
    size_t stride = axis == 0 ? size_t(side) * side : axis == 1 ? size_t(side) : 1;
    Net left(net.size()), right(net.size()), line(side);
    for (size_t block = 0; block < net.size(); block += stride * side) {
        for (size_t offset = 0; offset < stride; ++offset) {
            size_t base = block + offset;
            for (int pos = 0; pos < side; ++pos) line[pos] = net[base + stride * pos];
            for (int level = 0; level < side; ++level) {
                int last = side - level - 1;
                left[base + stride * level] = line.front();
                right[base + stride * last] = line[last];
                for (int pos = 0; pos < last; ++pos) {
                    line[pos] = {upper_half(line[pos].residual, line[pos + 1].residual),
                                 upper_half(line[pos].gram, line[pos + 1].gram)};
                }
            }
        }
    }
    Pt3 halves = widths;
    halves[axis] *= Q(1, 2);
    cover(left, side, halves, depth + 1, visited);
    cover(right, side, halves, depth + 1, visited);
}

}  // namespace

void verify_uniform_triple(Model& model, const Key3& key, const Pt3& point, const Q& floor) {
    require_v(std::find(KEYS.begin(), KEYS.end(), key) != KEYS.end(), "invalid uniform triple key");
    const Q target = model.triple_old(key) - floor;
    auto residual = model.ec().R_tensor(key);
    Box box;
    Pt3 widths;
    const auto domain = triple_domain(model, key);
    for (size_t axis = 0; axis < 3; ++axis) {
        const auto& edge = EDGES[axis];
        const Q top = model.ec().amax(key[edge[0]], key[edge[1]]);
        box[axis] = {domain.at(axis).first, domain.at(axis).second};
        require_v(box[axis][0] == Q(-1) && top <= box[axis][1] &&
                  Q(-1) <= point[axis] && point[axis] <= top, "invalid uniform triple domain or witness");
        widths[axis] = box[axis][1] - box[axis][0];
    }
    require_v(determinant(point) >= Q(0) && evaluate3(residual, point) <= target, "uniform triple witness contradicts floor");
    require_v(residual.n >= 3, "uniform triple degree cannot represent Gram determinant");
    residual.at(0, 0, 0) -= target;
    exact::Tensor3 gram(residual.n);
    gram.at(0, 0, 0) = Q(1);
    gram.at(1, 1, 1) = Q(2);
    gram.at(2, 0, 0) = gram.at(0, 2, 0) = gram.at(0, 0, 2) = Q(-1);
    auto objective = d4::typed::triple_bernstein_root(residual, box);
    auto determinant_net = d4::typed::triple_bernstein_root(gram, box);
    Net root(objective.a.size());
    for (size_t index = 0; index < root.size(); ++index)
        root[index] = {upper_fixed(objective.a[index]), upper_fixed(determinant_net.a.at(index))};
    long visited = 0;
    cover(root, residual.n, widths, 0, visited);
}

}  // namespace d4s
