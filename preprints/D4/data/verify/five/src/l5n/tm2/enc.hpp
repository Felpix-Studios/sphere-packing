// Enclosure result shared by the Level 5 leaf ports (thin, flat, grad). Defined once here (engine agent).
// lo <= value <= hi is claimed only when bad is false and lo, hi are finite; a caller that accepts a leaf must
// check all three (NaN compares false, so write tests as !(e.bad) && std::isfinite(e.lo) && e.hi < 0, etc.).
#pragma once

namespace l5n {

struct Enc {
    double lo, hi;
    bool bad;
};

}  // namespace l5n
