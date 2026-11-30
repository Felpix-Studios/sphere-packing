#include <array>
#include <iostream>
#include "arbx.hpp"

int main() {
    using py::Arb;
    using py::Q;
    py::ctx.prec = 256;
    const Q height(8, 5), gap = height - Q(3, 2);
    Q product(1);
    std::array<Arb, 4> nodes, moments;
    for (int index = 0; index < 4; ++index) {
        Q deficit = height - Q(2 * index, index + 1);
        product *= deficit;
        nodes[index] = Arb::from_fmpq(gap / deficit);
        moments[index] = Arb(1);
    }
    Arb coefficient(1), partial(1);
    for (long power = 1; power <= 65536; ++power) {
        for (int index = 2; index >= 0; --index) {
            int shape = 3 - index;
            moments[index] = (Arb(2 * power) * nodes[index] * moments[index] + moments[index + 1] * shape) / Arb(2 * power + shape);
        }
        coefficient = coefficient * Arb(2 * power + 2) * Arb(2 * power + 3) / (Arb(4 * power) * Arb(power + 4));
        partial = partial + coefficient * moments[0];
    }
    const Q floor = Q::parse("0.0003335361349548564"), crop = Q::parse("0.628071145232134"), ceiling = Q::parse("0.627861660809877");
    if (!(Arb::from_fmpq((gap / Q(2)).pow(4) / product) * partial > Arb::from_fmpq(floor)) || !(crop * (Q(1) - floor) < ceiling)) {
        std::cerr << "Exterior fraction or composed ceiling failed\n";
        return 1;
    }
    std::cout << "{\"status\":\"D4_FLAG_EXTERIOR_PASS\",\"degree\":65536,\"radius_squared\":\"3/2\",\"crop_ceiling\":\""
              << crop.str() << "\",\"exterior_fraction_lower\":\"" << floor.str() << "\",\"strict_ceiling\":\"" << ceiling.str() << "\"}\n";
}
