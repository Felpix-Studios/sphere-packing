// Float estimate of g = gamma_4/2 at a point (bb4_cover.float_g). NOT rigorous and never used as evidence:
// bb4_cover only uses it to skip an Arb call that would fail (the box is then split instead). Same formula as
// c4_cell.point, in doubles, with cells.phi4 (graded Gauss-Legendre, 45 panels x 10 nodes) for omega.
#include "engine.hpp"
#include <cmath>
#include <vector>

namespace l4 {

namespace {
// Gauss-Legendre with NG nodes on the graded panels [1 - 2^-k, 1 - 2^-(k+1)], k < NP - 1, and [1 - 2^-(NP-1), 1].
// The fine rule (NP = 45, NG = 10) is the one of cells.phi4; the coarse rule (NP = 16, NG = 6) is a cheap first
// estimate (see float_g_decide).
struct GL {
    std::vector<double> S, W;
    GL(int NP, int n) {
        std::vector<double> x(n), w(n);
        for (int i = 0; i < n; ++i) {     // Newton on the Legendre polynomial P_n
            double z = std::cos(M_PI * (i + 0.75) / (n + 0.5)), pp = 0;
            for (int it = 0; it < 100; ++it) {
                double p1 = 1, p2 = 0;
                for (int j = 0; j < n; ++j) { double p3 = p2; p2 = p1; p1 = ((2 * j + 1) * z * p2 - j * p3) / (j + 1); }
                pp = n * (z * p1 - p2) / (z * z - 1);
                double z1 = z;
                z = z1 - p1 / pp;
                if (std::fabs(z - z1) < 1e-16) break;
            }
            x[i] = -z;
            w[i] = 2 / ((1 - z * z) * pp * pp);
        }
        std::vector<double> edges(NP + 1);
        for (int k = 0; k < NP; ++k) edges[k] = 1.0 - std::ldexp(1.0, -k);
        edges[NP] = 1.0;
        for (int k = 0; k < NP; ++k) {
            double a = edges[k], b = edges[k + 1];
            for (int i = 0; i < n; ++i) { S.push_back(0.5 * (a + b) + 0.5 * (b - a) * x[i]); W.push_back(0.5 * (b - a) * w[i]); }
        }
    }
};
const GL& gl(bool coarse) {
    static const GL fine(45, 10), crude(16, 6);
    return coarse ? crude : fine;
}

double phi4f(const double R[4][4], bool coarse) {
    static const int PR[6][4] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2}, {1, 2, 0, 3}, {1, 3, 0, 2}, {2, 3, 0, 1}};
    const GL& g = gl(coarse);
    const int NN = (int)g.S.size();
    double tot = 0;
    for (auto& q : PR) {
        int i = q[0], j = q[1], k = q[2], l = q[3];
        double rij = std::fmin(std::fmax(R[i][j], -1.0), 1.0);
        if (rij == 0.0) continue;
        double U = std::asin(rij), sum = 0;
        for (int n = 0; n < NN; ++n) {
            double a = std::sin(U * g.S[n]), t = a / rij, c = std::cos(U * g.S[n]), om = c * c;
            double ik = t * R[i][k], il = t * R[i][l], jk = t * R[j][k], jl = t * R[j][l], kl = t * R[k][l];
            double cov = kl * om - (ik * il + jk * jl - a * (ik * jl + jk * il));
            double vk = om - (ik * ik + jk * jk - 2 * a * ik * jk);
            double vl = om - (il * il + jl * jl - 2 * a * il * jl);
            double den = std::sqrt(std::fmax(vk * vl, 1e-300));
            double rho = std::fmin(std::fmax(cov / den, -1.0), 1.0);
            sum += g.W[n] * (0.25 + std::asin(rho) / (2 * M_PI));
        }
        tot += U * sum;
    }
    return 1.0 / 16.0 + tot / (2 * M_PI);
}

double det3(const double A[3][3]) {
    return A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
         + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]);
}
}  // namespace

bool float_g(const double* Dt, int p, double& gout, bool coarse) {
    static const int TE[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    double d[5][5] = {};
    for (int k = 0; k < 6; ++k) d[TE[k][0]][TE[k][1]] = d[TE[k][1]][TE[k][0]] = Dt[k];
    for (int a = 0; a < 4; ++a) d[a][4] = d[4][a] = 2.0;
    // T must be a real tetrahedron (Python: Cholesky of its Gram matrix) with r^2 < 2 (P > 0)
    double GT[3][3];
    for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) GT[a][b] = 0.5 * (d[0][a + 1] + d[0][b + 1] - d[a + 1][b + 1]);
    if (!(GT[0][0] > 0) || !(GT[0][0] * GT[1][1] - GT[0][1] * GT[1][0] > 0) || !(det3(GT) > 0)) return false;
    double G[4][4];
    for (int a = 0; a < 4; ++a) for (int b = 0; b < 4; ++b) G[a][b] = 0.5 * (d[0][a + 1] + d[0][b + 1] - d[a + 1][b + 1]);
    double Q[4][4];                                  // adjugate
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            double M[3][3];
            int r = 0;
            for (int a = 0; a < 4; ++a) {
                if (a == j) continue;
                int c = 0;
                for (int b = 0; b < 4; ++b) { if (b == i) continue; M[r][c++] = G[a][b]; }
                ++r;
            }
            Q[i][j] = (((i + j) & 1) ? -1.0 : 1.0) * det3(M);
        }
    double P = 0;
    for (int j = 0; j < 4; ++j) P += G[0][j] * Q[j][0];
    if (!(P > 0) || !std::isfinite(P)) return false;
    double Qt[5][5], tot = 0;
    for (int a = 0; a < 4; ++a) {
        double row = 0;
        for (int b = 0; b < 4; ++b) row += Q[a][b];
        Qt[0][a + 1] = Qt[a + 1][0] = -row;
        tot += row;
        for (int b = 0; b < 4; ++b) Qt[a + 1][b + 1] = Q[a][b];
    }
    Qt[0][0] = tot;
    double th[5][5] = {}, Theta = 0;
    for (int pp = 0; pp < 5; ++pp)
        for (int qq = pp + 1; qq < 5; ++qq) {
            int o[3], n = 0;
            for (int x = 0; x < 5; ++x) if (x != pp && x != qq) o[n++] = x;
            double g = 0.5 * (d[o[0]][o[1]] + d[o[0]][o[2]] - d[o[1]][o[2]]);
            double m = d[o[0]][o[1]] * d[o[0]][o[2]] - g * g;
            double t = std::atan2(std::sqrt(std::fmax(P * m, 0.0)), -Qt[pp][qq]);
            th[pp][qq] = t;
            Theta += t;
        }
    const double sq2 = std::sqrt(2.0);
    double C = 0;
    for (int k = 0; k < 6; ++k) {
        int i = TE[k][0], j = TE[k][1];
        double S = 0;
        for (int pp = 0; pp < 5; ++pp)
            for (int qq = pp + 1; qq < 5; ++qq)
                if (pp != i && pp != j && qq != i && qq != j) S += th[pp][qq];
        double h = (2 + sq2) - std::sqrt(Dt[k]) * (sq2 + 1) / 2;
        C += std::pow(h, p) * (S - M_PI);
    }
    // omega: correlation matrix of inv(Cm), Cm[a][b] = 1 - d(a,b)/4
    double A[4][8];
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 8; ++b) A[a][b] = b < 4 ? (a == b ? 1.0 : 1.0 - d[a][b] / 4) : (b - 4 == a ? 1.0 : 0.0);
    for (int c = 0; c < 4; ++c) {                     // Gauss-Jordan with partial pivoting
        int piv = c;
        for (int r = c + 1; r < 4; ++r) if (std::fabs(A[r][c]) > std::fabs(A[piv][c])) piv = r;
        if (A[piv][c] == 0) return false;
        for (int b = 0; b < 8; ++b) std::swap(A[c][b], A[piv][b]);
        double iv = 1.0 / A[c][c];
        for (int b = 0; b < 8; ++b) A[c][b] *= iv;
        for (int r = 0; r < 4; ++r)
            if (r != c) { double f = A[r][c]; for (int b = 0; b < 8; ++b) A[r][b] -= f * A[c][b]; }
    }
    double R[4][4];
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b) R[a][b] = A[a][b + 4] / std::sqrt(A[a][a + 4] * A[b][b + 4]);
    double om = phi4f(R, coarse);
    gout = std::sqrt(P) / 24 + 12 - 3 * Theta / M_PI + 12 * om + C / (12 * M_PI);
    return std::isfinite(gout);
}

bool float_g_skip(const double* c, int p, double slack) {
    double g;
    if (!float_g(c, p, g, true)) return false;      // Python: float_g None -> the Arb call is made
    if (g - slack > FLOATG_COARSE_TOL) return false;
    if (g - slack < -FLOATG_COARSE_TOL) return true;
    return float_g(c, p, g, false) && g - slack <= 0;
}

}  // namespace l4
