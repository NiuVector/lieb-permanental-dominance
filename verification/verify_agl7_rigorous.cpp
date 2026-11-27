#include <iostream>
#include <vector>
#include <cmath>
#include <cfenv>
#include <algorithm>
#include <iomanip>
#include <limits>

#pragma STDC FENV_ACCESS ON

using namespace std;

// ==============================================================================
// STRICT IEEE-754 DIRECTED-ROUNDING INTERVAL ARITHMETIC HELPERS
// Every lower bound is computed with FE_DOWNWARD (plus outward nextafter padding
// on transcendental calls sqrt/cbrt/pow to guard against non-exact libm rounding).
// Every upper bound is computed with FE_UPWARD (plus outward nextafter padding).
// ==============================================================================
inline double dn_pad(double x, int ulps = 4) {
    for (int i = 0; i < ulps; ++i) x = nextafter(x, -numeric_limits<double>::infinity());
    return x;
}
inline double up_pad(double x, int ulps = 4) {
    for (int i = 0; i < ulps; ++i) x = nextafter(x, numeric_limits<double>::infinity());
    return x;
}

inline double add_dn(double a, double b) { fesetround(FE_DOWNWARD); volatile double r = a + b; return r; }
inline double add_up(double a, double b) { fesetround(FE_UPWARD);   volatile double r = a + b; return r; }
inline double sub_dn(double a, double b) { fesetround(FE_DOWNWARD); volatile double r = a - b; return r; }
inline double sub_up(double a, double b) { fesetround(FE_UPWARD);   volatile double r = a - b; return r; }
inline double mul_dn(double a, double b) { fesetround(FE_DOWNWARD); volatile double r = a * b; return r; }
inline double mul_up(double a, double b) { fesetround(FE_UPWARD);   volatile double r = a * b; return r; }
inline double div_dn(double a, double b) { fesetround(FE_DOWNWARD); volatile double r = a / b; return r; }
inline double div_up(double a, double b) { fesetround(FE_UPWARD);   volatile double r = a / b; return r; }

inline double sqrt_dn(double x) { if (x <= 0.0) return 0.0; fesetround(FE_DOWNWARD); volatile double r = sqrt(x); return max(0.0, dn_pad(r, 2)); }
inline double sqrt_up(double x) { if (x <= 0.0) return 0.0; fesetround(FE_UPWARD);   volatile double r = sqrt(x); return up_pad(r, 2); }
inline double cbrt_dn(double x) { if (x <= 0.0) return 0.0; fesetround(FE_DOWNWARD); volatile double r = cbrt(x); return max(0.0, dn_pad(r, 8)); }
inline double cbrt_up(double x) { if (x <= 0.0) return 0.0; fesetround(FE_UPWARD);   volatile double r = cbrt(x); return up_pad(r, 8); }
inline double pow_dn(double x, double e) { if (x <= 0.0) return 0.0; fesetround(FE_DOWNWARD); volatile double r = pow(x, e); return max(0.0, dn_pad(r, 16)); }
inline double pow_up(double x, double e) { if (x <= 0.0) return 0.0; fesetround(FE_UPWARD);   volatile double r = pow(x, e); return up_pad(r, 16); }

// Rigorous LOWER bound on L2^+(x) for x >= x_lo >= 0 (L2^+ is non-decreasing on [0, 10])
// L2(x) = (12*x^3 - 55*x^2 + 400*x - 900) / 525
inline double L2_pos_dn(double x) {
    if (x <= 2.65) return 0.0;
    double x2_dn = mul_dn(x, x);
    double x2_up = mul_up(x, x);
    double x3_dn = mul_dn(x2_dn, x);
    double pos_dn = add_dn(mul_dn(12.0, x3_dn), mul_dn(400.0, x));
    double neg_up = add_up(mul_up(55.0, x2_up), 900.0);
    double num_dn = sub_dn(pos_dn, neg_up);
    if (num_dn <= 0.0) return 0.0;
    return div_dn(num_dn, 525.0);
}

// Rigorous UPPER bound on f_3^{-1}(sqrt(P + 1)) for P <= P_hi
inline double inv_f3_sq_up(double P_hi) {
    double S_up = sqrt_up(add_up(P_hi, 1.0));
    if (S_up <= 2.0) return div_up(S_up, 4.0);
    if (S_up >= 6.0) return 1.0;
    double disc_up = sub_up(mul_up(2.0, S_up), 3.0);
    return min(1.0, div_up(add_up(1.0, sqrt_up(disc_up)), 4.0));
}

// Rigorous LOWER bound on b322(M2, R) for M2 in [M2_lo, M2_hi], R >= R_val
double b322_lb_rig(double M2_lo, double M2_hi, double R_val) {
    if (R_val <= M2_hi) return mul_dn(7.0, M2_lo);
    double s_lo = max(0.0, div_dn(sub_dn(R_val, M2_hi), 3.0));
    double m0 = max(1e-7, M2_lo);
    // Partition [m0, 1.0] into 16 subintervals covering [M2_lo, 1.0] exactly
    double best = 1e18;
    double w_lo = m0;
    double step_mul = pow(1.0 / m0, 1.0 / 16.0);
    for (int k = 0; k < 16; ++k) {
        double w_hi = (k == 15) ? 1.0 : min(1.0, w_lo * step_mul);
        if (w_hi < w_lo) w_hi = w_lo;
        double q_lo = sqrt_dn(div_dn(M2_lo, w_hi));
        double one_q = add_dn(1.0, q_lo);
        double sq_dn = mul_dn(one_q, one_q);
        double ws_dn = add_dn(w_lo, s_lo);
        double t1 = add_dn(1.0, div_dn(mul_dn(2.0, ws_dn), 3.0));
        double t2 = mul_dn(2.0, ws_dn);
        double v = sub_dn(mul_dn(max(t1, t2), sq_dn), 1.0);
        if (v < best) best = v;
        w_lo = w_hi;
    }
    return best;
}

// Rigorous LOWER bound on b52_M0(T, M2, R) for T >= T_lo, M2 in [M2_lo, M2_hi], R >= R_val
inline double b52_M0_lb_rig(double T_lo, double M2_lo, double M2_hi, double R_val) {
    double rem_dn = max(0.0, sub_dn(R_val, M2_hi));
    double T5_lo = min(10.0, div_dn(add_dn(add_dn(T_lo, mul_dn(3.0, cbrt_dn(M2_lo))), rem_dn), 3.0));
    double D5_lo = max({M2_lo, sub_dn(mul_dn(1.5, T5_lo), 6.0), sub_dn(mul_dn(3.0, T5_lo), 15.0)});
    double inner = add_dn(add_dn(1.0, D5_lo), L2_pos_dn(T5_lo));
    return sub_dn(mul_dn(add_dn(1.0, M2_lo), inner), 1.0);
}

// Rigorous UPPER bound on max(x0+x1+x2+x3) via Weak LP Duality with FE_UPWARD / FE_DOWNWARD!
// Note: Any lambda >= 0 gives a 100% SOUND upper bound:
//   sum_j lambda_j * b_j_up + sum_i max(0, 1 - sum_j lambda_j * A_{ji}_dn) * ub_i_up!
double dual_lp_ub_rig(const double ub[4], double c7d_dn, double r2d_dn, double s3d_dn, double s6d_dn,
                      double r2t_dn, double s3t_dn, double s6t_dn,
                      double D7_hi, double Rem_hi, double T_hi) {
    // 1. Trivial box sum (FE_UPWARD)
    double best = add_up(add_up(ub[0], ub[1]), add_up(ub[2], ub[3]));

    // Sound Weak LP Duality evaluator for ANY nonnegative multipliers (l0, l1, l2, l3, l4):
    auto eval_dual = [&](double l0, double l1, double l2, double l3, double l4) {
        if (l0 < 0) l0 = 0; if (l1 < 0) l1 = 0; if (l2 < 0) l2 = 0; if (l3 < 0) l3 = 0; if (l4 < 0) l4 = 0;
        // Lower-bound column inner products (FE_DOWNWARD)
        double c0_dn = add_dn(add_dn(mul_dn(mul_dn(3.0, c7d_dn), l0), mul_dn(mul_dn(1.8, c7d_dn), l2)), div_dn(l3, 7.0));
        double c1_dn = add_dn(add_dn(add_dn(mul_dn(mul_dn(3.0, r2d_dn), l0), mul_dn(mul_dn(1.8, r2d_dn), l2)), div_dn(l3, 7.0)), mul_dn(mul_dn(3.0, r2t_dn), l4));
        double c2_dn = add_dn(add_dn(mul_dn(mul_dn(4.5, s3d_dn), l1), mul_dn(mul_dn(1.8, s3d_dn), l2)), mul_dn(mul_dn(3.0, s3t_dn), l4));
        double c3_dn = add_dn(add_dn(add_dn(mul_dn(mul_dn(3.0, s6d_dn), l0), mul_dn(mul_dn(1.8, s6d_dn), l2)), div_dn(l3, 7.0)), mul_dn(mul_dn(3.0, s6t_dn), l4));
        // Upper-bound dual objective (FE_UPWARD)
        double v = add_up(add_up(mul_up(add_up(add_up(l0, l1), l2), D7_hi), mul_up(l3, Rem_hi)), mul_up(l4, mul_up(5.0, T_hi)));
        if (c0_dn < 1.0) v = add_up(v, mul_up(sub_up(1.0, c0_dn), ub[0]));
        if (c1_dn < 1.0) v = add_up(v, mul_up(sub_up(1.0, c1_dn), ub[1]));
        if (c2_dn < 1.0) v = add_up(v, mul_up(sub_up(1.0, c2_dn), ub[2]));
        if (c3_dn < 1.0) v = add_up(v, mul_up(sub_up(1.0, c3_dn), ub[3]));
        return v;
    };

    // Single-row duals matching each variable (equivalent to fractional knapsack!)
    best = min(best, eval_dual(1.0/(3.0*c7d_dn), 1.0/(4.5*s3d_dn), 0, 0, 0));
    best = min(best, eval_dual(1.0/(3.0*r2d_dn), 1.0/(4.5*s3d_dn), 0, 0, 0));
    best = min(best, eval_dual(1.0/(3.0*s6d_dn), 1.0/(4.5*s3d_dn), 0, 0, 0));
    best = min(best, eval_dual(1.0/(3.0*c7d_dn), 0, 0, 0, 0));
    best = min(best, eval_dual(1.0/(3.0*r2d_dn), 0, 0, 0, 0));
    best = min(best, eval_dual(1.0/(3.0*s6d_dn), 0, 0, 0, 0));
    best = min(best, eval_dual(0, 1.0/(4.5*s3d_dn), 0, 7.0, 0));
    best = min(best, eval_dual(0, 0, 0, 7.0, 0));
    best = min(best, eval_dual(0, 0, 1.0/(1.8*c7d_dn), 0, 0));
    best = min(best, eval_dual(0, 0, 1.0/(1.8*r2d_dn), 0, 0));
    best = min(best, eval_dual(0, 0, 1.0/(1.8*s3d_dn), 0, 0));
    best = min(best, eval_dual(0, 0, 1.0/(1.8*s6d_dn), 0, 0));
    best = min(best, eval_dual(0, 0, 0, 0, 1.0/(3.0*r2t_dn)));
    best = min(best, eval_dual(0, 0, 0, 0, 1.0/(3.0*s3t_dn)));
    best = min(best, eval_dual(0, 0, 0, 0, 1.0/(3.0*s6t_dn)));

    // Two-row dual blends
    {
        double l2 = 1.0 / (1.8 * s3d_dn);
        best = min(best, eval_dual(max(0.0, (1.0 - 1.8*c7d_dn*l2)/(3.0*c7d_dn)), 0, l2, 0, 0));
        best = min(best, eval_dual(max(0.0, (1.0 - 1.8*s6d_dn*l2)/(3.0*s6d_dn)), 0, l2, 0, 0));
        best = min(best, eval_dual(max(0.0, (1.0 - 1.8*r2d_dn*l2)/(3.0*r2d_dn)), 0, l2, 0, 0));
        best = min(best, eval_dual(0, 0, l2, max(0.0, 7.0*(1.0 - 1.8*s6d_dn*l2)), 0));
        best = min(best, eval_dual(0, 0, l2, max(0.0, 7.0*(1.0 - 1.8*r2d_dn*l2)), 0));
        best = min(best, eval_dual(0, 0, l2, max(0.0, 7.0*(1.0 - 1.8*c7d_dn*l2)), 0));
    }
    {
        double l4 = 1.0 / (3.0 * s3t_dn);
        best = min(best, eval_dual(max(0.0, (1.0 - 3.0*s6t_dn*l4)/(3.0*s6d_dn)), 0, 0, 0, l4));
        best = min(best, eval_dual(0, 0, 0, max(0.0, 7.0*(1.0 - 3.0*s6t_dn*l4)), l4));
        best = min(best, eval_dual(max(0.0, (1.0 - 3.0*r2t_dn*l4)/(3.0*r2d_dn)), 0, 0, 0, l4));
    }
    for (double w2 : {0.25, 0.5, 0.75}) {
        double l2 = w2 / (1.8 * s3d_dn);
        best = min(best, eval_dual(max(0.0, (1.0 - 1.8*s6d_dn*l2)/(3.0*s6d_dn)), 0, l2, 0, 0));
        best = min(best, eval_dual(0, 0, l2, max(0.0, 7.0*(1.0 - 1.8*s6d_dn*l2)), 0));
    }
    return best;
}

struct Box {
    double T_lo, T_hi, D7_lo, D7_hi, P_lo, P_hi, M2_lo, M2_hi;
};

int main() {
    // Rigorous lower bounds on kappa(6) and kappa(7) (strictly below true 23.6107 and 30.3633)
    const double k6_dn = 23.60;
    const double k7_dn = 30.35;

    vector<Box> stack;
    stack.push_back({0.0001, 4.0, 0.0, 6.0, 0.00001, 41.0, 0.0, 1.0});
    stack.push_back({4.0, 21.0, 0.0, 105.0, 1.0, 41.0, 0.0, 1.0});

    long long checked = 0, certified = 0, unresolved = 0;
    double max_cert = 0.0;

    while (!stack.empty()) {
        Box b = stack.back();
        stack.pop_back();
        checked++;

        // 1. Rigorous D7 tightening
        double D7_T_lo = max({0.0,
            sub_dn(div_dn(mul_dn(11.0, mul_dn(b.T_lo, b.T_lo)), 21.0), mul_up(6.0, b.T_hi)),
            sub_dn(mul_dn(10.0, b.T_lo), 105.0)});
        double D7_T_hi = add_up(div_up(mul_up(3.0, mul_up(b.T_hi, b.T_hi)), 14.0), mul_up(0.5, b.T_hi));
        b.D7_lo = max(b.D7_lo, D7_T_lo);
        b.D7_hi = min(b.D7_hi, D7_T_hi);
        if (b.D7_lo > b.D7_hi) { certified++; continue; }

        // 2. Rigorous P_lo tightening
        double x_avg_lo = min(10.0, div_dn(mul_dn(2.0, b.D7_lo), b.T_hi));
        // Note: T * L2^+(2*D7/T) is decreasing in T and increasing in D7, so T_hi and D7_lo give a sound LOWER bound!
        // Wait: T_hi / 21 * L2^+(2*D7_lo / T_hi): to be 100% safe against T_hi rounding up, note
        //   (T / 21) * L2^+(2*D7/T) = (2*D7/21) * (L2^+(x)/x) where x = 2*D7/T >= x_avg_lo!
        //   Let's use (T_hi/21)_dn * L2_pos_dn(x_avg_lo) — since x_avg_lo = (2*D7_lo/T_hi)_dn <= 2*D7/T_hi,
        //   (T_hi/21)_dn * L2_pos_dn(x_avg_lo) <= (T_hi/21) * L2^+(2*D7_lo/T_hi) <= (T/21) * L2^+(2*D7/T)!
        double Base_lo = add_dn(add_dn(div_dn(b.T_lo, 21.0), div_dn(b.D7_lo, 7.0)),
                                add_dn(L2_pos_dn(div_dn(mul_dn(10.0, b.T_lo), 21.0)),
                                       mul_dn(div_dn(b.T_hi, 21.0), L2_pos_dn(x_avg_lo))));
        double M3_lin_lo = max({0.0,
            div_dn(sub_dn(mul_dn(15.0, b.T_lo), 210.0), 7.0),
            sub_dn(div_dn(b.D7_lo, 7.0), div_up(mul_up(2.0, b.T_hi), 7.0)),
            sub_dn(div_dn(mul_dn(2.0, b.D7_lo), 7.0), div_up(mul_up(5.0, b.T_hi), 7.0))});
        double P_min_lo = max({div_dn(mul_dn(2.0, b.T_lo), 7.0),
                               add_dn(Base_lo, M3_lin_lo),
                               mul_dn(7.0, b.M2_lo),
                               b52_M0_lb_rig(b.T_lo, b.M2_lo, b.M2_hi, b.M2_lo)});
        b.P_lo = max(b.P_lo, P_min_lo);
        if (b.P_lo > b.P_hi) { certified++; continue; }

        // 3. Rigorous M2_hi tightening
        b.M2_hi = min({b.M2_hi, 1.0, div_up(b.P_hi, 7.0)});
        if (b.M2_lo > b.M2_hi) { certified++; continue; }
        if (b.P_lo >= 41.0) { certified++; continue; }

        // 4. Rigorous UPPER bounds on M7, M3, M6
        double x_inv_up = inv_f3_sq_up(b.P_hi);
        double M7_hi = min({1.0, div_up(b.P_hi, k7_dn), pow_up(x_inv_up, 3.5)});
        double M3_hi = min({1.0, div_up(b.P_hi, 24.0), pow_up(div_up(add_up(b.P_hi, 1.0), 36.0), 1.5)});
        double M6_hi = min({1.0, div_up(b.P_hi, k6_dn), pow_up(x_inv_up, 3.0)});

        // 5. Rigorous UPPER bound on R (binary search keeps b_r strictly above all feasible R!)
        double hi_R = min(mul_up(7.0, b.M2_hi), mul_up(div_up(b.T_hi, 3.0), pow_up(b.M2_hi, div_up(2.0, 3.0))));
        double lo_R = b.M2_lo;
        double R_ub = hi_R;
        if (hi_R > lo_R && max(b322_lb_rig(b.M2_lo, b.M2_hi, hi_R), b52_M0_lb_rig(b.T_lo, b.M2_lo, b.M2_hi, hi_R)) > b.P_hi) {
            double a_r = lo_R, b_r = hi_R;
            for (int it = 0; it < 16; ++it) {
                fesetround(FE_TONEAREST);
                double mid = 0.5*(a_r + b_r);
                if (max(b322_lb_rig(b.M2_lo, b.M2_hi, mid), b52_M0_lb_rig(b.T_lo, b.M2_lo, b.M2_hi, mid)) <= b.P_hi) a_r = mid;
                else b_r = mid;
            }
            R_ub = b_r; // strictly infeasible => rigorous upper bound!
        }

        double ub[4] = {
            min(mul_up(6.0, M7_hi),  mul_up(div_up(mul_up(2.0, b.T_hi), 7.0), pow_up(M7_hi, div_up(5.0, 7.0)))),
            R_ub,
            min(mul_up(14.0, M3_hi), mul_up(div_up(mul_up(2.0, b.T_hi), 3.0), pow_up(M3_hi, div_up(2.0, 3.0)))),
            min(mul_up(14.0, M6_hi), mul_up(div_up(mul_up(2.0, b.T_hi), 3.0), pow_up(M6_hi, div_up(2.0, 3.0))))
        };

        double Rem_hi = max(0.0, sub_up(b.P_hi, Base_lo));
        // Lower-bound A coefficients using M_hi_up (FE_DOWNWARD)
        double c7d_dn = div_dn(1.0, cbrt_up(M7_hi));
        double r2d_dn = div_dn(1.0, cbrt_up(b.M2_hi));
        double s3d_dn = div_dn(1.0, cbrt_up(M3_hi));
        double s6d_dn = div_dn(1.0, cbrt_up(M6_hi));
        double r2t_dn = div_dn(1.0, pow_up(b.M2_hi, div_up(2.0, 3.0)));
        double s3t_dn = div_dn(1.0, pow_up(M3_hi, div_up(2.0, 3.0)));
        double s6t_dn = div_dn(1.0, pow_up(M6_hi, div_up(2.0, 3.0)));

        double rhs_ub = dual_lp_ub_rig(ub, c7d_dn, r2d_dn, s3d_dn, s6d_dn, r2t_dn, s3t_dn, s6t_dn,
                                       b.D7_hi, Rem_hi, b.T_hi);
        double ratio_ub = div_up(rhs_ub, b.P_lo);
        if (ratio_ub < 0.9999) {
            certified++;
            if (ratio_ub > max_cert) max_cert = ratio_ub;
            continue;
        }

        fesetround(FE_TONEAREST);
        double w[4] = {
            (b.T_hi - b.T_lo) / max(0.5, b.T_lo),
            (b.D7_hi - b.D7_lo) / max(1.0, b.D7_lo),
            2.0 * (b.P_hi - b.P_lo) / max(0.5, b.P_lo),
            (b.M2_hi - b.M2_lo) / max(0.05, b.M2_lo)
        };
        int dim = 0;
        for (int i = 1; i < 4; ++i) if (w[i] > w[dim]) dim = i;

        if (w[dim] < 1e-5 || checked > 5000000) {
            unresolved++;
            continue;
        }

        Box b1 = b, b2 = b;
        if (dim == 0) { double m = 0.5*(b.T_lo+b.T_hi); b1.T_hi = m; b2.T_lo = m; }
        else if (dim == 1) { double m = 0.5*(b.D7_lo+b.D7_hi); b1.D7_hi = m; b2.D7_lo = m; }
        else if (dim == 2) { double m = 0.5*(b.P_lo+b.P_hi); b1.P_hi = m; b2.P_lo = m; }
        else { double m = 0.5*(b.M2_lo+b.M2_hi); b1.M2_hi = m; b2.M2_lo = m; }
        stack.push_back(b1);
        stack.push_back(b2);
    }

    fesetround(FE_TONEAREST);
    cout << "\n=== STRICT IEEE-754 DIRECTED-ROUNDING CERTIFICATE FOR AGL(1, 7) ===\n";
    cout << "  Total boxes evaluated : " << checked << "\n";
    cout << "  Certified (< 0.9999)  : " << certified << "\n";
    cout << "  Unresolved            : " << unresolved << "\n";
    cout << fixed << setprecision(6) << "  Max certified UB      : " << max_cert << "\n";
    if (unresolved == 0) {
        cout << "  >>> ZERO UNRESOLVED BOXES!! 100% IEEE-754 DIRECTED-ROUNDING PROOF COMPLETE!! <<<\n";
    }
    return 0;
}
