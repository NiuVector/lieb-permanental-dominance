#include <iostream>
#include <vector>
#include <cmath>
#include <cfenv>
#include <algorithm>
#include <iomanip>
#include <limits>

#pragma STDC FENV_ACCESS ON

using namespace std;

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
inline double pow_up(double x, double e) { if (x <= 0.0) return 0.0; fesetround(FE_UPWARD); volatile double r = pow(x, e); return up_pad(r, 16); }

inline double L2_pos_dn(double x) {
    if (x <= 2.65) return 0.0;
    double x2_dn = mul_dn(x, x), x2_up = mul_up(x, x), x3_dn = mul_dn(x2_dn, x);
    double num_dn = sub_dn(add_dn(mul_dn(12.0, x3_dn), mul_dn(400.0, x)), add_up(mul_up(55.0, x2_up), 900.0));
    return num_dn > 0.0 ? div_dn(num_dn, 525.0) : 0.0;
}

inline double inv_f3_sq_up(double P_hi) {
    double S_up = sqrt_up(add_up(P_hi, 1.0));
    if (S_up <= 2.0) return div_up(S_up, 4.0);
    if (S_up >= 6.0) return 1.0;
    return min(1.0, div_up(add_up(1.0, sqrt_up(sub_up(mul_up(2.0, S_up), 3.0))), 4.0));
}

// Rigorous UPPER bound on t in [0, 1] such that 2*t^(1/8)*f_3(t^(1/4))^2 - 1 <= P_hi
inline double inv_f8_up(double P_hi) {
    if (P_hi >= 71.0) return 1.0;
    double lo = 0.0, hi = 1.0;
    for (int it = 0; it < 28; ++it) {
        fesetround(FE_TONEAREST);
        double mid = 0.5 * (lo + hi);
        // Compute LOWER bound on 2*mid^(1/8)*f_3(mid^(1/4))^2 - 1
        double q4_dn = sqrt_dn(sqrt_dn(mid));
        double q8_dn = sqrt_dn(q4_dn);
        double ch_dn = max(0.0, sub_dn(mul_dn(2.0, q4_dn), 1.0));
        double f3_dn = add_dn(mul_dn(4.0, q4_dn), mul_dn(2.0, mul_dn(ch_dn, ch_dn)));
        double val_dn = sub_dn(mul_dn(mul_dn(2.0, q8_dn), mul_dn(f3_dn, f3_dn)), 1.0);
        if (val_dn <= P_hi) lo = mid;
        else hi = mid;
    }
    return hi;
}

struct Box3 { double T_lo, T_hi, D_lo, D_hi, P_lo, P_hi; };

void verify_agl8() {
    vector<Box3> st;
    st.push_back({1e-4, 28.0, 0.0, 210.0, 1e-5, 55.0});
    long long checked = 0, cert = 0, unres = 0;
    double max_ub = 0.0;
    while (!st.empty()) {
        Box3 b = st.back(); st.pop_back(); checked++;
        double D_lo_T = max({0.0,
            sub_dn(div_dn(mul_dn(29.0, mul_dn(b.T_lo, b.T_lo)), 56.0), mul_up(7.0, b.T_hi)),
            sub_dn(mul_dn(15.0, b.T_lo), 210.0)});
        double D_hi_T = add_up(div_up(mul_up(b.T_hi, b.T_hi), 4.0), mul_up(0.5, b.T_hi));
        b.D_lo = max(b.D_lo, D_lo_T); b.D_hi = min(b.D_hi, D_hi_T);
        if (b.D_lo > b.D_hi) { cert++; continue; }

        double x_avg_lo = min(10.0, div_dn(mul_dn(4.0, b.D_lo), mul_up(3.0, b.T_hi)));
        double m3_dn = mul_dn(div_dn(b.T_hi, 14.0), max({0.0, sub_dn(mul_dn(1.5, x_avg_lo), 6.0), sub_dn(mul_dn(3.0, x_avg_lo), 15.0)}));
        double b53_dn = add_dn(add_dn(add_dn(div_dn(b.T_lo, 14.0), div_dn(b.D_lo, 14.0)), m3_dn),
                               add_dn(L2_pos_dn(div_dn(mul_dn(5.0, b.T_lo), 14.0)),
                                      mul_dn(div_dn(b.T_hi, 14.0), L2_pos_dn(x_avg_lo))));
        b.P_lo = max({b.P_lo, div_dn(b.T_lo, 4.0), b53_dn});
        if (b.P_lo > b.P_hi) { cert++; continue; }
        if (b.P_lo >= 55.0) { cert++; continue; }

        double M2_hi = min(1.0, div_up(b.P_hi, 15.0));
        double M7_hi = min({1.0, div_up(b.P_hi, 30.35), pow_up(inv_f3_sq_up(b.P_hi), 3.5)});
        double R8_ub = min(mul_up(7.0, M2_hi), mul_up(div_up(b.T_hi, 4.0), pow_up(M2_hi, 0.75)));
        double S7_ub = min(mul_up(48.0, M7_hi), mul_up(div_up(mul_up(12.0, b.T_hi), 7.0), pow_up(M7_hi, div_up(5.0, 7.0))));

        // Exact additive disjoint DT constraint: a_dn * R8 + b_dn * S7 <= D_hi!
        // Weak LP duality with l = 0, 1/a_dn, 1/b_dn (all 100% sound upper bounds):
        double a_dn = div_dn(6.0, sqrt_up(M2_hi));
        double b_dn = div_dn(3.5, pow_up(M7_hi, div_up(3.0, 7.0)));
        double ub_sum = add_up(R8_ub, S7_ub);
        // Dual l = 1/a_dn: D_hi/a_dn + max(0, 1 - b_dn/a_dn)*S7_ub
        double d1 = add_up(div_up(b.D_hi, a_dn), mul_up(max(0.0, sub_up(1.0, div_dn(b_dn, a_dn))), S7_ub));
        // Dual l = 1/b_dn: D_hi/b_dn + max(0, 1 - a_dn/b_dn)*R8_ub
        double d2 = add_up(div_up(b.D_hi, b_dn), mul_up(max(0.0, sub_up(1.0, div_dn(a_dn, b_dn))), R8_ub));
        double rhs_ub = min({ub_sum, d1, d2});
        double rat = div_up(rhs_ub, b.P_lo);
        if (rat < 0.99) { cert++; max_ub = max(max_ub, rat); continue; }

        fesetround(FE_TONEAREST);
        double w[3] = {(b.T_hi - b.T_lo)/max(0.5, b.T_lo), (b.D_hi - b.D_lo)/max(1.0, b.D_lo), 2.0*(b.P_hi - b.P_lo)/max(0.5, b.P_lo)};
        int dim = (w[1] > w[0]) ? 1 : 0; if (w[2] > w[dim]) dim = 2;
        if (w[dim] < 1e-5 || checked > 500000) { unres++; continue; }
        Box3 b1 = b, b2 = b;
        if (dim == 0) { double m = 0.5*(b.T_lo+b.T_hi); b1.T_hi = m; b2.T_lo = m; }
        else if (dim == 1) { double m = 0.5*(b.D_lo+b.D_hi); b1.D_hi = m; b2.D_lo = m; }
        else { double m = 0.5*(b.P_lo+b.P_hi); b1.P_hi = m; b2.P_lo = m; }
        st.push_back(b1); st.push_back(b2);
    }
    fesetround(FE_TONEAREST);
    cout << "AGL(1, 8) STRICT IEEE-754 CERTIFICATE: boxes=" << checked << ", cert=" << cert
         << ", unresolved=" << unres << ", max_UB=" << fixed << setprecision(6) << max_ub << "\n";
}

void verify_agl9() {
    vector<Box3> st;
    st.push_back({1e-4, 36.0, 0.0, 378.0, 1e-5, 71.0});
    long long checked = 0, cert = 0, unres = 0;
    double max_ub = 0.0;
    const double c_33 = div_up(8.0, 124.0); // 8/124
    while (!st.empty()) {
        Box3 b = st.back(); st.pop_back(); checked++;
        double D_lo_T = max({0.0,
            sub_dn(div_dn(mul_dn(37.0, mul_dn(b.T_lo, b.T_lo)), 72.0), mul_up(8.0, b.T_hi)),
            sub_dn(mul_dn(21.0, b.T_lo), 378.0)});
        double D_hi_T = add_up(div_up(mul_up(5.0, mul_up(b.T_hi, b.T_hi)), 18.0), mul_up(0.5, b.T_hi));
        b.D_lo = max(b.D_lo, D_lo_T); b.D_hi = min(b.D_hi, D_hi_T);
        if (b.D_lo > b.D_hi) { cert++; continue; }

        double x_avg_lo = min(10.0, div_dn(mul_dn(20.0, b.D_lo), mul_up(21.0, b.T_hi)));
        double m3_dn = mul_dn(div_dn(b.T_hi, 12.0), max({0.0, sub_dn(mul_dn(1.5, x_avg_lo), 6.0), sub_dn(mul_dn(3.0, x_avg_lo), 15.0)}));
        double b54_dn = add_dn(add_dn(add_dn(div_dn(b.T_lo, 12.0), div_dn(mul_dn(5.0, b.D_lo), 126.0)), m3_dn),
                               add_dn(L2_pos_dn(div_dn(mul_dn(5.0, b.T_lo), 18.0)),
                                      mul_dn(div_dn(b.T_hi, 12.0), L2_pos_dn(x_avg_lo))));
        b.P_lo = max({b.P_lo, div_dn(mul_dn(2.0, b.T_lo), 9.0), b54_dn});
        if (b.P_lo > b.P_hi) { cert++; continue; }
        if (b.P_lo >= 71.0) { cert++; continue; }

        double M2_hi = min(1.0, div_up(b.P_hi, 15.0));
        double M4_hi = min(1.0, div_up(b.P_hi, 42.877));
        double M8_hi = min({1.0, div_up(b.P_hi, 63.65), inv_f8_up(b.P_hi)});
        double ub0 = min({mul_up(9.0, M2_hi), mul_up(div_up(b.T_hi, 4.0), pow_up(M2_hi, 0.75)), mul_up(0.2205, b.P_hi)});
        double ub1 = min(mul_up(18.0, M4_hi), mul_up(div_up(b.T_hi, 2.0), pow_up(M4_hi, 0.75)));
        double ub2 = min(mul_up(36.0, M8_hi), mul_up(b.T_hi, pow_up(M8_hi, 0.75)));

        // Exact combined DT constraint: R9/sqrt(M2) + S44/sqrt(M4) + S8/sqrt(M8) <= (1/5)*D9!
        // Plus S44/sqrt(M4) <= (1/10)*D9!
        double a0_dn = div_dn(1.0, sqrt_up(M2_hi));
        double a1_dn = div_dn(1.0, sqrt_up(M4_hi));
        double a2_dn = div_dn(1.0, sqrt_up(M8_hi));
        double ub1_eff = min(ub1, div_up(div_up(b.D_hi, 10.0), a1_dn));
        double rhs_c = div_up(b.D_hi, 5.0);

        // Weak LP duality on a0*x0 + a1*x1 + a2*x2 <= rhs_c with l = 0, 1/a0, 1/a1, 1/a2:
        double rhs_ub = add_up(add_up(ub0, ub1_eff), ub2);
        for (double a_piv : {a0_dn, a1_dn, a2_dn}) {
            double v = div_up(rhs_c, a_piv);
            if (a0_dn < a_piv) v = add_up(v, mul_up(sub_up(1.0, div_dn(a0_dn, a_piv)), ub0));
            if (a1_dn < a_piv) v = add_up(v, mul_up(sub_up(1.0, div_dn(a1_dn, a_piv)), ub1_eff));
            if (a2_dn < a_piv) v = add_up(v, mul_up(sub_up(1.0, div_dn(a2_dn, a_piv)), ub2));
            rhs_ub = min(rhs_ub, v);
        }
        double rat = add_up(c_33, div_up(rhs_ub, b.P_lo));
        if (rat < 0.99) { cert++; max_ub = max(max_ub, rat); continue; }

        fesetround(FE_TONEAREST);
        double w[3] = {(b.T_hi - b.T_lo)/max(0.5, b.T_lo), (b.D_hi - b.D_lo)/max(1.0, b.D_lo), 2.0*(b.P_hi - b.P_lo)/max(0.5, b.P_lo)};
        int dim = (w[1] > w[0]) ? 1 : 0; if (w[2] > w[dim]) dim = 2;
        if (w[dim] < 1e-5 || checked > 500000) { unres++; continue; }
        Box3 b1 = b, b2 = b;
        if (dim == 0) { double m = 0.5*(b.T_lo+b.T_hi); b1.T_hi = m; b2.T_lo = m; }
        else if (dim == 1) { double m = 0.5*(b.D_lo+b.D_hi); b1.D_hi = m; b2.D_lo = m; }
        else { double m = 0.5*(b.P_lo+b.P_hi); b1.P_hi = m; b2.P_lo = m; }
        st.push_back(b1); st.push_back(b2);
    }
    fesetround(FE_TONEAREST);
    cout << "AGL(1, 9) STRICT IEEE-754 CERTIFICATE: boxes=" << checked << ", cert=" << cert
         << ", unresolved=" << unres << ", max_UB=" << fixed << setprecision(6) << max_ub << "\n";
}

int main() {
    verify_agl8();
    verify_agl9();
    return 0;
}