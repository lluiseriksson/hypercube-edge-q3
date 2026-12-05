# Breaking Offner's 17-Year Barrier for the Hypercube Edge Turán Density $\pi_e(Q_3) < 21/25$ and $3$-Cube Edge-Hitting Sets $c(Q_3) > 4/25$

[![Verify Lean 4 & Zero-Float Python](https://github.com/lluiseriksson/hypercube-edge-q3/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-edge-q3/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**License:** MIT

## Main Result

We establish the first flag-algebra lower bound on the $3$-cube edge-hitting density $c(Q_3) = 1 - \pi_e(Q_3)$ in the $n$-dimensional hypercube $Q_n$, breaking David Offner's 17-year-old barrier ($28{,}635/245{,}760 = 1{,}909/16{,}384 \approx 0.116516$, *Discrete Math.* 2009) by **+37.50% relative** and closing **32.73%** of the remaining gap to the Alon–Krech–Szabó (2007) conjecture $c(Q_3) = 1/4$:

$$\pi_e(Q_3) \;\le\; \frac{214{,}987{,}249}{256{,}000{,}000} \;=\; 0.83979394140625 \;<\; \frac{21}{25} \;=\; 0.84,$$

$$c(Q_3) \;=\; 1 - \pi_e(Q_3) \;\ge\; \frac{41{,}012{,}751}{256{,}000{,}000} \;=\; 0.16020605859375 \;>\; \frac{4}{25} \;=\; 0.16.$$

### Key Corollaries & Architecture
1. **Two-Stage Exact $Q_4$ Active-Support Dichotomy + Cauchy–Schwarz PSD Domination:** The full $143$-orbit $Q_3$ edge flag-algebra SDP already yields $c(Q_3) \ge 0.147115$ ($\pi_e(Q_3) \le 0.852885$). Lifting to $Q_4$ over $18$ active $Q_3$-edge orbits ($371/4{,}095 = 9.06\%$ of labeled $Q_3$-free subgraphs) with full all-irrep $\mathrm{Stab}_{B_2}(t)$-symmetrized $(2,3)$ blocks ($142$ flags across all $6$ $Q_2$-edge types) and an unordered $10$-flag $(0,2)$ block dominated on Case~2 by Cauchy–Schwarz PSD diagonal domination ($2 Q_{ij} \le Q_{ii} + Q_{jj} \le 2 \max_r Q_{rr}$) avoids unfiltered $2^{32}$ enumeration via an exact three-way partition: Case~1 ($991$ canonical adjacent pairs, $4{,}035{,}983$ valid $Q_3$-free $Q_4$s), Case~2b ($1{,}684$ canonical opposite pairs, $126{,}812$ valid reps), and Case~2a ($2$ linear inequalities).
2. **Explicit Non-Asymptotic All-$n$ Envelope $B_3^e(n)$ ($n \ge 4$):** Strictly dominates $Q_4$-averaging ($29/32$) for $n \ge 37$, $Q_5$-averaging ($9/10$) for $n \ge 40$, $Q_6$-averaging ($85/96$) for $n \ge 52$, Offner's 2009 asymptotic bound ($217{,}125/245{,}760 = 14{,}475/16{,}384$) for **$n \ge 54$**, and $21/25 = 0.84$ for $n \ge 10{,}826$ — all five sharp at $n_0 - 1$ and formally proved in Lean~4.31.0.
3. **Higher-Dimensional Edge-Hitting Projection:** $c(Q_d) \ge \frac{1}{4} c(Q_{d-1})$ yields $c(Q_4) \ge 41{,}012{,}751/1{,}024{,}000{,}000 = 0.0400515\dots > 1/25 = 0.04$.
4. **All-$n$ $4$-Polychromatic Coloring & Kernel-Verified Witnesses:** Lean~4.31.0 formally verifies Alon–Krech–Szabó's $4$-polychromatic coloring $\chi(v,i) = (|v| \bmod 2, \sum_{j<i} v_j \bmod 2)$ hitting every $Q_3$ in $Q_n$ for all $n \ge 3$ with color class $(0,1)$ of exact size $(n-2)2^{n-3}$, plus exact $Q_4$ ($3$-edge) and $Q_5$ ($8$-edge) witnesses.

## Independent Verification

```bash
# Primary AST-audited, zero-float pure-stdlib verifier (6/6 checks, ~30s)
python -B verify/verify_zero_float.py

# Secondary Burnside, Stab-invariance & verbatim Fraction LHS==RHS verifier (5/5 checks, ~0.1s)
python -B verify/verify_cross_and_invariance.py

# Zero-dependency Lean 4.31.0 formalization (0 sorry, standard axioms only, ~3s)
cd lean && lake build && lake exe hypercube-edge-q3
```
