# Fidelity audit: `GR-Standing-Assumptions`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Standing-Assumptions.md`
- **Lean:** `GomesRicciardiChallenge.Hypothesis`, `GomesRicciardiChallenge.Hypothesis.mk`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Problem `problem_mfg`, lines 376–379; Assumption `hp`, lines 604–621; Assumption `hprect` item `item10`, line 2342).
- **Fingerprint:** `db0e53c1567a2233ff88cb22482b05ec06fa2896409f5cf03e5d55b469f232d6`

## Premises first

From `final_version.tex`:
- Setting (`problem_mfg`, l. 377; `hprect` item `item10`, l. 2342): $N \ge 1$, $T > 0$, rectangular domain $\Omega = \prod_{i=1}^N (a_i, b_i)$ with $a_i < b_i$.
- Assumption `hp` (l. 604–621): there exist $q > 1$, $r > 1$, $C > 0$ such that:
  1. $m_0 \in \mathcal{C}(\Omega)$ with $m_0 \ge 0$; $u_T \in \mathcal{C}^1(\overline{\Omega})$; $j \in \mathcal{C}([0,T] \times \partial\Omega)$ with $j \ge 0$.
  2. $H : \Omega \times \mathbb{R}^N \to \mathbb{R}$ is continuous in $(x, p)$, strictly convex and differentiable in $p$, and $C^{-1}|p|^r - C \le H(x, p) \le C(|p|^r + 1)$ for all $(x, p) \in \Omega \times \mathbb{R}^N$.
  3. $f : [0,T] \times \Omega \times (0, +\infty) \to \mathbb{R}$ is continuous, strictly increasing in $m$, and $C^{-1} m^{q-1} - C \le f(t, x, m) \le C(m^{q-1} + 1)$ for all $(t, x, m) \in [0,T] \times \Omega \times (0, +\infty)$.
- Standing usage (Problem `problem_mfg` l. 379, Remark `rem23` l. 650–655): $f(t, x, 0)$ is used at the vacuum $m = 0$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)` | source | Box endpoints (`item10`, l. 2342) |
| `(T : ℝ)` | source | Terminal time (`problem_mfg`, l. 377) |
| `(H : Point N → Point N → ℝ)` | source | Hamiltonian (`hp` item 2, l. 610) |
| `(Hp : Point N → Point N → Point N)` | typing | Witness function for the gradient $H_p(x, p)$, tied to `H` by `H_deriv` |
| `(f : ℝ → Point N → ℝ → ℝ)` | source | Coupling $f(t, x, m)$ (`hp` item 3, l. 616) |
| `(m0 : Point N → ℝ)` | source | Initial density $m_0$ (`hp` item 1, l. 608) |
| `(j : SpaceTime N → ℝ)` | source | Boundary inflow $j$ (`hp` item 1, l. 609) |
| `(uT : Point N → ℝ)` | source | Terminal cost $u_T$ (`hp` item 1, l. 609) |
| `(q r C : ℝ)` | source | Growth exponents $q, r$ and constant $C$ (`hp`, l. 605) |
| `Hypothesis.dim_pos` | standing | $0 < N$ (implicit in $\mathbb{R}^N$, $1 \le i \le N$) |
| `Hypothesis.time_pos` | source | $0 < T$ (`problem_mfg`, l. 377) |
| `Hypothesis.box_nondeg` | source | $\forall i, a_i < b_i$ (`hprect` item 10, l. 2342) |
| `Hypothesis.q_gt` | source | $1 < q$ (`hp`, l. 605) |
| `Hypothesis.r_gt` | source | $1 < r$ (`hp`, l. 605) |
| `Hypothesis.C_pos` | source | $0 < C$ (`hp`, l. 605) |
| `Hypothesis.m0_continuous` | source | $m_0 \in \mathcal{C}(\Omega)$ (`hp` item 1, l. 608) |
| `Hypothesis.m0_nonneg` | source | $m_0 \ge 0$ on $\Omega$ (`hp` item 1, l. 608) |
| `Hypothesis.uT_c1` | source | $u_T \in \mathcal{C}^1(\overline{\Omega})$ (`hp` item 1, l. 609) |
| `Hypothesis.j_continuous` | source | $j \in \mathcal{C}([0,T]\times\partial\Omega)$ (`hp` item 1, l. 609) |
| `Hypothesis.j_nonneg` | source | $j \ge 0$ on $[0,T]\times\partial\Omega$ (`hp` item 1, l. 609) |
| `Hypothesis.H_continuous` | source | $H$ continuous on $\Omega \times \mathbb{R}^N$ (`hp` item 2, l. 610) |
| `Hypothesis.H_strictConvex` | source | $H(x, \cdot)$ strictly convex on $\mathbb{R}^N$ (`hp` item 2, l. 611) |
| `Hypothesis.H_deriv` | source | $H(x, \cdot)$ differentiable with gradient $H_p(x, p)$ (`hp` item 2, l. 611) |
| `Hypothesis.H_growth` | source | $C^{-1}|p|^r - C \le H(x,p) \le C(|p|^r + 1)$ (`hp` item 2, l. 614) |
| `Hypothesis.f_continuous` | source | $f$ continuous on $[0,T] \times \Omega \times (0, \infty)$ (`hp` item 3, l. 616) |
| `Hypothesis.f_strictMono` | source | $f(t, x, \cdot)$ strictly increasing on $(0, \infty)$ (`hp` item 3, l. 616) |
| `Hypothesis.f_growth` | source | $C^{-1}m^{q-1} - C \le f(t,x,m) \le C(m^{q-1} + 1)$ for $m > 0$ (`hp` item 3, l. 618) |
| `Hypothesis.f_vacuum` | ruled | Right-continuity of $f(t,x,\cdot)$ at $m = 0$ fixing $f(t,x,0)$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 3) |

## Definition checks

- **Body:** All 19 fields accurately encode the domain nondegeneracy, `hp` items 1–3, and the ruled vacuum continuity `f_vacuum`.
- **Carrier / type:** `Prop`-valued structure.
- **Representative independence:** Pointwise conditions on the data functions on their domains.
- **Characterization:** Faithfully characterizes Assumption `hp` on a nondegenerate box together with `f_vacuum`.
- **Arbitrary choice / junk values:** None. `C_pos` avoids division by zero in `C⁻¹`; `H_deriv` pins `Hp` via `HasFDerivAt` on `boxOpen a b`; `f_vacuum` pins `f t x 0` without relying on arbitrary extension values; `Real.rpow` is applied only to `vnorm p ≥ 0` (with `r > 1`) and `m > 0`.

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity documents the tacit $N \ge 1, T > 0$, the closure convention for $u_T$, `f_vacuum` (24 November 2026 decision), and the misprints in the paper's example (rows 1–2 of `paper_registry/misprints/GomesRicciardi2026.md`).
- Note vs Lean: Exact match for all fields.
- Non-vacuity: Proved in `Papers.GomesRicciardi2026.NonVacuity` (e.g. $N = 1, a = 0, b = 1, T = 1, H(x,p) = p^2, H_p(x,p) = 2p, f(t,x,m) = m, m_0 = 1, j = 1, u_T = 0, q = r = 2, C = 1$).

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Standing-Assumptions`.

Verdict: PASS
