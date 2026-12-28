# Fidelity audit: `GR-Theorem-Mainalt-Existence`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Theorem-Mainalt-Existence.md`
- **Lean:** `GomesRicciardiChallenge.thm_mainalt_existence`
- **Challenge:** `Challenges.Papers.GomesRicciardi2026.MainTheorems`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Theorem `thm:mainalt`, lines 2410–2417; Definition `defmfg`, lines 779–818).
- **Fingerprint:** `b2b3f00e08ae8967d8f0cd6a827d4ff3072dbfebcf01f00704ff786e1f45dbae`

## Premises first

From `final_version.tex`, Theorem `thm:mainalt` (lines 2410–2417):
- Setting of Problem `problem_mfg` on a rectangular domain $\Omega = \prod_{i=1}^N (a_i, b_i)$ ($a_i < b_i$, $N \ge 1$) with terminal time $T > 0$, data $H, f, m_0, j, u_T$, and exponents $q > 1, r > 1$.
- Hypotheses: Assumptions `hp` (growth, coercivity, regularity), `hp3` (strict positivity and boundedness of $m_0$ and $j$), `hp4` ($r > \frac{Nq}{Nq+q-N}$), `hprect` (rectangular domain and $H$ even in each $p_i$), and items `item6.5`, `item7` of `hp2` (spatial Hölder modulus for $H$ and $r > N(q-1)$).
- Conclusion (existence half): There exists a weak solution $(u, m) \in BV(Q_T) \times L^q(Q_T)$ in the sense of Definition `defmfg`. (Line 2413 prints $L^1([0,T]; W^{1,1}(\Omega)) \times L^1([0,T]\times\Omega)$, which is recorded as misprint #5 in `paper_registry/misprints/GomesRicciardi2026.md` and ruled in `docs/GR_GU_QUESTIONS.md`, question 5.)

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)`, `(T : ℝ)` | source | Box endpoints (`item10`, l. 2342) and terminal time (`problem_mfg`, l. 377) |
| `(H : Point N → Point N → ℝ)`, `(Hp : Point N → Point N → Point N)`, `(f : ℝ → Point N → ℝ → ℝ)`, `(m0 : Point N → ℝ)`, `(j : SpaceTime N → ℝ)`, `(uT : Point N → ℝ)` | source | Problem data (`problem_mfg`, `hp`); `Hp` is the gradient witness tied to `H` by `hp.H_deriv` |
| `(q r C Cd : ℝ)` | source | Exponents $q, r$ and constants $C$ (`hp`), $C_d$ (`hp3`) |
| `hp.dim_pos` | standing | $0 < N$ |
| `hp.time_pos`, `hp.box_nondeg`, `hp.q_gt`, `hp.r_gt`, `hp.C_pos` | source | $T > 0$, $a_i < b_i$, $q > 1$, $r > 1$, $C > 0$ (`problem_mfg`, `hp`, `item10`) |
| `hp.m0_continuous`, `hp.m0_nonneg`, `hp.uT_c1`, `hp.j_continuous`, `hp.j_nonneg` | source | `hp` item 1 (l. 608–609) |
| `hp.H_continuous`, `hp.H_strictConvex`, `hp.H_deriv`, `hp.H_growth` | source | `hp` item 2 (l. 610–615) |
| `hp.f_continuous`, `hp.f_strictMono`, `hp.f_growth` | source | `hp` item 3 (l. 616–619) |
| `hp.f_vacuum` | ruled | Right-continuity of $f$ at $m = 0$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 3) |
| `hpos.C_pos`, `hpos.m0_bounds`, `hpos.j_bounds` | source | Assumption `hp3` (l. 742–748; $j$ bounds on $[0,T]\times\partial\Omega$ equivalent to $(0,T)\times\partial\Omega$ by `hp.j_continuous`) |
| `heven : HypothesisEven a b H` | source | Assumption `hprect` item `item11` (l. 2343–2346) |
| `hholder : HypothesisHolder a b H q r` | source | Assumption `hp2` items `item6.5` and `item7` (l. 703–709) |
| `huniq : HypothesisUniqueness N q r` | source | Assumption `hp4` item `item9` (l. 757–762; included in `thm:mainalt` l. 2412, accepted by owner decision of 24 November 2026, `docs/GR_GU_QUESTIONS.md`, question 7) |

## Dependency of conclusion witnesses

The conclusion `∃ u m g τ u0 uEnd uLat, IsWeakSolution ...` existentially quantifies the solution pair $(u, m)$ and its anisotropic BV witnesses $(g, \tau, u_0, u_{\rm End}, u_{\rm Lat})$, which may depend on all universally quantified problem data `(N, a, b, T, H, Hp, f, m0, j, uT, q, r, C, Cd)`. This matches the source's existence statement exactly.

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity explicitly notes the retention of `hp4` (as printed in `thm:mainalt`), the misprint in the printed solution space (row 5 of `paper_registry/misprints/GomesRicciardi2026.md`, owner decision of 24 November 2026, `docs/GR_GU_QUESTIONS.md`, question 5), and the non-vacuity proof in `Papers.GomesRicciardi2026.NonVacuity`.
- Note vs Lean: Exact match.
- Vacuity / junk values: Non-vacuous (`Papers.GomesRicciardi2026.NonVacuity` instantiates all five hypotheses simultaneously with $N = 1, H(x,p) = p^2, f(t,x,m) = m, m_0 = j = 1, u_T = 0, q = r = 2$). Under `hp` and `hpos`, `IsWeakSolution` has no junk integrals or unbounded `Hstar`.
- Weak target check: This is the full existence half of `thm:mainalt` (the rectangular-domain main theorem of the paper), not a weakened proxy.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Theorem-Mainalt-Existence`.

Verdict: PASS
