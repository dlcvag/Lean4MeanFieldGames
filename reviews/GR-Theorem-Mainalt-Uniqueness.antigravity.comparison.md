# Fidelity audit: `GR-Theorem-Mainalt-Uniqueness`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Theorem-Mainalt-Uniqueness.md`
- **Lean:** `GomesRicciardiChallenge.thm_mainalt_uniqueness`
- **Challenge:** `Challenges.Papers.GomesRicciardi2026.MainTheorems`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Theorem `thm:mainalt`, lines 2410–2417; Definition `defmfg`, lines 779–818).
- **Fingerprint:** `f495d0370198775ef551a47532aa96754fcc61ca5deb55985d55571cf848521d`

## Premises first

From `final_version.tex`, Theorem `thm:mainalt` (lines 2410–2417):
- Under the same setting and hypotheses as the existence half (Assumptions `hp`, `hp3`, `hp4`, `hprect`, and items `item6.5`, `item7` of `hp2`), if $(u_1, m_1)$ and $(u_2, m_2)$ are two weak solutions of Problem `problem_mfg` in the sense of Definition `defmfg`, then:
  - $m_1 = m_2$ almost everywhere on $Q_T$, and
  - $u_1 = u_2$ almost everywhere on $\{m_1 > 0\}$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)`, `(T : ℝ)` | source | Box endpoints (`item10`, l. 2342) and terminal time (`problem_mfg`, l. 377) |
| `(H : Point N → Point N → ℝ)`, `(Hp : Point N → Point N → Point N)`, `(f : ℝ → Point N → ℝ → ℝ)`, `(m0 : Point N → ℝ)`, `(j : SpaceTime N → ℝ)`, `(uT : Point N → ℝ)`, `(q r C Cd : ℝ)` | source | Problem data, exponents, and constants |
| `hp.dim_pos` | standing | $0 < N$ |
| `hp.time_pos`, `hp.box_nondeg`, `hp.q_gt`, `hp.r_gt`, `hp.C_pos` | source | $T > 0$, $a_i < b_i$, $q > 1$, $r > 1$, $C > 0$ |
| `hp.m0_continuous`, `hp.m0_nonneg`, `hp.uT_c1`, `hp.j_continuous`, `hp.j_nonneg` | source | `hp` item 1 (l. 608–609) |
| `hp.H_continuous`, `hp.H_strictConvex`, `hp.H_deriv`, `hp.H_growth` | source | `hp` item 2 (l. 610–615) |
| `hp.f_continuous`, `hp.f_strictMono`, `hp.f_growth` | source | `hp` item 3 (l. 616–619) |
| `hp.f_vacuum` | ruled | Right-continuity of $f$ at $m = 0$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 3) |
| `hpos.C_pos`, `hpos.m0_bounds`, `hpos.j_bounds` | source | Assumption `hp3` (l. 742–748) |
| `heven : HypothesisEven a b H` | source | Assumption `hprect` item `item11` (l. 2343–2346) |
| `hholder : HypothesisHolder a b H q r` | source | Assumption `hp2` items `item6.5` and `item7` (l. 703–709) |
| `huniq : HypothesisUniqueness N q r` | source | Assumption `hp4` item `item9` (l. 757–762) |
| `{u₁ m₁ u₂ m₂ : SpaceTime N → ℝ}` | source | Two solution pairs $(u_1, m_1)$ and $(u_2, m_2)$ (`thm:mainalt`, l. 2414) |
| `{g₁ g₂}`, `{τ₁ τ₂}`, `{u0₁ uEnd₁ u0₂ uEnd₂}`, `{uLat₁ uLat₂}` | ruled | Anisotropic BV witnesses for each solution; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `h₁`, `h₂` (`IsWeakSolution`, with all 10 fields each: `value_bv`, `density_lq`, `density_nonneg`, `weighted_gradient`, `hj_sub`, `terminal_trace`, `hj_eq`, `transport`, `energy_integrable`, `energy_eq`) | ruled | Both pairs are weak solutions in the sense of Definition `defmfg`, with the witness-based BV, `TestLip` transport, and `terminalPairing` formulations accepted by owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, questions 2–6) |

## Dependency of conclusion witnesses

The conclusion `m₁ =ᵐ[cylMeasure a b T] m₂ ∧ ∀ᵐ z ∂(cylMeasure a b T), 0 < m₁ z → u₁ z = u₂ z` contains no existential constants or witnesses; it asserts the exact a.e. equalities stated in `thm:mainalt` (lines 2415–2416).

## Source vs note and note vs Lean

- Source vs note: Exact match.
- Note vs Lean: Exact match.
- Vacuity / junk values: Non-vacuous by `thm_mainalt_existence` combined with `Papers.GomesRicciardi2026.NonVacuity`. Under `hp` and `hpos`, `IsWeakSolution` has no junk integrals or unbounded `Hstar`.
- Weak target check: This is the full uniqueness half of `thm:mainalt`, universally quantifying over arbitrary BV witnesses for each of the two solutions.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Theorem-Mainalt-Uniqueness`.

Verdict: PASS
