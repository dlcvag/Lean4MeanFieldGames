# Fidelity audit: `GR-Box-And-Cylinder`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Box-And-Cylinder.md`
- **Lean:** `GomesRicciardiChallenge.Point`, `GomesRicciardiChallenge.SpaceTime`, `GomesRicciardiChallenge.vnorm`, `GomesRicciardiChallenge.dotFunctional`, `GomesRicciardiChallenge.boxOpen`, `GomesRicciardiChallenge.boxClosed`, `GomesRicciardiChallenge.cylinder`, `GomesRicciardiChallenge.closedCylinder`, `GomesRicciardiChallenge.lateralSet`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (`problem_mfg`, lines 376–379; Section 2.1, lines 535–538; `hprect` item `item10`, line 2342).
- **Fingerprint:** `359993f7264030c11f04fffb67a94b8989f1b6cdd1f37855c13a2c8ea087a010`

## Premises first

From `final_version.tex`:
- Ambient space is $\mathbb{R}^N$ ($N \ge 1$) equipped with the Euclidean inner product $p \cdot q$ and Euclidean norm $|p| = \sqrt{p \cdot p}$.
- For the rectangular theorem (`hprect`, line 2342), $\Omega = \prod_{i=1}^N (a_i, b_i)$ with $a_i < b_i$, closure $\overline{\Omega} = \prod_{i=1}^N [a_i, b_i]$, and boundary $\partial\Omega = \overline{\Omega} \setminus \Omega$.
- Terminal time $T > 0$; cylinder $Q_T = [0,T] \times \Omega$ (open interior $(0,T) \times \Omega$ in PDE equations, differing by a null set); closed cylinder $[0,T] \times \overline{\Omega}$; lateral boundary $[0,T] \times \partial\Omega$ (where $j$ is continuous, line 609).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Point`: `(N : ℕ)` | standing | Ambient spatial dimension $N$; carrier `Fin N → ℝ` ruled by owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 1) |
| `SpaceTime`: `(N : ℕ)` | standing | Ambient spatial dimension $N$ for $\mathbb{R} \times \mathbb{R}^N$ |
| `vnorm`: `{N : ℕ}`, `(p : Point N)` | source | Vector $p \in \mathbb{R}^N$ for Euclidean norm $|p|$ (l. 614, 706) |
| `dotFunctional`: `{N : ℕ}`, `(q : Point N)` | typing | Vector $q \in \mathbb{R}^N$ converted to the continuous linear map $w \mapsto q \cdot w$ for `HasFDerivAt` |
| `boxOpen`, `boxClosed`: `{N : ℕ}`, `(a b : Point N)` | source | Endpoints $a, b \in \mathbb{R}^N$ of the rectangular domain (`item10`, l. 2342) |
| `cylinder`, `closedCylinder`, `lateralSet`: `{N : ℕ}`, `(a b : Point N)`, `(T : ℝ)` | source | Box endpoints $a, b$ and terminal time $T$ (`problem_mfg`, l. 377; `item10`, l. 2342) |

## Definition checks

- **Body:**
  - `Point N := Fin N → ℝ`, `SpaceTime N := ℝ × Point N`.
  - `vnorm p := Real.sqrt (p ⬝ p)`: since $p \cdot p = \sum_i p_i^2 \ge 0$, `Real.sqrt` is exact and never hits negative junk values.
  - `dotFunctional q := ∑ i, q i • ContinuousLinearMap.proj i`: evaluates on $w$ to $\sum_i q_i w_i = q \cdot w$.
  - `boxOpen`, `boxClosed`, `cylinder`, `closedCylinder`, `lateralSet` match $\prod_i (a_i, b_i)$, $\prod_i [a_i, b_i]$, $(0,T) \times \Omega$, $[0,T] \times \overline{\Omega}$, and $[0,T] \times (\overline{\Omega} \setminus \Omega)$ exactly.
- **Carrier / type:** Using `Fin N → ℝ` with explicit `vnorm` was accepted by the owner on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 1). The Mathlib sup norm on `Fin N → ℝ` is never used for any paper quantity.
- **Representative independence:** Not quotient-based; all definitions are direct pointwise/set constructions.
- **Characterization:** Each definition directly defines the geometric object or norm meant by the paper. For $a_i < b_i$, `boxClosed a b \ boxOpen a b` is literally $\partial\Omega$.
- **Arbitrary choice / junk values:** None. Degenerate cases ($a_i \ge b_i$ or $T \le 0$) yield empty open sets; nondegeneracy is imposed in `Hypothesis`, as the note explicitly states.

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity records the `Fin N → ℝ` carrier decision, the open vs closed time endpoints of `cylinder`, and the lateral boundary definition.
- Note vs Lean: All 9 declarations match the note's Statement verbatim.
- Non-vacuity: Standard (e.g. $N = 1$, $a = 0$, $b = 1$, $T = 1$).

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Box-And-Cylinder`.

Verdict: PASS
