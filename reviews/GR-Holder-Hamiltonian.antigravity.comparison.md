# Fidelity audit: `GR-Holder-Hamiltonian`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Holder-Hamiltonian.md`
- **Lean:** `GomesRicciardiChallenge.HypothesisHolder`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Assumption `hp2`, items `item6.5` and `item7`, lines 703–709; Theorem `thm:mainalt`, line 2412).
- **Fingerprint:** `c94eecb55babdc36d9f77c51f16a601ae5394b0619904aa6b8db20be5509ff43`

## Premises first

From `final_version.tex`, Assumption `hp2` (lines 703–709):
- Item `item6.5`: There exist $\theta > 0$, $0 < \varsigma \le 1$ with $\theta(N+1) < r\varsigma$, and $C > 0$ such that
  $$|H(x,\xi) - H(y,\xi)| \le C(1 + |\xi|)^\theta |x - y|^\varsigma \qquad \forall x, y \in \Omega,\ \xi \in \mathbb{R}^N.$$
- Item `item7`: $r > N(q - 1)$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)` | source | Box endpoints defining $\Omega = \mathrm{boxOpen}\ a\ b$ |
| `(H : Point N → Point N → ℝ)` | source | Hamiltonian $H(x, \xi)$ (`item6.5`, l. 706) |
| `(q r : ℝ)` | source | Growth exponents $q, r$ (`hp`, l. 605; `item6.5`, `item7`, l. 703–708) |

## Definition checks

- **Body:**
  `(∃ θ ς CH : ℝ, 0 < θ ∧ 0 < ς ∧ ς ≤ 1 ∧ θ * ((N : ℝ) + 1) < r * ς ∧ ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N, |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς) ∧ (N : ℝ) * (q - 1) < r`.
  Note that omitting `0 < CH` is logically equivalent to requiring `0 < CH`: any `CH : ℝ` satisfying the inequality can be replaced by `max CH 1 > 0` because `(1 + vnorm ξ) ^ θ > 0` and `vnorm (x - y) ^ ς ≥ 0`.
- **Carrier / type:** `Prop`, using Euclidean norm `vnorm` for both $|\xi|$ and $|x - y|$.
- **Representative independence:** Pointwise predicate on $H$.
- **Characterization:** Exact equivalence to items `item6.5` and `item7` of Assumption `hp2`.
- **Arbitrary choice / junk values:** None; since `1 + vnorm ξ ≥ 1 > 0` and `vnorm (x - y) ≥ 0`, `Real.rpow` is well-behaved (and `0 ^ ς = 0` for `ς > 0`).

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity notes the naming of $C_H$ and the omitted sign condition on $C_H$.
- Note vs Lean: Exact match.
- Non-vacuity: Satisfied by $H(x, \xi) = |\xi|^2$ with $N = 1, q = 2, r = 2, \theta = 1/2, \varsigma = 1, C_H = 1$.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Holder-Hamiltonian`.

Verdict: PASS
