# Fidelity audit of `Lipschitz-Domain-Density`

## Premises from the source

- **Evans and Gariepy (2015), §4.2, Theorem 4.3(i), p. 151**:
  - Standing assumption (§4.1): $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is open.
  - Hypotheses: $U$ is bounded, $\partial U$ is Lipschitz, and $1 \le p < \infty$.
  - Conclusion: For every $f \in W^{1,p}(U)$, there exists a sequence $\{f_k\} \subseteq W^{1,p}(U) \cap C^\infty(\overline{U})$ such that $f_k \to f$ in $W^{1,p}(U)$.
- **Evans (2010), §5.3.3, Theorem 3, p. 266**:
  - Same result for bounded open $U$ with $C^1$ boundary and $1 \le p < \infty$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary $\partial U$. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$. |
| `(hp : p ≠ ⊤)` | `source` | $p < \infty$; the theorem fails at $p = \infty$ (a Lipschitz function with a corner, such as $|x|$ on $(-1, 1)$, has discontinuous weak derivative and cannot be approximated in $W^{1,\infty}$ by $C^1$ functions). |

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is `Dense` for the subset of `W1p volume Ω p` agreeing a.e. on $\Omega$ with some $f \in C_c^\infty(\mathbb{R}^{n+1})$.

## Source vs. note vs. Lean

- Source against note: Matches Evans–Gariepy Theorem 4.3(i) (and strengthens $C^\infty(\overline{\Omega})$ to restrictions of $C_c^\infty(\mathbb{R}^{n+1})$, which is noted in Fidelity; also explains why $p = \infty$ is excluded).
- Note against Lean: `dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzExtension` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values (`=ᵐ[volume.restrict Ω]` on `TauCeti.W1p.value u`).

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Lipschitz-Domain-Density`.

Verdict: PASS
