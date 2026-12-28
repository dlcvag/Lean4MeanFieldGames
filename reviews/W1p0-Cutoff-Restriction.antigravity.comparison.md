# Fidelity audit of `W1p0-Cutoff-Restriction`

## Premises from the source

- This note is a `project-lemma` (motivated by local boundary estimates in Gilbarg & Trudinger §8.10, p. 202):
  - Let $E$ be a finite-dimensional real inner-product space with an additive Haar measure $\mu$, $\Omega, V \subseteq E$ open, and $1 \le p \le \infty$.
  - Item 1: If $w \in W_0^{1,p}(\Omega)$ and $\zeta \in C_c^\infty(E)$ has $\operatorname{supp}\zeta \subseteq V$, then there exists $w' \in W_0^{1,p}(\Omega \cap V)$ with $w' = \zeta w$ a.e. on $\Omega \cap V$.
  - Item 2: If $B \subseteq E$ is open and $u \in W^{1,p}(\Omega)$ satisfies `BoundaryLEOn u k B`, then the restriction of $u$ to $\Omega \cap V$ satisfies `BoundaryLEOn (w1p_restrictL _ u) k (B ⊓ V)`.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type u_1}` with `[MeasurableSpace E]`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[FiniteDimensional ℝ E]`, `[BorelSpace E]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "owner ruling on the setting of the TauCeti Sobolev spaces"): permits any finite-dimensional real inner-product space `E`. |
| `{mu : Measure E}`, `[mu.IsAddHaarMeasure]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, same owner ruling): permits any additive Haar measure `mu`. |
| `{Omega : Opens E}`, `{V : Opens E}` | `source` | Open sets $\Omega, V \subseteq E$. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p \le \infty$ (both items hold including $p = \infty$, per `docs/SPEC_CHANGES.md`, 25 November 2026). |
| `{w : W1p mu Omega p}`, `(hw : w ∈ w1p0Submodule mu Omega p)` in item 1 | `source` | Function $w \in W_0^{1,p}(\Omega)$. |
| `{ζ : E → ℝ}`, `(hζ : ContDiff ℝ ∞ ζ)`, `(hζc : HasCompactSupport ζ)`, `(hζV : tsupport ζ ⊆ V)` in item 1 | `source` | Smooth compactly supported cut-off $\zeta \in C_c^\infty(V)$. |
| `{u : W1p mu Omega p}`, `{k : ℝ}`, `{B : Opens E}`, `(hu : BoundaryLEOn u k B)` in item 2 | `source` | Function $u \in W^{1,p}(\Omega)$, level $k$, and open portion $B$ (`docs/SPEC_CHANGES.md`, 25 November 2026) with `BoundaryLEOn u k B`. |

## Theorem verdicts (constants and witnesses)

- In `exists_mem_w1p0Submodule_inf_of_tsupport_subset`, the witness `w' ∈ w1p0Submodule mu (Omega ⊓ V) p` is uniquely determined by `value w' =ᵐ[mu.restrict (Omega ⊓ V)] fun x => ζ x * value w x`.
- `BoundaryLEOn.restrict` has no existential constants.

## Source vs. note vs. Lean

- Source against note: Project lemma; both items are clearly stated for all $1 \le p \le \infty$, and the Fidelity section cites the 25 November 2026 owner ruling and explains the relation to Gilbarg–Trudinger §8.10.
- Note against Lean: Both `exists_mem_w1p0Submodule_inf_of_tsupport_subset` and `BoundaryLEOn.restrict` match the note's Statement and `Challenges.AnalysisBase.Sobolev.BoundaryInequality` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. $w = 0, \zeta = 0$; $u = 0, k = 0$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `W1p0-Cutoff-Restriction`.

Verdict: PASS
