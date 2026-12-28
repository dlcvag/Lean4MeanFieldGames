# Fidelity audit of `Lipschitz-Domain-Trace-Composition`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- **Kinderlehrer and Stampacchia (2000), Chapter II, Appendix A, Theorem A.1 & Corollaries A.5–A.6 (pp. 50–54)**:
  - For an open set $\Omega \subseteq \mathbb{R}^N$, $u \in W^{1,s}(\Omega)$ ($1 \le s \le \infty$), $\max(u, 0) \in W^{1,s}(\Omega)$ (and $\max(u - k, 0) \in W^{1,s}(\Omega)$ when $\Omega$ is bounded so constants are in $L^s$).
- This note is a `project-lemma` stating the boundary trace counterparts (`comp_ae_eq`, `posPart_sub_ae_eq`) for $1 \le p < \infty$ on a bounded Lipschitz domain, together with `exists_value_eq_posPart_sub` for all $1 \le p \le \infty$ on any bounded open set.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$ (needed for trace and for $(u - k)^+ \in L^p(\Omega)$ when $k < 0$). |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` in `comp_ae_eq`, `posPart_sub_ae_eq` | `source` | Lipschitz boundary condition (omitted in `exists_value_eq_posPart_sub`). |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$ (includes $p = \infty$ in `exists_value_eq_posPart_sub`). |
| `(hp : p ≠ ⊤)` in `comp_ae_eq`, `posPart_sub_ae_eq` | `ruled` | `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (1 December 2026): the $p = \infty$ endpoint uses a different proof (Lipschitz representative instead of vertical averages/density) and is proved separately in `Lipschitz-Domain-Trace-Composition-Top`. |
| `{T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure Ω)}`, `(hT : IsBoundaryTrace Ω p T)` | `source` | Boundary trace operator $T$. |
| `{θ : ℝ → ℝ}`, `{L : NNReal}`, `(hθ : LipschitzWith L θ)` in `comp_ae_eq` | `source` | Lipschitz function $\theta$. |
| `(k : ℝ)` in `posPart_sub_ae_eq`, `exists_value_eq_posPart_sub` | `source` | Truncation level $k \in \mathbb{R}$. |
| `(u v : W1p volume Ω p)`, `(hv : value v =ᵐ[volume.restrict Ω] ...)` | `source` | Sobolev functions and composition/truncation identity a.e. in $\Omega$. |

## Proof sketch for the `plan.md` section 14 endpoint separation

For $1 \le p < \infty$, `comp_ae_eq` and `posPart_sub_ae_eq` follow from $L^1$ convergence of vertical-segment averages to $Tu$ in each Lipschitz chart. For $p = \infty$, the continuous (Lipschitz) representative gives the same identities directly in `Lipschitz-Domain-Trace-Composition-Top`. Meanwhile `exists_value_eq_posPart_sub` holds in one statement for all $1 \le p \le \infty$.

## Theorem verdicts (constants and witnesses)

- `comp_ae_eq` and `posPart_sub_ae_eq` have no existential constants.
- In `exists_value_eq_posPart_sub`, the witness `v : W1p volume Ω p` is uniquely determined by `value v =ᵐ[volume.restrict Ω] fun z => max (value u z - k) 0`.

## Source vs. note vs. Lean

- Source against note: Accurately states all three declarations and records in Fidelity the relation to Kinderlehrer–Stampacchia Appendix A and the separate $p = \infty$ note.
- Note against Lean: All three declarations (`comp_ae_eq`, `posPart_sub_ae_eq`, `exists_value_eq_posPart_sub`) match the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (`exists_value_eq_posPart_sub` ensures non-vacuity of `posPart_sub_ae_eq`). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports three missing wikilinks (`Boundary-Trace-Definitions`, `Lipschitz-Boundary`, `Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
