# Audit comparison: `BD-Poincare-Korn`

Verdict: PASS

Revised on 10 December 2026 after commit `70befa033` strengthened `AnalysisBase.BoundedVariation.bd_poincare_korn` from $L^1(\Omega)$ to $L^{(n+1)/n}(\Omega)$ (with exponent $\infty$ at $n = 0$) under owner's rulings R21 and R22 (`pending_decisions.md`, `docs/SPEC_CHANGES.md`) and linked `[[Bounded-Variation]]` in the note.

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Section 1.1 (assumption (1.1), p. 9) and Proposition 2.4, equation (2.16), pp. 18–19.
- **Premises in source:**
  - Spatial dimension $N \ge 1$ (Section 1.1, p. 9: "valid for any dimension"; Proposition 2.4 uses the Sobolev exponent $N/(N-1)$, which is finite for $N \ge 2$ and equals $\infty$ in the limit $N = 1$).
  - A bounded open set $\Omega \subseteq \mathbb{R}^N$ with $C^1$ boundary locally on one side of $\Omega$ (assumption (1.1), p. 9); generalized here to a Lipschitz boundary (`HasLipschitzBoundary Ω`).
  - Connectedness of $\Omega$: omitted in Temam–Strang Proposition 2.4, though used via the kernel characterization (2.10)–(2.11) and mathematically essential (the inequality fails on two disjoint balls); recorded by owner's ruling R21.
- **Conclusion in source:** There exists a constant $c_2(\Omega)$ depending only on $\Omega$ (and $N$), independent of $u$, such that for every $u \in BD(\Omega)$ there exists a rigid motion $r \in \mathcal{R}$ with
  $$\|u - r\|_{L^{N/(N-1)}(\Omega)^N} \le c_2(\Omega) \sum_{i,j=1}^N \|\varepsilon_{ij}(u)\|_{M_1(\Omega)}.$$

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bd_poincare_korn` in `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:43`, using `MemBD`, `deformationVariation`, `SymUnitTensorField`, and `IsRigidMotion` (`lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean`) and `HasLipschitzBoundary` / `LipschitzChart` (`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean`):

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `ruled (pending_decisions.md, R22)` | Ambient Euclidean dimension $N = n + 1 \ge 1$ matching `HasLipschitzBoundary` and owner's ruling R22 (`pending_decisions.md`, `docs/SPEC_CHANGES.md`), which specifies $N = n + 1$ with exponent `(n + 1 : ℝ≥0∞) / n = ∞` at $n = 0$ ($N = 1$). |
| `{Ω : Set (E (n + 1))}` | `source` | Domain $\Omega \subseteq \mathbb{R}^{n+1}$ in Temam–Strang Proposition 2.4. |
| `(hΩ : IsOpen Ω)` | `source` | Openness of $\Omega$ in Temam–Strang Section 1.1. |
| `(hb : Bornology.IsBounded Ω)` | `source` | Boundedness of $\Omega$ in Temam–Strang Section 1.1. |
| `(hc : IsConnected Ω)` | `ruled (pending_decisions.md, R21)` | Connectedness of $\Omega$, recorded by owner's ruling R21 (`pending_decisions.md`, `docs/SPEC_CHANGES.md`, 10 December 2026); mathematically essential because a field equal to distinct rigid motions on two disjoint balls has zero deformation variation. |
| `(hL : HasLipschitzBoundary Ω)` | `ruled (plan.md, section 14)` | Lipschitz boundary regularity (strictly weaker than Temam–Strang's $C^1$ boundary in (1.1), hence a strictly stronger theorem; each `LipschitzChart` contains only `motion`, `graph`, `lip`, `radius`, `lipschitz`, `radius_pos` with `Fits`, with no hidden excess hypotheses). Proof sketch for the generalization is given below. |

## Proof sketch for the Lipschitz-boundary generalization (`plan.md`, section 14) and the $n = 0$ endpoint (R22)

- **Case $n = 0$ ($N = 1$):** In `ℝ≥0∞`, `((0 + 1 : ℝ≥0∞) / 0) = 1 / 0 = 1 * 0⁻¹ = ⊤`, so `eLpNorm (u - r) ((0 + 1 : ℝ≥0∞) / 0) (volume.restrict Ω)` is the $L^\infty(\Omega)$ norm. A bounded connected open set $\Omega \subseteq \mathbb{R}$ is a nonempty bounded open interval $(a, b)$. In dimension $1$, `MemBD (a, b) u` is `MemBV (a, b) u`, `deformationVariation (a, b) u = |Du|((a, b))`, and rigid motions are constant functions. Every $u \in BV((a, b))$ has a good representative $\tilde u$ agreeing a.e. with $u$ whose oscillation is at most $|Du|((a, b))$; setting $r(x) = \tilde u(x_0)$ for any $x_0 \in (a, b)$ gives $\|u - r\|_{L^\infty((a, b))} \le |Du|((a, b))$ with $C = 1$.
- **Case $n \ge 1$ ($N = n + 1 \ge 2$):** On a bounded connected Lipschitz domain, compactness of `frontier Ω` gives a finite cover by `LipschitzChart` balls where $\Omega$ is locally a Lipschitz epigraph $x_1 > \varphi(x')$; the coordinate direction $e_1$ (and a cone around it) is uniformly transversal to the graph, so Temam–Strang's trace theorem (Theorem 1.1) and bounded zero-extension $u \mapsto \tilde u \in BD(\mathbb{R}^{n+1})$ (Proposition 1.1) extend to Lipschitz boundaries. Composing with Strauss's inequality on $\mathbb{R}^{n+1}$ gives the continuous embedding $BD(\Omega) \hookrightarrow L^{(n+1)/n}(\Omega)$ (Proposition 1.2). Since $\Omega$ is connected, the kernel of $|\varepsilon(\cdot)|(\Omega)$ is the finite-dimensional space $\mathcal{R}$ of rigid displacements (`BD-Kernel-Rigid-Displacements`), and by compact embedding $BD(\Omega) \hookrightarrow L^1(\Omega)$ on bounded Lipschitz domains (`BD-Compact-Embedding`) and lower semicontinuity of `deformationVariation`, $\inf_{r \in \mathcal{R}} \|u - r\|_{BD(\Omega)} \le c_1(\Omega) |\varepsilon(u)|(\Omega)$ with attainment at some $r \in \mathcal{R}$. Combining with the continuous embedding into $L^{(n+1)/n}(\Omega)$ yields $\|u - r\|_{L^{(n+1)/n}(\Omega)} \le C(\Omega) |\varepsilon(u)|(\Omega)$.

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.BoundedVariation.bd_poincare_korn` in `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:43` matches the Statement and Fidelity sections of `vault/AnalysisBase/BoundedVariation/BD-Poincare-Korn.md` verbatim.
- **Constants and witnesses:** `∃ C : ℝ≥0` is quantified outside `∀ u, MemBD Ω u → ...`, so `C` depends only on `n` and `Ω` (matching Temam–Strang's "$c_2$ depends only on $\Omega$"). The rigid displacement `r` depends on `u` (and `Ω`). The Frobenius total variation `deformationVariation Ω u` is equivalent to $\sum_{i,j} \|\varepsilon_{ij}(u)\|_{M_1(\Omega)}$ up to dimension-dependent factors absorbed into `C`.
- **Conclusion strength:** Now matches Temam–Strang Proposition 2.4's full critical exponent $L^{N/(N-1)}(\Omega)$ (with $L^\infty$ at $N = 1$), per ruling R22.
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$, $u = 0$, $r = 0$, $C = 1$. `MemBD Ω u` guarantees `Integrable u (volume.restrict Ω)` and `deformationVariation Ω u < ⊤`, so `deformationVariation` uses genuine Bochner integrals and `C * deformationVariation Ω u` never encounters `0 * ⊤`. Since `r` is affine and `Ω` is bounded, `u - r` is `AEStronglyMeasurable` on `volume.restrict Ω`, so `eLpNorm (u - r) ((n + 1 : ℝ≥0∞) / n) (volume.restrict Ω)` is genuine for all `n : ℕ`.
- **Coherence warnings:** `mfg.py coherence` now reports `coherence: 1097 notes, 0 problems` (the previously flagged missing link to `Bounded-Variation` is resolved; there are no argumentless `Prop`s or mathematical fidelity warnings in the closure).

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes Temam–Strang (1980), Proposition 2.4 in $L^{(n+1)/n}(\Omega)$ (with $L^\infty$ for $n = 0$), validly generalized to bounded connected Lipschitz domains under rulings R21, R22, and `plan.md` section 14, with no excess hypotheses and exact constant quantification.
