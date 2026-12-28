---
type: "theorem"
title: "Strict smooth approximation of BD fields"
summary: "Every BD field on an open set is an L1 limit of fields smooth on the set whose total deformations converge to its own."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bd_smooth_strict_approximation"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationStructure"
task: "BD-STRICT-APPROXIMATION"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ be open and $u\in BD(\Omega)$, in the sense of [[Bounded-Deformation]]. Then there are fields $v_n\in BD(\Omega)$, each $C^\infty$ on $\Omega$, with
$$
\lVert v_n-u\rVert_{L^1(\Omega)}\to0,\qquad\lvert\varepsilon(v_n)\rvert(\Omega)\to\lvert\varepsilon(u)\rvert(\Omega).
$$

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

Strict convergence is the topology in which the trace is continuous, [[BD-Trace-Theorem]]; this density result transfers identities from smooth fields to BD.

## Proof idea

The Anzellotti--Giaquinta argument, as for BV (Evans--Gariepy, Theorem 5.3): a locally finite partition of unity subordinate to a cover of $\Omega$ by relatively compact open sets, and a mollification of each piece at a scale small enough that the error terms, which involve $u\otimes\nabla\zeta_k$ and not the full gradient of $u$, sum to less than $1/n$. Lower semicontinuity, [[BD-Variation-Lower-Semicontinuity]], gives the reverse inequality.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Uses a regularization of BD fields with convergence of the total strains on p. 14 and p. 17, without a statement on general domains; the theorem is Anzellotti and Giaquinta's (1980), proposed as `anzellottiExistenceDisplacementField1980`, which is not in `literature/`. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The BV analogue is the library's `BV-Smooth-Strict-Approximation`, whose proof should be reused with $u\odot\nabla\zeta$ in place of $u\nabla\zeta$. The approximations are smooth on $\Omega$, not up to the boundary.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationStructure`

**Lean:** `AnalysisBase.BoundedVariation.bd_smooth_strict_approximation`, in `AnalysisBase.BoundedVariation.DeformationStructure`

```lean
AnalysisBase.BoundedVariation.bd_smooth_strict_approximation {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (hu : AnalysisBase.BoundedVariation.MemBD Ω u) :
  ∃ v,
    (∀ (n : ℕ), AnalysisBase.BoundedVariation.MemBD Ω (v n) ∧ ContDiffOn ℝ (↑⊤) (v n) Ω) ∧
      Filter.Tendsto (fun n => MeasureTheory.eLpNorm (v n - u) 1 (MeasureTheory.volume.restrict Ω))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => AnalysisBase.BoundedVariation.deformationVariation Ω (v n))
          Filter.atTop (nhds (AnalysisBase.BoundedVariation.deformationVariation Ω u))
```

**Proof record:** [[BD-Smooth-Strict-Approximation.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
