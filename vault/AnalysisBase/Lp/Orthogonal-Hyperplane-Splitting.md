---
type: "theorem"
title: "Orthogonal hyperplane splitting along a unit direction"
summary: "For d ≥ 1 and a unit vector ν there is a measure-preserving equivalence ℝ × ℝ^(d-1) ≃ ℝ^d, (w, y) ↦ w ν + y_⊥ with y_⊥ ⟂ ν, giving Fubini along the direction ν uniformly in d, including d = 1."
tags: ["analysis", "measure-theory", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.exists_orthoEmbed_family"]
challenge: "Challenges.AnalysisBase.Lp.HyperplaneSplitting"
task: "ORTHOGONAL-HYPERPLANE-SPLITTING"
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\ge1$ and write $E_d=\mathbb{R}^d$ with its Euclidean norm and Lebesgue measure ($E_0$ is a point with Dirac mass). There is a family of maps $\mathrm{emb}_\nu:\mathbb{R}\times E_{d-1}\to E_d$, one for each $\nu\in E_d$, such that for every unit vector $\nu$:

* $(w,y)\mapsto\mathrm{emb}_\nu(w,y)$ is a measure-preserving measurable equivalence $\mathbb{R}\times E_{d-1}\simeq E_d$;
* $\langle\nu,\mathrm{emb}_\nu(w,y)\rangle=w$, $\ \|\mathrm{emb}_\nu(w,y)\|^2=w^2+\|y\|^2$, and $\mathrm{emb}_\nu(w,y)=w\nu+\mathrm{emb}_\nu(0,y)$ (the second summand is orthogonal to $\nu$);
* for every $f:E_d\to\mathbb{R}$ and $w\in\mathbb{R}$, $\int_{E_{d-1}}f(\mathrm{emb}_{-\nu}(w,y))\,dy=\int_{E_{d-1}}f(\mathrm{emb}_\nu(-w,y))\,dy$;
* for every integrable $f:E_d\to\mathbb{R}$, $(w,y)\mapsto f(\mathrm{emb}_\nu(w,y))$ is integrable on $\mathbb{R}\times E_{d-1}$ and
$$\int_{E_d}f=\int_{\mathbb{R}}\int_{E_{d-1}}f(\mathrm{emb}_\nu(w,y))\,dy\,dw .$$

(In the Lean statement the family is defined for all $\nu$, and the properties are required for $\|\nu\|=1$.) The needed linear isometry is [[Householder-Isometry-To-Unit-Vector]].

## Why it matters

Integrals over $\mathbb{R}^d$ of functions that are controlled along one direction (such as stable-law projections, or kernels decaying in the directions transverse to $\nu$) reduce to a line integral times an integral over the orthogonal hyperplane. The statement is uniform in $d$ and costs nothing at $d=1$, where the hyperplane is a point; the integrability of the usual transverse weights is [[Integrable-Transverse-Power-Weight]].

## Proof idea

The coordinate splitting $\mathbb{R}\times E_{d-1}\simeq E_d$, $(w,y)\mapsto(w,y_0,\dots,y_{d-2})$, preserves Lebesgue measure (Mathlib's `piFinSuccAbove` and `EuclideanSpace` measure lemmas). Compose it with the Householder isometry $R$ with $Re_0=\nu$, which preserves measure. Fubini then applies to the integrable function $f\circ\mathrm{emb}_\nu$. For the reflected direction, the isometry $R_{-\nu}^{-1}R_\nu$ fixes $e_0$ up to sign and induces an orthogonal map of $E_{d-1}$, which preserves the transverse integral.

## Fidelity

No printed source states this exact splitting, so this is a project lemma, formalized for use in a vanishing-viscosity and stable-law context. The existential form is deliberate: the Lean proof supplies the concrete embedding built from the Householder reflection, and only its stated properties are part of the contract. Every hypothesis ($d\ge1$, $\|\nu\|=1$, integrability of $f$) is printed above; the reflection identity holds for arbitrary $f$ since both sides are Bochner integrals of the same function composed with an orthogonal map, including values $0$ for non-integrable $f$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.HyperplaneSplitting`

**Lean:** `AnalysisBase.Lp.exists_orthoEmbed_family`, in `AnalysisBase.Lp.HyperplaneSplitting`

```lean
AnalysisBase.Lp.exists_orthoEmbed_family {d : ℕ} (hd : 1 ≤ d) :
  ∃ emb,
    (∀ (ν : EuclideanSpace ℝ (Fin d)),
        ‖ν‖ = 1 →
          (∃ e,
              MeasureTheory.MeasurePreserving (⇑e) MeasureTheory.volume MeasureTheory.volume ∧
                ∀ (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))), e (w, y) = emb ν w y) ∧
            (∀ (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))), inner ℝ ν (emb ν w y) = w) ∧
              (∀ (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))), ‖emb ν w y‖ ^ 2 = w ^ 2 + ‖y‖ ^ 2) ∧
                ∀ (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))), emb ν w y = w • ν + emb ν 0 y) ∧
      (∀ (ν : EuclideanSpace ℝ (Fin d)),
          ‖ν‖ = 1 →
            ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ),
              ∫ (y : EuclideanSpace ℝ (Fin (d - 1))), f (emb (-ν) w y) =
                ∫ (y : EuclideanSpace ℝ (Fin (d - 1))), f (emb ν (-w) y)) ∧
        ∀ (ν : EuclideanSpace ℝ (Fin d)),
          ‖ν‖ = 1 →
            ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
              MeasureTheory.Integrable f MeasureTheory.volume →
                MeasureTheory.Integrable (fun p => f (emb ν p.1 p.2)) MeasureTheory.volume ∧
                  ∫ (x : EuclideanSpace ℝ (Fin d)), f x =
                    ∫ (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))), f (emb ν w y)
```

**Proof record:** [[Orthogonal-Hyperplane-Splitting.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
