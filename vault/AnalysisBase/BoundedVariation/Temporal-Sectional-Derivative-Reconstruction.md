---
type: "theorem"
title: "Slicing a finite time derivative on the cylinder"
summary: "A cylinder L1 function with a finite signed weak time derivative has a Borel representative with normalized BV time sections whose derivatives reconstruct the time derivative on rectangles."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.temporal_sectional_reconstruction"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SectionalBridge"
task: "TEMPORAL-SECTIONAL-DERIVATIVE-RECONSTRUCTION"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $T>0$. Let $u:\mathbb R\times\mathbb T^d\to\mathbb R$ be integrable for the [[Cylinder-Measure]] $\mu_{d,T}$, and let $\mu$ be a finite signed measure on $\mathbb R\times\mathbb T^d$ with $|\mu|$ vanishing outside $(0,T)\times\mathbb T^d$. Suppose that for every [[Cylinder-Test-Function]] $\varphi$ that vanishes on the time faces $t=0$ and $t=T$, $\varphi$ is $\mu$-integrable, $u\,\partial_t\varphi$ is $\mu_{d,T}$-integrable, and $\int\varphi\,d\mu=-\int u\,\partial_t\varphi\,d\mu_{d,T}$.

Then there are a measurable $v$, equal to $u$ almost everywhere for $\mu_{d,T}$, and finite signed measures $\nu_x$ on $\mathbb R$, for $x\in\mathbb T^d$, such that:
- for almost every $x$, for normalized Haar measure from [[Torus-Measure]], the section $v(\cdot,x)$ has bounded pointwise variation on $\mathbb R$, is right-continuous, continuous at $T$, constant on $(-\infty,0]$ and on $[T,\infty)$, has Stieltjes measure $\nu_x$, with $|\nu_x|$ vanishing outside $(0,T)$, is integrable on $(0,T)$, and $\nu_x$ is its distributional derivative on $(0,T)$ against every $C^1$ function with compact support in $(0,T)$, with the integrability of every pairing;
- for every Borel $A\subseteq\mathbb R$, the maps $x\mapsto\nu_x(A)$ and $x\mapsto|\nu_x|(A)$ are measurable, and the first is integrable;
- $\int|\nu_x|(\mathbb R)\,dx<\infty$;
- $\mu(A\times B)=\int_B\nu_x(A)\,dx$ for all measurable $A\subseteq\mathbb R$ and $B\subseteq\mathbb T^d$.

## Why it matters

It is the time half of the sectional description of anisotropic BV on the cylinder, needed when the time derivative is a measure rather than a function.

## Proof idea

The weak identity makes the torus marginal of $|\mu|$ absolutely continuous with respect to Haar measure, so $\mu$ disintegrates over the torus into measurable signed sections $\nu_x$ that reconstruct it on rectangles ([[Signed-Measure-Disintegration]]); reconstructing the variation on rectangles shows that almost every $|\nu_x|$ vanishes outside $(0,T)$. For one test $\psi$, testing against $\psi(t)g(x)$ with smooth periodic $g$ and Fubini give, for almost every $x$, $\int_0^T u(t,x)\psi'(t)\,dt=\int\nu_x(-\infty,t]\,\psi'(t)\,dt$; the sections of $u$ and of the cumulative primitives define a map into $L^1(0,T)$, a second countable space, so one null set serves all tests. Each such section is normalized by [[Interval-Distributional-BV-And-Normalized-Representative]], and the normalized representative is $v(t,x)=\nu_x(-\infty,t]+c(x)$ with $c(x)$ the average over $(0,T)$ of $u(\cdot,x)-\nu_x(-\infty,\cdot]$, which is jointly measurable. [[Absolutely-Continuous-Time-Derivative-Slicing]] is the absolutely continuous case. No disintegration or measurable selection is a premise.

## Fidelity

Evans–Gariepy (1992), §5.10.1, Theorem 1, p. 217, and §5.10.2, Lemma 1, pp. 219–220, and Theorem 2, p. 220. The joint normalization and the signed rectangle reconstruction are adapted targets, not the literal theorem of p. 220. All integral identities carry genuine integrability hypotheses or conclusions, and the measures must vanish in variation outside the open cylinder or interval. Not proved by BV-B2; proved on 10 December 2026 in `AnalysisBase.BoundedVariation.SectionalBridge`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SectionalBridge`

**Lean:** `AnalysisBase.BoundedVariation.temporal_sectional_reconstruction`, in `AnalysisBase.BoundedVariation.SectionalBridge`

```lean
AnalysisBase.BoundedVariation.temporal_sectional_reconstruction {d : ℕ} {T : ℝ} (hT : 0 < T)
  {u : ℝ × UnitAddTorus (Fin d) → ℝ} {μ : MeasureTheory.SignedMeasure (ℝ × UnitAddTorus (Fin d))}
  (hu : MeasureTheory.Integrable u (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
  (hμ : (MeasureTheory.VectorMeasure.variation μ) (Set.Ioo 0 T ×ˢ Set.univ)ᶜ = 0)
  (htime :
    ∀ (φ : AnalysisBase.Sobolev.Cylinder.C1PeriodicTest d),
      φ.InteriorTime T →
        MeasureTheory.VectorMeasure.Integrable μ φ.toCylinder ∧
          MeasureTheory.Integrable (fun z => u z * φ.timeDeriv z)
              (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) ∧
            ∫ᵛ (z : ℝ × UnitAddTorus (Fin d)), φ.toCylinder z ∂•μ =
              -∫ (z : ℝ × UnitAddTorus (Fin d)),
                  u z * φ.timeDeriv z ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) :
  ∃ v ν,
    Measurable v ∧
      v =ᵐ[AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T] u ∧
        (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
            ∃ (hv : BoundedVariationOn (fun t => v (t, x)) Set.univ),
              (∀ (t : ℝ), ContinuousWithinAt (fun s => v (s, x)) (Set.Ici t) t) ∧
                ContinuousAt (fun t => v (t, x)) T ∧
                  (∀ t ≤ 0, v (t, x) = v (0, x)) ∧
                    (∀ (t : ℝ), T ≤ t → v (t, x) = v (T, x)) ∧
                      ν x = hv.vectorMeasure ∧
                        (MeasureTheory.VectorMeasure.variation (ν x)) (Set.Ioo 0 T)ᶜ = 0 ∧
                          MeasureTheory.Integrable (fun t => v (t, x))
                              (MeasureTheory.volume.restrict (Set.Ioo 0 T)) ∧
                            ∀ (ψ : ℝ → ℝ),
                              ContDiff ℝ 1 ψ →
                                HasCompactSupport ψ →
                                  tsupport ψ ⊆ Set.Ioo 0 T →
                                    MeasureTheory.VectorMeasure.Integrable (ν x) ψ ∧
                                      MeasureTheory.Integrable (fun t => v (t, x) * deriv ψ t)
                                          (MeasureTheory.volume.restrict (Set.Ioo 0 T)) ∧
                                        ∫ᵛ (t : ℝ), ψ t ∂•ν x =
                                          -∫ (t : ℝ) in Set.Ioo 0 T, v (t, x) * deriv ψ t) ∧
          (∀ (A : Set ℝ),
              MeasurableSet A →
                (Measurable fun x => (ν x) A) ∧
                  MeasureTheory.Integrable (fun x => (ν x) A)
                      (AnalysisBase.Domains.torusMeasure d) ∧
                    Measurable fun x => (MeasureTheory.VectorMeasure.variation (ν x)) A) ∧
            ∫⁻ (x : UnitAddTorus (Fin d)),
                  (MeasureTheory.VectorMeasure.variation (ν x))
                    Set.univ ∂AnalysisBase.Domains.torusMeasure d <
                ⊤ ∧
              ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
                MeasurableSet A →
                  MeasurableSet B →
                    μ (A ×ˢ B) =
                      ∫ (x : UnitAddTorus (Fin d)) in B,
                        (ν x) A ∂AnalysisBase.Domains.torusMeasure d
```

**Proof record:** [[Temporal-Sectional-Derivative-Reconstruction.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Test-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
