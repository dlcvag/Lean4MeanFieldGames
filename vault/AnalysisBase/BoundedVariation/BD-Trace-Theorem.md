---
type: "theorem"
title: "Trace and Gauss--Green formula for BD"
summary: "On a bounded Lipschitz domain there is a trace from BD onto L1 of the boundary, bounded, equal to boundary values of fields continuous on the closure, satisfying the Gauss--Green formula and continuous for strict convergence."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bd_trace_theorem"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationLipschitz"
task: "BD-TRACE"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary, in the sense of [[Lipschitz-Boundary]], with outer unit normal $\nu$ in the sense of [[Outer-Unit-Normal]] and surface measure $\mathcal H^n$ on $\partial\Omega$ as in [[Boundary-Trace-Definitions]]. There is a map $\gamma$ from fields to fields with the following properties, for fields of bounded deformation in the sense of [[Bounded-Deformation]].

1. For $u\in BD(\Omega)$, $\gamma u\in L^1(\partial\Omega,\mathcal H^n;\mathbb R^{n+1})$, and there is $C\ge0$ with $\lVert\gamma u\rVert_{L^1(\partial\Omega)}\le C\bigl(\lVert u\rVert_{L^1(\Omega)}+\lvert\varepsilon(u)\rvert(\Omega)\bigr)$ for every such $u$.
2. Every $g\in L^1(\partial\Omega,\mathcal H^n;\mathbb R^{n+1})$ is $\gamma u$, $\mathcal H^n$-almost everywhere, for some $u\in BD(\Omega)$.
3. If $u\in BD(\Omega)$ is continuous on $\overline\Omega$, then $\gamma u=u$ $\mathcal H^n$-almost everywhere on $\partial\Omega$.
4. If $(\varepsilon_{ij})$ is the symmetric gradient of $u$ on $\Omega$, in the sense of [[BD-Derivative]], then for every compactly supported $C^1$ function $\varphi$ on $\mathbb R^{n+1}$ and all $i,j$,
$$
\int_\Omega\frac{u_i\,\partial_j\varphi+u_j\,\partial_i\varphi}{2}\,dx+\int\varphi\,d\varepsilon_{ij}=\int_{\partial\Omega}\varphi\,\frac{(\gamma u)_i\nu_j+(\gamma u)_j\nu_i}{2}\,d\mathcal H^n.
$$
5. If $u_k,v\in BD(\Omega)$, $\lVert u_k-v\rVert_{L^1(\Omega)}\to0$ and $\lvert\varepsilon(u_k)\rvert(\Omega)\to\lvert\varepsilon(v)\rvert(\Omega)$, then $\lVert\gamma u_k-\gamma v\rVert_{L^1(\partial\Omega)}\to0$.

Here $\mathbb R^{n+1}$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

Boundary conditions for plasticity problems in BD are imposed through this trace, and the Gauss--Green formula is how the boundary term enters the relaxed Hencky functional.

## Proof idea

The proof follows Temam and Strang (pp. 10--12) with Lipschitz charts. By [[BD-Derivative-Representation]] the strain is a symmetric family of finite measures $\varepsilon_{ij}(u)$. In one chart, above the graph of a Lipschitz $a$, and for a direction $\alpha$ transversal to the graph, $f=\alpha\cdot u$ has $\partial_\alpha f=\alpha^T\varepsilon(u)\alpha$, a finite measure. Slice averages of $f$ near the graph are Cauchy in $L^1$, with the estimate (1.18), so they have a limit, which is the trace of $f$; it satisfies the bound (1.19) and Green's formula (1.12) (Lemma 1.1, `TraceDataDir.exists_trace`, `TraceDataDir.green`). Vertical slices converge to the same limit for every transversal $\alpha$, so the traces of $\alpha\cdot u$ are linear in $\alpha$ and come from one vector trace; the directions $e_N$ and $e_N+\rho e_i$ recover every component, and Green's formula (1.6) holds in the chart (`exists_green_chart_boundary`). A product rule for the strain of $\chi u$ and a partition of unity subordinate to a finite chart cover of $\partial\Omega$ glue the charts into `bdTrace`, with properties 1, 3 and 4, the bound (1.15) and linearity; property 4 extends from smooth to $C^1$ tests by mollification, and holds for every outer unit normal since such normals agree $\sigma$-a.e. with the charts' (`bdTrace_theorem_partial`). Surjectivity, property 2, is Gagliardo's construction, as on p. 12: approximate $g$ in $L^1(\partial\Omega)$ by $C^1$ fields with summable differences, extend each difference into a boundary layer whose thickness makes the BD norms summable, and sum (`bdTrace_surjective`). Continuity for strict convergence, property 5, localizes the bound: a cutoff equal to $1$ near $\partial\Omega$ does not change the trace, so $\|\gamma w\|\le C(K_\delta\|w\|_{L^1}+|\varepsilon(w)|(\Omega\cap\partial\Omega_\delta))$, and strict convergence with lower semicontinuity on $\Omega$ away from the strip makes $\limsup_k|\varepsilon(u_k)|$ of the strip as small as $|\varepsilon(v)|$ of a slightly larger one (`bdTrace_tendsto_of_strict`). Uniqueness of $\gamma u$ follows from property 4.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Theorem 1.1, p. 10, for $\Omega$ bounded with $C^1$ boundary: a unique continuous linear $\gamma_0$ from $BD(\Omega)$ onto $L^1(\Gamma)^N$, with $\gamma_0(u)=u|_\Gamma$ for $u\in BD(\Omega)\cap C^0(\overline\Omega)^N$ (1.5), and the Green formula (1.6), $\int_\Omega(u_j\partial_i\phi+u_i\partial_j\phi)\,dx+2\int_\Omega\phi\,\varepsilon_{ij}(u)=\int_\Gamma\phi(\gamma_0(u_i)\nu_j+\gamma_0(u_j)\nu_i)\,d\Gamma$ for $\phi\in C^1(\overline\Omega)$, which is twice property 4, the sign of the measure term matching [[BD-Derivative]]. Continuity in the BD norm is (1.15). Surjectivity, property 2, is shown on p. 12 from Gagliardo's trace theorem for $W^{1,1}$, which BD contains. Continuity for strict convergence, property 5, is not in the paper; it is due to Anzellotti and Giaquinta (1980), not in `literature/`. The statement here assumes a Lipschitz boundary, weaker than $C^1$, and does not assert uniqueness, which follows from property 4 as the Proof idea says. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The dimension is written $n+1$ because [[Lipschitz-Boundary]] is stated in that form. The statement is in every dimension. The plane, $n=1$, is the case that matters most for the project. The Gauss--Green formula is the symmetrised one, which is the form valid for BD: the unsymmetrised $\int_\Omega u_i\partial_j\varphi+\int\varphi\,dD_ju_i$ would need the full gradient measure, which a BD field need not have. Property 3 is (1.5) for $BD(\Omega)\cap C(\overline\Omega)^N$; properties 2 and 3 follow the owner's ruling R23 (10 December 2026), which replaced an earlier form with globally $C^1$ fields and no surjectivity. Fields are ambient functions, so continuity on $\overline\Omega$ is `ContinuousOn u (closure Ω)`. The existence of $\nu$ is a hypothesis, discharged by [[Lipschitz-Outer-Normal-Existence]], which is proved, so the statement isn't vacuous. The proof departs from the paper's method in four places, each approved by the owner on 11 December 2026: the trace in a chart is the limit of slices averaged over a layer $t\in[\delta/2,\delta]$ with a smooth kernel, not of slices at almost every height; a general transversal direction $\alpha$ is reduced to the normal one by a volume-preserving shear; the vertical slices of the paper are identified with the slices along $\alpha$ by testing against the primitive along $\alpha$ of the slice kernel, with continuity of translation in $L^1$; and property 5, which the paper does not prove, follows an argument of Anzellotti--Giaquinta type, the bound (1.19) localized to a boundary strip, linearity, and lower semicontinuity of the strain away from the strip. The traces, the estimates and the Green formula are the paper's. Gagliardo's theorem, which the paper cites, is proved here by his layer construction applied to $C^1$ fields directly, without the space $W^{1,1}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationLipschitz`

**Lean:** `AnalysisBase.BoundedVariation.bd_trace_theorem`, in `AnalysisBase.BoundedVariation.DeformationLipschitz`

```lean
AnalysisBase.BoundedVariation.bd_trace_theorem {n : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hL : AnalysisBase.Domains.HasLipschitzBoundary Ω)
  {ν : AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1)}
  (hν : AnalysisBase.Domains.IsOuterUnitNormal Ω ν) :
  ∃ γ,
    (∀ (u : AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1)),
        AnalysisBase.BoundedVariation.MemBD Ω u →
          MeasureTheory.Integrable (γ u) (AnalysisBase.Sobolev.boundaryMeasure Ω)) ∧
      (∃ C,
          ∀ (u : AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1)),
            AnalysisBase.BoundedVariation.MemBD Ω u →
              MeasureTheory.eLpNorm (γ u) 1 (AnalysisBase.Sobolev.boundaryMeasure Ω) ≤
                ↑C * AnalysisBase.BoundedVariation.bdNorm Ω u) ∧
        (∀ (g : AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1)),
            MeasureTheory.Integrable g (AnalysisBase.Sobolev.boundaryMeasure Ω) →
              ∃ u,
                AnalysisBase.BoundedVariation.MemBD Ω u ∧
                  γ u =ᵐ[AnalysisBase.Sobolev.boundaryMeasure Ω] g) ∧
          (∀
              (u :
                AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1)),
              AnalysisBase.BoundedVariation.MemBD Ω u →
                ContinuousOn u (closure Ω) → γ u =ᵐ[AnalysisBase.Sobolev.boundaryMeasure Ω] u) ∧
            (∀
                (u :
                  AnalysisBase.BoundedVariation.E (n + 1) → AnalysisBase.BoundedVariation.E (n + 1))
                (ε :
                  Fin (n + 1) →
                    Fin (n + 1) →
                      MeasureTheory.SignedMeasure (AnalysisBase.BoundedVariation.E (n + 1))),
                AnalysisBase.BoundedVariation.HasBDDerivative Ω u ε →
                  ∀ (φ : AnalysisBase.BoundedVariation.E (n + 1) → ℝ),
                    ContDiff ℝ 1 φ →
                      HasCompactSupport φ →
                        ∀ (i j : Fin (n + 1)),
                          (∫ (x : AnalysisBase.BoundedVariation.E (n + 1)) in Ω,
                                ((u x).ofLp i * AnalysisBase.BoundedVariation.coordDeriv φ j x +
                                    (u x).ofLp j * AnalysisBase.BoundedVariation.coordDeriv φ i x) /
                                  2) +
                              ∫ᵛ (x : AnalysisBase.BoundedVariation.E (n + 1)), φ x ∂•ε i j =
                            ∫ (x : AnalysisBase.Domains.Ambient (n + 1)),
                              φ x *
                                (((γ u x).ofLp i * (ν x).ofLp j + (γ u x).ofLp j * (ν x).ofLp i) /
                                  2) ∂AnalysisBase.Sobolev.boundaryMeasure Ω) ∧
              ∀
                (u :
                  ℕ →
                    AnalysisBase.BoundedVariation.E (n + 1) →
                      AnalysisBase.BoundedVariation.E (n + 1))
                (v :
                  AnalysisBase.BoundedVariation.E (n + 1) →
                    AnalysisBase.BoundedVariation.E (n + 1)),
                (∀ (k : ℕ), AnalysisBase.BoundedVariation.MemBD Ω (u k)) →
                  AnalysisBase.BoundedVariation.MemBD Ω v →
                    Filter.Tendsto
                        (fun k =>
                          MeasureTheory.eLpNorm (u k - v) 1 (MeasureTheory.volume.restrict Ω))
                        Filter.atTop (nhds 0) →
                      Filter.Tendsto
                          (fun k => AnalysisBase.BoundedVariation.deformationVariation Ω (u k))
                          Filter.atTop
                          (nhds (AnalysisBase.BoundedVariation.deformationVariation Ω v)) →
                        Filter.Tendsto
                          (fun k =>
                            MeasureTheory.eLpNorm (γ (u k) - γ v) 1
                              (AnalysisBase.Sobolev.boundaryMeasure Ω))
                          Filter.atTop (nhds 0)
```

**Proof record:** [[BD-Trace-Theorem.proof]]

## Lean dependencies

- [[BD-Derivative]]
- [[Boundary-Trace-Definitions]]
- [[Bounded-Deformation]]
- [[Bounded-Variation]]
- [[Lipschitz-Boundary]]
- [[Outer-Unit-Normal]]
<!-- generated:end -->
