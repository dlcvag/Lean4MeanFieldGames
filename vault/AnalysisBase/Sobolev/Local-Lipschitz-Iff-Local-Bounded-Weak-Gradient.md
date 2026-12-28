---
type: "theorem"
title: "Local Lipschitz continuity is equivalent to a locally essentially bounded weak gradient"
summary: "On an open set $U \\subseteq \\mathbb{R}^n$, a function has a locally Lipschitz representative on $U$ if and only if it belongs to $W^{1,\\infty}_{\\mathrm{loc}}(U)$."
tags: ["analysis", "sobolev-spaces", "weak-derivative", "lipschitz"]
aliases: []
lean: ["AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzWeak"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$, let $U \subseteq \mathbb{R}^n$ be an open set, and let $u : \mathbb{R}^n \to \mathbb{R}$. Then there exists a function $v : \mathbb{R}^n \to \mathbb{R}$ that is locally Lipschitz on $U$ and satisfies $u = v$ almost everywhere on $U$ if and only if $u$ is locally integrable on $U$ and there exists $g : \mathbb{R}^n \to \mathbb{R}^n$ such that:

1. $g$ is locally integrable on $U$;
2. for every compact set $K \subseteq U$, there exists $L \ge 0$ such that $\Vert g(x) \Vert_2 \le L$ for almost every $x \in K$;
3. for every $i \in \{1, \dots, n\}$ and every compactly supported $\varphi \in C^1(\mathbb{R}^n)$ with $\operatorname{supp}(\varphi) \subseteq U$,
   $$
   \int_{\mathbb{R}^n} u(x) \, \partial_i \varphi(x) \, dx = -\int_{\mathbb{R}^n} g_i(x) \, \varphi(x) \, dx.
   $$

## Why it matters

This characterizes $W^{1,\infty}_{\mathrm{loc}}(U)$ as the space of locally Lipschitz functions on any open domain $U \subseteq \mathbb{R}^n$, without requiring global bounds or boundary regularity of $U$.

## Proof idea

For the forward direction, localize a locally Lipschitz representative $v$ on compact subsets $K \subseteq U$ by extending it to a globally Lipschitz function (via McShane–Whitney extension) and applying `lipschitz_weak_gradient`. For the reverse direction, mollify $u$ on compactly contained open balls in $U$, obtain local uniform convergence of the mollifications to Lipschitz functions on each ball, and patch the local representatives together on $U$.

## Fidelity

This is Evans and Gariepy (2015), §4.2.3, Theorem 4.5, printed pp. 155–156, and Evans (2010), §5.8.2, Remark after Theorem 4, printed p. 295. The Lean statement uses `LocallyLipschitzOn U v` and spells out $g \in L^\infty_{\mathrm{loc}}(U; \mathbb{R}^n)$ as local integrability on $U$ plus an essential bound on every compact $K \subseteq U$, with test functions $\varphi \in C_c^1(\mathbb{R}^n)$ satisfying `tsupport φ ⊆ U`.

Vacuity check: because `tsupport φ ⊆ U` is compact and `u`, `g` are `LocallyIntegrableOn` $U$, both integrands `u * ∂_i φ` and `g_i * φ` vanish outside a compact subset of $U$ and are integrable on $\mathbb{R}^n$; `ContDiff ℝ 1 φ` ensures `fderiv ℝ φ` is the genuine derivative.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzWeak`

**Lean:** `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient`, in `AnalysisBase.Sobolev.LipschitzWeak`

```lean
AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient {n : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
  (∃ v, LocallyLipschitzOn U v ∧ u =ᵐ[MeasureTheory.volume.restrict U] v) ↔
    MeasureTheory.LocallyIntegrableOn u U MeasureTheory.volume ∧
      ∃ g,
        MeasureTheory.LocallyIntegrableOn g U MeasureTheory.volume ∧
          (∀ K ⊆ U,
              IsCompact K →
                ∃ L,
                  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict K, ‖g x‖ ≤ ↑L) ∧
            ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
              ContDiff ℝ 1 φ →
                HasCompactSupport φ →
                  tsupport φ ⊆ U →
                    ∫ (x : EuclideanSpace ℝ (Fin n)),
                        u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
                      -∫ (x : EuclideanSpace ℝ (Fin n)), (g x).ofLp i * φ x
```

**Proof record:** [[Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
