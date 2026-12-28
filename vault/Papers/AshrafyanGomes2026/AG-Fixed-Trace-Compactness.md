---
type: "theorem"
title: "Compactness with a fixed trace (Claim in Section 4.4)"
summary: "On a bounded Lipschitz domain, a sequence in $W^{1,1}$ with one trace and bounded $\\|Du_n\\|_{L^1}+|TD^2u_n|(\\Omega)$ has a subsequence converging in $W^{1,1}$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.fixedTrace_compactness"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open and bounded, with a [[AG-Lipschitz-Boundary|Lipschitz boundary]]. Let $u_n\in$ [[AG-W11|$W^{1,1}(\Omega)$]] have the same trace, in the sense that $u_n-u_m\in$ [[AG-W110|$W^{1,1}_0(\Omega)$]] for all $n,m$. Suppose that $|TD^2u_n|(\Omega)\le M<\infty$ for all $n$ ([[AG-TD2-Variation]]), and that each $u_n$ has a [[AG-Weak-Gradient|weak gradient]] $g_n$ with $\int_\Omega|g_n|\le C$. Then a subsequence of $(u_n)$ [[AG-W11-Convergence|converges in $W^{1,1}(\Omega)$]].

## Why it matters

It is the compactness step of Proposition 4.4 ([[AG-Coercivity]]) and Proposition 5.2 ([[AG-Relaxed-Compactness]]), which the revision of 21 December 2026 states once as a claim and cites in both proofs.

## Proof idea

As in the paper: by [[AG-BD-Norm-Identity]] the fields $D^\perp u_n$ are bounded in $BD(\Omega)$; the compact embedding of $BD(\Omega)$ in $L^1$, from the library, gives a subsequence along which $Du_n$ converges in $L^1$; and Poincaré's inequality for $u_n-u_m\in W^{1,1}_0(\Omega)$ makes it Cauchy in $W^{1,1}(\Omega)$. The formalization had proved this step before the revision, for both propositions.

## Fidelity

The claim `cl:fixed_trace_compactness`, lines 954–962 of the revision of 21 December 2026.

- **One bound or two.** The paper bounds $\sup_n(\|Du_n\|_{L^1}+|TD^2u_n|(\Omega))$; the Lean bounds the two terms separately, by $C$ and $M$, which is the same condition.
- **"$TD^2u_n\in\mathcal M(\Omega;\mathbb{R}^2)$"** is read as $|TD^2u_n|(\Omega)<\infty$, equivalent by the Riesz reading of [[AG-Energy-Reading]].
- **Same trace** is $u_n-u_m\in W^{1,1}_0(\Omega)$, the closure of $C_c^\infty$, which is the kernel of the trace on a Lipschitz domain (revision, Section 2).
- **"Domain".** Connectedness is not assumed; the proof does not use it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.fixedTrace_compactness`, in `Papers.AshrafyanGomes2026.TraceCompactness`

```lean
CrowdCollision.fixedTrace_compactness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hL : CrowdCollision.HasLipschitzBoundary Ω) {us : ℕ → ℝ × ℝ → ℝ}
  (hu : ∀ (n : ℕ), CrowdCollision.MemW11 Ω (us n))
  (htr : ∀ (n m : ℕ), CrowdCollision.MemW110 Ω fun p => us n p - us m p) {M : ENNReal} (hM : M < ⊤)
  (hT : ∀ (n : ℕ), CrowdCollision.TD2Variation Ω (us n) ≤ M) {C : ℝ}
  (hg :
    ∀ (n : ℕ),
      ∃ g₁ g₂,
        MeasureTheory.IntegrableOn g₁ Ω MeasureTheory.volume ∧
          MeasureTheory.IntegrableOn g₂ Ω MeasureTheory.volume ∧
            CrowdCollision.HasWeakGrad Ω (us n) g₁ g₂ ∧
              ∫ (p : ℝ × ℝ) in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ C) :
  ∃ φ, StrictMono φ ∧ ∃ u, CrowdCollision.TendstoW11 Ω (fun n => us (φ n)) u
```

**Proof record:** [[AG-Fixed-Trace-Compactness.proof]]

## Lean dependencies

- [[AG-Lipschitz-Boundary]]
- [[AG-TD2-Variation]]
- [[AG-W11]]
- [[AG-W11-Convergence]]
- [[AG-W110]]
- [[AG-Weak-Gradient]]
<!-- generated:end -->
