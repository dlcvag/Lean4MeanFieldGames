---
type: "theorem"
title: "Compactness after normalization (Proposition 5.2)"
summary: "A sequence in $\\mathcal B$ with bounded $|TD^2\\psi_n|(\\Omega)$, normalized by $P_0$, has a subsequence converging in $W^{1,1}$ with weakly-* convergent $TD^2$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.relaxed_compactness"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $(\Omega,\psi_b)$ satisfy the [[AG-Dense-Assumptions|dense assumptions]]. Let $\psi_n\in$ [[AG-Class-B|$\mathcal B$]] with $\sup_n|TD^2\psi_n|(\Omega)<\infty$ ([[AG-TD2-Variation]]), and let $\hat\psi_n=\psi_n-P_0\psi_n$ ([[AG-Kernel-Projection]]). Then for every $n$: $\hat\psi_n\in\mathcal B$, $TD^2\hat\psi_n=TD^2\psi_n$ (equal pairings with every [[AG-Test-Function|test field]]) and $\mathcal J[\hat\psi_n]=\mathcal J[\psi_n]$. Moreover there are a strictly increasing $\varphi:\mathbb{N}\to\mathbb{N}$ and $\psi\in\mathcal B$ with $P_0\psi=0$ such that $\hat\psi_{\varphi(n)}\to\psi$ in $W^{1,1}(\Omega)$ ([[AG-W11-Convergence]]) and $TD^2\psi_{\varphi(n)}\stackrel{*}{\rightharpoonup}TD^2\psi$ ([[AG-TD2-Weak-Star]]).

The equality $TD^2\widehat\psi_n=TD^2\psi_n$ means equality of every [[AG-TD2-Pairing|pairing]] with a pair of test functions.

## Why it matters

It is the compactness behind [[AG-Relaxed-Sublevels]] and the direct method of [[AG-Relaxed-Existence]]; the normalization is that of [[AG-Normalization-Invariance]].

## Proof idea

Normalization invariance on a disk ([[AG-Normalization-Invariance]], and trivially off disks) gives the first part. By [[AG-Coercivity]] the normalized $\hat\psi_n$ are bounded in $W^{1,1}(\Omega)$, and the compact embedding of $BD$ into $L^1$ gives a subsequence converging in $L^1$ and, with the bounded variation of the gradient through $D^\perp\hat\psi_n$, in $W^{1,1}$; [[AG-Relaxed-Closedness]] gives the limit in $\mathcal B$ and the weak-* convergence.

## Fidelity

Proposition 5.2, `prop:relaxed_dense_compactness`, lines 1248–1308, with equation `eq:relaxed_normalization_invariance`.

- **Weak-* convergence.** The statement is on the original $\psi_{\varphi(n)}$; since $TD^2\hat\psi_n=TD^2\psi_n$ this is the same as on $\hat\psi_n$.
- **Off disks.** $P_0=0$ by definition, so $\hat\psi_n=\psi_n$.
- **Norm and weak-*.** As in [[AG-W11-Convergence]] and [[AG-TD2-Weak-Star]].
- **Dependence.** Depends on [[AG-Coercivity]] and so on the library's BD compact embedding, and on [[AG-Relaxed-Closedness]]. The compactness step is shared with [[AG-Coercivity]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.relaxed_compactness`, in `Papers.AshrafyanGomes2026.RelaxedCompactness`

```lean
CrowdCollision.relaxed_compactness {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ}
  (hA : CrowdCollision.DenseAssumptions Ω ψb) {ψs : ℕ → ℝ × ℝ → ℝ}
  (hψs : ∀ (n : ℕ), ψs n ∈ CrowdCollision.classB Ω ψb)
  (hbd : ∃ M < ⊤, ∀ (n : ℕ), CrowdCollision.TD2Variation Ω (ψs n) ≤ M) :
  (∀ (n : ℕ),
      (fun p => ψs n p - CrowdCollision.kernelProj Ω (ψs n) p) ∈ CrowdCollision.classB Ω ψb ∧
        (∀ (Φ₁ Φ₂ : ℝ × ℝ → ℝ),
            CrowdCollision.IsTestFn Ω Φ₁ →
              CrowdCollision.IsTestFn Ω Φ₂ →
                CrowdCollision.TD2Pairing Ω (fun p => ψs n p - CrowdCollision.kernelProj Ω (ψs n) p)
                    Φ₁ Φ₂ =
                  CrowdCollision.TD2Pairing Ω (ψs n) Φ₁ Φ₂) ∧
          (CrowdCollision.energyB Ω fun p => ψs n p - CrowdCollision.kernelProj Ω (ψs n) p) =
            CrowdCollision.energyB Ω (ψs n)) ∧
    ∃ φ,
      StrictMono φ ∧
        ∃ ψ ∈ CrowdCollision.classB Ω ψb,
          CrowdCollision.kernelProj Ω ψ = 0 ∧
            CrowdCollision.TendstoW11 Ω
                (fun n p => ψs (φ n) p - CrowdCollision.kernelProj Ω (ψs (φ n)) p) ψ ∧
              CrowdCollision.TD2WeakStar Ω (fun n => ψs (φ n)) ψ
```

**Proof record:** [[AG-Relaxed-Compactness.proof]]

## Lean dependencies

- [[AG-Class-B]]
- [[AG-Dense-Assumptions]]
- [[AG-Kernel-Projection]]
- [[AG-TD2-Pairing]]
- [[AG-TD2-Variation]]
- [[AG-TD2-Weak-Star]]
- [[AG-Test-Function]]
- [[AG-W11-Convergence]]
<!-- generated:end -->
