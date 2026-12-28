---
type: "theorem"
title: "Smooth cutoffs with scaled derivative bounds"
summary: "In a finite-dimensional real normed space, for 0 < r_in < r_out and k ∈ ℕ there is M such that every ball B(x₀, r_in r) has a smooth cutoff with values in [0, 1], equal to 1 on it and 0 outside B(x₀, r_out r), whose derivatives of order j ≤ k are bounded by M r^{-j}, uniformly in x₀ and r > 0."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Holder.exists_contDiff_cutoff_bounds"]
challenge: "Challenges.AnalysisBase.Holder.ScaledCutoff"
sources: ["GilTru"]
authored_by: ["claude", "antigravity"]
---

## Statement

Let $E$ be a finite-dimensional real normed space that admits smooth bump functions, let
$0 < r_{\mathrm{in}} < r_{\mathrm{out}}$ and $k \in \mathbb{N}$. Then there is $M \ge 0$ such
that for every $x_0 \in E$ and every $r > 0$ there is a function $\varphi : E \to \mathbb{R}$ with

1. $\varphi$ of class $C^\infty$;
2. $0 \le \varphi(x) \le 1$ for all $x$;
3. $\varphi(x) = 1$ whenever $\|x - x_0\| \le r_{\mathrm{in}} r$;
4. $\varphi(x) = 0$ whenever $\|x - x_0\| \ge r_{\mathrm{out}} r$;
5. $\|D^j\varphi(x)\| \le M r^{-j}$ for all $j \le k$ and all $x$, where $D^j\varphi(x)$ is the
   $j$-th Fréchet derivative, a $j$-linear map, with its operator norm.

## Why it matters

Localization arguments, such as the passage from constant to variable coefficients in the
Schauder estimates, multiply a solution by cutoffs on balls of a small radius $r$ and need the
derivatives of the cutoff to cost exactly the powers $r^{-j}$, with a constant that does not depend
on where the ball is or how small it is. This lemma supplies that family once and for all.

## Proof idea

Fix one smooth bump $\psi$ centred at $0$, equal to $1$ on the closed ball of radius
$r_{\mathrm{in}}$ and supported in the closed ball of radius $r_{\mathrm{out}}$, with values in
$[0, 1]$ (Mathlib's bump functions). It has compact support, so its derivatives of order at most
$k$ are bounded; let $M$ be the largest of those bounds. Put
$\varphi(x) = \psi((x - x_0)/r)$. Translation does not change derivative norms, and the chain rule
for the dilation by $r^{-1}$ multiplies the $j$-th derivative by $r^{-j}$.

## Fidelity

1. Proposal `docs/proposals/PARABOLIC-SCHAUDER-VARIABLE-COEFFICIENTS.md`, item 17, proved in
   `AnalysisBase.Holder.ParabolicSmoothMul`. The proposal names no source beyond the Mathlib bump
   construction; cutoffs of this kind are standard in Gilbarg and Trudinger (for example in the
   interior Schauder estimates of Chapter 6), but no copy of the book is in `literature/`, so no
   passage was checked. This is a project lemma.
2. Generality: any finite-dimensional real normed space with smooth bumps (every such space has
   them, Mathlib supplies the instance), rather than $\mathbb{R}^n$; the smoothness is
   $C^\infty$ in the sense of Mathlib's ContDiff at order $\infty$.
3. The ball where $\varphi = 1$ is closed ($\|x - x_0\| \le r_{\mathrm{in}} r$), and $\varphi$
   vanishes on the complement of the open ball of radius $r_{\mathrm{out}} r$; these are the
   bump's own conventions.
4. Vacuity check: the hypotheses $0 < r_{\mathrm{in}} < r_{\mathrm{out}}$ are satisfiable and the
   conclusion is not trivial: it asserts a smooth function that equals $1$ on one ball and $0$
   outside a larger one, with quantitative derivative bounds. The constant $M$ is chosen before
   $x_0$ and $r$, which is the content of the uniformity. $D^j$ is the derivative of a smooth
   function, so no junk value of the derivative enters.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Holder.ScaledCutoff`

**Lean:** `AnalysisBase.Holder.exists_contDiff_cutoff_bounds`, in `AnalysisBase.Holder.ParabolicSmoothMul`

```lean
AnalysisBase.Holder.exists_contDiff_cutoff_bounds.{u_1} (E : Type u_1) [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E] {rIn rOut : ℝ} (hrIn : 0 < rIn)
  (hlt : rIn < rOut) (k : ℕ) :
  ∃ M,
    0 ≤ M ∧
      ∀ (x₀ : E) {r : ℝ},
        0 < r →
          ∃ φ,
            ContDiff ℝ (↑⊤) φ ∧
              (∀ (x : E), 0 ≤ φ x ∧ φ x ≤ 1) ∧
                (∀ (x : E), ‖x - x₀‖ ≤ rIn * r → φ x = 1) ∧
                  (∀ (x : E), rOut * r ≤ ‖x - x₀‖ → φ x = 0) ∧
                    ∀ j ≤ k, ∀ (x : E), ‖iteratedFDeriv ℝ j φ x‖ ≤ M * r⁻¹ ^ j
```

**Proof record:** [[Smooth-Cutoff-Scaled-Bounds.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
