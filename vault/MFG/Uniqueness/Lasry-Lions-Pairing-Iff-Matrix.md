---
type: "theorem"
title: "Lasry-Lions pairing is nonnegative iff a symmetric matrix is positive semidefinite"
summary: "On an open convex set of (m, p), the Lasry-Lions pairing of a C2 Hamiltonian is nonnegative iff the matrix M_H is positive semidefinite at every point."
tags: ["mfg", "uniqueness", "monotonicity", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg"]
challenge: "Challenges.MFG.Uniqueness.LasryLionsMatrix"
task: "LASRY-LIONS-MONOTONICITY-MATRIX"
sources: []
authored_by: ["claude"]
---

## Statement

Fix $x$ and write $G(m,p)=H(x,p,m)$ for $(m,p)\in\mathbb R\times E$, where $E$ is a real normed space (in the application $E=\mathbb R^d$). Let $S\subseteq\mathbb R\times E$ be open and convex and $G$ of class $C^2$ on $S$. Then the Lasry-Lions pairing
$$\mathcal D(z_1,z_2)=-(G(z_1)-G(z_2))(m_1-m_2)+\bigl(m_1\,\partial_pG(z_1)-m_2\,\partial_pG(z_2)\bigr)(p_1-p_2),\qquad z_i=(m_i,p_i),$$
is nonnegative for all $z_1,z_2\in S$ if and only if, for every $z=(m,p)\in S$, $\mu\in\mathbb R$ and $\pi\in E$,
$$-\partial_mG(z)\,\mu^2+m\,\mu\,\partial_m\partial_pG(z)(\pi)+m\,\partial_{pp}^2G(z)(\pi,\pi)\ge0 .$$
This is the positive semidefiniteness at every point of $S$ of the symmetric $(d+1)\times(d+1)$ matrix
$$M_H=\begin{pmatrix}-\partial_mH&\tfrac m2\,\partial_mD_pH^{\top}\\ \tfrac m2\,\partial_mD_pH&m\,D^2_{pp}H\end{pmatrix}.$$

## Why it matters

It is the pointwise, checkable form of the Lasry-Lions monotonicity condition [[Lasry-Lions-Monotone-Condition]] of the uniqueness theorems for mean field games: the diagonal blocks are the two slices [[Lasry-Lions-Antitone-In-Density]] and [[Lasry-Lions-Momentum-Gradient-Monotone]], and the matrix adds the mixed term.

## Proof idea

The pairing is $\langle F(z_1)-F(z_2),z_1-z_2\rangle$ for $F(m,p)=(-G(m,p),\,m\,\partial_pG(m,p))$. By [[Monotone-Derivative-Criterion]] on the open convex $S$ it is nonnegative iff $\langle DF(z)\zeta,\zeta\rangle\ge0$. Writing $\zeta=\mu e_m+\pi$, the $\partial_mG\,\mu\,\mu$ term survives and the mixed first-order terms cancel, leaving the displayed form.

## Fidelity

The momentum derivative $D_pH$ is the Fréchet derivative `fderiv ℝ G z (0, ·)`, so $\langle m\,D_pH,\pi\rangle$ is `m * fderiv ℝ G z (0, π)`, with no separate gradient field. The set $S$ is not required to lie in $m>0$; the equivalence holds on any open convex set where $G$ is $C^2$, which is how the pointwise matrix condition is used. The matrix is stated through its quadratic form, which determines the symmetric matrix. A project lemma generalizing the case $d=2$ of a paper formalization to any dimension.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.LasryLionsMatrix`

**Lean:** `MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg`, in `MFG.Uniqueness.LasryLionsMatrix`

```lean
MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S : Set (ℝ × E)} (hSo : IsOpen S) (hSc : Convex ℝ S) {G : ℝ × E → ℝ}
  (hG : ContDiffOn ℝ 2 G S) :
  (∀ z₁ ∈ S,
      ∀ z₂ ∈ S,
        0 ≤
          -(G z₁ - G z₂) * (z₁.1 - z₂.1) +
            (z₁.1 * (fderiv ℝ G z₁) (0, z₁.2 - z₂.2) - z₂.1 * (fderiv ℝ G z₂) (0, z₁.2 - z₂.2))) ↔
    ∀ z ∈ S,
      ∀ (μ : ℝ) (π : E),
        0 ≤
          -(fderiv ℝ G z) (1, 0) * μ ^ 2 + z.1 * ((fderiv ℝ (fderiv ℝ G) z) (1, 0)) (0, π) * μ +
            z.1 * ((fderiv ℝ (fderiv ℝ G) z) (0, π)) (0, π)
```

**Proof record:** [[Lasry-Lions-Pairing-Iff-Matrix.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
