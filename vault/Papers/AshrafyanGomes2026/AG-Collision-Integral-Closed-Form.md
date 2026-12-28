---
type: "theorem"
title: "Closed form of the collision integral (Proposition 3.2)"
summary: "For a symmetric $2\\times2$ matrix the collision integral depends only on the eigenvalues, with an explicit formula in the three sign cases."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.collisionIntegral_closedForm"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $A$ be a real symmetric $2\times2$ matrix and $I(A)$ its [[AG-Collision-Integral|collision integral]].
- **Dependence on the eigenvalues.** If $B$ is another real symmetric $2\times2$ matrix with the same characteristic polynomial as $A$, then $I(A)=I(B)$.
- **The closed form.** Let $\lambda_2\le\lambda_1$ be real with characteristic polynomial of $A$ equal to $(X-\lambda_1)(X-\lambda_2)$. Then $I(A)=0$ if $\lambda_2\ge0$; $I(A)=-\pi(\lambda_1+\lambda_2)$ if $\lambda_1\le0$; and if $\lambda_2< 0< \lambda_1$,
$$I(A)=2\sqrt{-\lambda_1\lambda_2}-(\lambda_1+\lambda_2)\arccos\frac{\lambda_1+\lambda_2}{\lambda_1-\lambda_2}.$$

## Why it matters

It gives the local collision intensity as a function of the eigenvalues of the velocity gradient (Saffman–Turner), and it is the source of the identity $I(A[\psi])=|TD^2\psi|$ in [[AG-Dense-Energy-Density]].

## Proof idea

The paper diagonalizes $A=Q^\top\Lambda Q$ and integrates $(\lambda_1\cos^2\theta+\lambda_2\sin^2\theta)^-$. The Lean writes $e^\top Ae=c+d\cos(2\theta-\varphi)$ with $c=\operatorname{tr}A/2$, $d=\sqrt{c^2-\det A}$, the same rotation seen as a phase $\varphi$, and then treats the same three cases: $c\ge d$ (nonnegative integrand, $I=0$), $c\le-d$ ($I=-2\pi c$) and $|c|<d$, where the negative part lives on an arc, which gives $2\sqrt{d^2-c^2}-2c\arccos(c/d)$. The dependence on the eigenvalues only is the same computation, since $c$ and $d$ are functions of the characteristic polynomial.

## Fidelity

Proposition 3.2, `prop:collision_integral` (l. 510–577).

- **Eigenvalues as roots.** The paper labels the eigenvalues of $A$ with $\lambda_1\ge\lambda_2$. The Lean states the cases with $\lambda_1,\lambda_2$ the roots of the characteristic polynomial of $A$ ($\operatorname{charpoly}A=(X-\lambda_1)(X-\lambda_2)$), which for a symmetric matrix says the same. The ordering $\lambda_2\le\lambda_1$ is a hypothesis in the first two cases; in the third it follows from the signs.
- **Dependence on $(\lambda_1,\lambda_2)$** is stated as equality of the integrals for equal characteristic polynomials.
- **Hypotheses.** Symmetry is assumed as in the paper. No difference otherwise. This difference in presentation is not listed in CONVENTIONS or FINDINGS.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.collisionIntegral_closedForm`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.collisionIntegral_closedForm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
  (∀ (B : Matrix (Fin 2) (Fin 2) ℝ),
      B.IsSymm →
        A.charpoly = B.charpoly →
          CrowdCollision.collisionIntegral A = CrowdCollision.collisionIntegral B) ∧
    ∀ (l₁ l₂ : ℝ),
      l₂ ≤ l₁ →
        A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) →
          (0 ≤ l₂ → CrowdCollision.collisionIntegral A = 0) ∧
            (l₁ ≤ 0 → CrowdCollision.collisionIntegral A = -Real.pi * (l₁ + l₂)) ∧
              (l₂ < 0 →
                0 < l₁ →
                  CrowdCollision.collisionIntegral A =
                    2 * √(-(l₁ * l₂)) - (l₁ + l₂) * Real.arccos ((l₁ + l₂) / (l₁ - l₂)))
```

**Proof record:** [[AG-Collision-Integral-Closed-Form.proof]]

## Lean dependencies

- [[AG-Collision-Integral]]
<!-- generated:end -->
