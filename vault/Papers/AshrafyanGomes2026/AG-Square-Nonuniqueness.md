---
type: "theorem"
title: "Non-uniqueness on the square (Proposition 6.3)"
summary: "With the lifting $xy$ on the unit square, every $\\psi_a=xy+a\\sin\\pi x\\sin\\pi y$, $0\\le a\\le\\pi^{-2}$, minimizes $J$ on $\\mathcal A$ and $\\mathcal J$ on $\\mathcal B$, both minima are $2/\\pi$, and distinct $a$ give distinct stream functions and intensities."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.squareFamily_nonuniqueness"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

On the [[AG-Unit-Square|open unit square]], with the lifting $\psi_b=xy$ and $\psi_a=xy+a\sin(\pi x)\sin(\pi y)$:
- **Minimality.** For $0\le a\le\pi^{-2}$, $\psi_a$ lies in [[AG-Class-A|$\mathcal A$]] and in [[AG-Class-B|$\mathcal B$]], $J[\psi_a]\le J[\chi]$ for every $\chi\in\mathcal A$ and $\mathcal J[\psi_a]\le\mathcal J[\chi]$ for every $\chi\in\mathcal B$, and $J[\psi_a]=\mathcal J[\psi_a]=2/\pi$ (here $J$ is the energy of [[AG-Class-A]]). So both minima are $2/\pi$, attained by every $\psi_a$.
- **Distinct.** For $a\neq b$ in $[0,\pi^{-2}]$ there are points of the square where $\psi_a\neq\psi_b$ and points where the local collision intensities ([[AG-Collision-Intensity]]) differ, $\mathcal C_a\neq\mathcal C_b$.

## Why it matters

They show that the minimizer of the collision energy on the square is not unique, and that equal-energy flows can have different peak collision intensities (the supremum is $\frac2\pi(1+a\pi^2)$); so the energy does not control the maximal intensity.

## Proof idea

Direct computation: $\partial_{xy}\psi_a=1+a\pi^2\cos\pi x\cos\pi y$ and $\psi_{xx}=-a\pi^2\sin\pi x\sin\pi y=\psi_{yy}$, so the second component vanishes; the first is positive when $a\pi^2\le1$ since $|\cos\pi x\cos\pi y|<1$ on the open square. The energy is $\pi^{-1}\int_{(0,1)^2}(2+2a\pi^2\cos\pi x\cos\pi y)=2/\pi$, since $\int_0^1\cos\pi x\,dx=0$. The supremum is approached at the corner $(0,0)$ and is not attained. Minimality is the paper's: Proposition 5.8 ([[AG-Dense-Duality]]) with $Z=(1,0)$; the interior equation is trivial, $Z\cdot TD^2\psi_a=|TD^2\psi_a|$ since the second component vanishes and the first is positive, and the natural boundary condition reduces to $\nu_1\nu_2=0$, true on each side, so at all boundary points but the four corners. The square has Lipschitz boundary (flat charts on the sides, at the corners the chart rotated by $(3/5,4/5)$ with graph $t\mapsto\max(4t/3,-3t/4)$), and $\psi_a-xy=a\sin\pi x\sin\pi y\in W^{1,1}_0$, by the cutoffs $k_n(x)k_n(y)$, $k_n(s)=\chi(-(n+1)s(1-s))$, since $|\sin\pi s|\le2\pi s(1-s)$. Injectivity evaluates at the point $(\tfrac13,\tfrac13)$, where $\sin(\pi/3)\neq0$ and $\cos(\pi/3)=\tfrac12$: equal values of $\psi_a,\psi_b$ (or of the intensities) there force $a=b$.

## Fidelity

Proposition 6.3, `prop:nonuniqueness` (l. 2406–2472).

- **Minimality** (`squareFamily_isMin`) is stated as in the paper: membership in $\mathcal A$ and $\mathcal B$ for the lifting $xy$, minimality of $J$ on $\mathcal A$ and of $\mathcal J$ on $\mathcal B$, and the value $2/\pi$ of both. The paper's proof applies Proposition 5.8 with $Z=(1,0)$; the Lean also checks that the square has Lipschitz boundary and that the boundary condition holds off the corners, which the paper takes for granted.
- **Energy.** `denseEnergy` is the pointwise energy (see [[AG-Collision-Intensity]]); equal to the energy of [[AG-Class-A]] since $\psi_a$ is smooth on the closed square, and `squareFamily_isMin` states the value for the energies of [[AG-Class-A]] and [[AG-Class-B]].
- **Positivity** is for the open square and $0\le a\le\pi^{-2}$, as in the paper.
- **Supremum.** Stated as `IsLUB`, the supremum of the image over the open square, which is not attained for $a>0$; the paper says "$\sup$".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.squareFamily_nonuniqueness`, in `Papers.AshrafyanGomes2026.Headline`

```lean
CrowdCollision.squareFamily_nonuniqueness :
  (∀ (a : ℝ),
      0 ≤ a →
        a ≤ (Real.pi ^ 2)⁻¹ →
          (CrowdCollision.squareFamily a ∈
              CrowdCollision.classA CrowdCollision.unitSquare fun p => p.1 * p.2) ∧
            (CrowdCollision.squareFamily a ∈
                CrowdCollision.classB CrowdCollision.unitSquare fun p => p.1 * p.2) ∧
              (∀ χ ∈ CrowdCollision.classA CrowdCollision.unitSquare fun p => p.1 * p.2,
                  CrowdCollision.energyA CrowdCollision.unitSquare (CrowdCollision.squareFamily a) ≤
                    CrowdCollision.energyA CrowdCollision.unitSquare χ) ∧
                (∀ χ ∈ CrowdCollision.classB CrowdCollision.unitSquare fun p => p.1 * p.2,
                    CrowdCollision.energyB CrowdCollision.unitSquare
                        (CrowdCollision.squareFamily a) ≤
                      CrowdCollision.energyB CrowdCollision.unitSquare χ) ∧
                  CrowdCollision.energyA CrowdCollision.unitSquare (CrowdCollision.squareFamily a) =
                      2 / Real.pi ∧
                    CrowdCollision.energyB CrowdCollision.unitSquare
                        (CrowdCollision.squareFamily a) =
                      ENNReal.ofReal (2 / Real.pi)) ∧
    ∀ (a b : ℝ),
      0 ≤ a →
        a ≤ (Real.pi ^ 2)⁻¹ →
          0 ≤ b →
            b ≤ (Real.pi ^ 2)⁻¹ →
              a ≠ b →
                (∃ p ∈ CrowdCollision.unitSquare,
                    CrowdCollision.squareFamily a p ≠ CrowdCollision.squareFamily b p) ∧
                  ∃ p ∈ CrowdCollision.unitSquare,
                    CrowdCollision.intensity (CrowdCollision.squareFamily a) p ≠
                      CrowdCollision.intensity (CrowdCollision.squareFamily b) p
```

**Proof record:** [[AG-Square-Nonuniqueness.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Collision-Intensity]]
- [[AG-Unit-Square]]
<!-- generated:end -->
