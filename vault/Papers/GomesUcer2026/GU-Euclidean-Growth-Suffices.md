---
type: "theorem"
title: "The growth assumptions with the Euclidean norm suffice"
summary: "Assumptions 2 to 6 as printed imply the normalized forms used in the main theorems, with one larger constant."
tags: ["mean-field-games", "time-dependent", "provisional", "project-lemma"]
aliases: []
lean: ["TimeDependentMFGChallenge.Supplementary.exists_powerGrowth_of_euclidean"]
challenge: "Challenges.Papers.GomesUcer2026.Supplementary"
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $H$ and $D_pH$ satisfy [[GU-Euclidean-Growth|Euclidean Assumption 2]] on the [[GU-Cylinder|cylinder]] with constants $C,\alpha,\beta$ and potential $V$, a space-time [[GU-Unit-Cube|field]]. Then they satisfy [[GU-Power-Growth-Assumption|basic power growth]] with some constant $C'\ge C$, the same exponents $\alpha,\beta$, and the potential $V+1$, in such a way that, for these growth data:

- Euclidean Assumption 3 implies [[GU-No-Density-High-Order|Assumption 3]];
- Euclidean Assumption 4 implies [[GU-No-Time-Space-High-Order|Assumption 4]];
- Euclidean Assumption 5 implies [[GU-Highest-Order-Free|Assumption 5]], for some function $R$;
- Euclidean Assumption 6 implies [[GU-Joint-High-Order-Free|Assumption 6]].

## Why it matters

The main theorems use the maximum norm and the normalizations $V\ge1$, $\int V^{\beta'}\le C$ and $R\ge1$. Their conclusions depend on the growth data only through $\alpha$ and $\beta$, which don't change, so the theorems hold under the paper's assumptions as printed.

## Proof idea

With $\Vert\cdot\Vert$ the maximum norm, $\Vert p\Vert\le|p|\le(d+1)\Vert p\Vert$. Take $C'=C(d+1)^\alpha+\int_Q(V+1)^{\beta'}+1$, and $R+1$ for $R$. Since $V+1\ge1$, the base of each power with exponent $1-1/C'$ is at least $1$, so enlarging the exponent enlarges the power.

The exponent $1-1/C$ of Assumptions 5 and 6 isn't negative: if $T>0$, the first and third bounds of Assumption 2 at $p=0$ give $(1/C-C)m^{\beta-1}\le2CV(z)$ for every $m\ge0$, so $C\ge1$. If $T\le0$, the cylinder is empty.

## Fidelity

**This is a project lemma: the paper doesn't state it.** It compares two forms of the paper's Assumptions 2 to 6, the printed one of [[GU-Euclidean-Growth]] and the one used in the main theorems. No single printed statement passes from the Euclidean norm to the maximum norm with one constant for all of them.

What the paper does say is close to parts of it. After Assumption 2 (`main.tex`, l. 618–623) it normalizes $V\ge1$ and $\int_QV^{\beta'}\le C$ "by adding a positive constant to $V$ and increasing $C$ if necessary", after Assumption 5 it normalizes $R\ge1$ in the same way, and Section 2.1 says that its inequalities remain valid when $C$ is replaced by a larger value.

- **No condition on $C$.** The paper leaves open whether $C\ge1$ is meant in the exponent $1-1/C$. Assumption 2 implies it on a nonempty cylinder, so no condition is needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesUcer2026.Supplementary`

**Lean:** `TimeDependentMFGChallenge.Supplementary.exists_powerGrowth_of_euclidean`, in `Papers.GomesUcer2026.Supplementary`

```lean
TimeDependentMFGChallenge.Supplementary.exists_powerGrowth_of_euclidean {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (DpH :
    TimeDependentMFGChallenge.SpaceTime d →
      TimeDependentMFGChallenge.Point d → ℝ → TimeDependentMFGChallenge.Point d)
  (C α β : ℝ) (V : TimeDependentMFGChallenge.STField d)
  (h : TimeDependentMFGChallenge.Hamiltonian.EuclideanPowerGrowth T H DpH C α β V) :
  ∃ hpow,
    C ≤ hpow.C ∧
      hpow.α = α ∧
        hpow.β = β ∧
          (hpow.V = fun z => V z + 1) ∧
            (TimeDependentMFGChallenge.Hamiltonian.EuclideanNoDensityHighOrder T H C α β V →
                TimeDependentMFGChallenge.Hamiltonian.HypothesisNoDensityHighOrder T H hpow) ∧
              (TimeDependentMFGChallenge.Hamiltonian.EuclideanNoTimeSpaceHighOrder T H C α β V →
                  TimeDependentMFGChallenge.Hamiltonian.HypothesisNoTimeSpaceHighOrder T H hpow) ∧
                (TimeDependentMFGChallenge.Hamiltonian.EuclideanHighestOrderFree T H C α V →
                    Nonempty
                      (TimeDependentMFGChallenge.Hamiltonian.HypothesisHighestOrderFree T H hpow)) ∧
                  (TimeDependentMFGChallenge.Hamiltonian.EuclideanJointHighOrderFree T H C α β V →
                    TimeDependentMFGChallenge.Hamiltonian.HypothesisJointHighOrderFree T H hpow)
```

**Proof record:** [[GU-Euclidean-Growth-Suffices.proof]]

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Euclidean-Growth]]
- [[GU-Highest-Order-Free]]
- [[GU-Joint-High-Order-Free]]
- [[GU-No-Density-High-Order]]
- [[GU-No-Time-Space-High-Order]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
