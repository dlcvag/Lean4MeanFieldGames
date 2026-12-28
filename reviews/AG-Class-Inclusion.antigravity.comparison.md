Verdict: PASS

# Audit comparison: `AG-Class-Inclusion`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Class-Inclusion.md`
- **Lean declaration:** `CrowdCollision.classA_subset_classB`
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:617-619`)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, Section 5.1 (`main_lipschitz_final.tex`, lines 1137 and 1763)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

In Section 5.1 (line 1137, "$\psi_b \in \mathcal{A} \subset \mathcal{B}$", and line 1763), the paper works under standing assumptions A2 (bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^2$) and A3 (a lifting $\psi_b \in W^{1,1}(\Omega)$ with $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$ of the boundary flux $j$). For $\mathcal{A}$ (`eq:unrelaxed_class_A`) and $\mathcal{B}$ (`eq:relaxed_class_B`), any $\psi \in \mathcal{A}$ satisfies $\psi \in W^{1,1}(\Omega)$, $TD^2\psi \in L^1(\Omega; \mathbb{R}^2)$, and $\psi - \psi_b \in W^{1,1}_0(\Omega)$. Since an $L^1(\Omega; \mathbb{R}^2)$ density defines a finite vector measure in $\mathcal{M}(\Omega; \mathbb{R}^2)$, $\psi$ satisfies all conditions of $\mathcal{B}$, so $\mathcal{A} \subset \mathcal{B}$.

## Lean statement

```lean
theorem classA_subset_classB {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
    classA Ω ψb ⊆ classB Ω ψb
```

## Proof sketch for generalization

The source imposes A2 (bounded connected Lipschitz domain) and A3 (admissible lifting $\psi_b$), while the Lean assumes only `IsOpen Ω` and quantifies over arbitrary `ψb : ℝ × ℝ → ℝ`. By `energyB_eq_energyA` (`AG-Energy-Reading`), for any open $\Omega$, any $\psi_b$, and any $\psi \in \mathcal{A}(\Omega, \psi_b)$:
- `classA Ω ψb` gives `MemW11 Ω ψ`, `∃ g₁ g₂, HasTD2Density Ω ψ g₁ g₂`, and `MemW110 Ω (ψ - ψb)`.
- Pairing the density $(g_1, g_2) \in L^1(\Omega; \mathbb{R}^2)$ against smooth compactly supported test functions $\varphi \in C_c^\infty(\Omega; \mathbb{R}^2)$ with $\sup |\varphi| \le 1$ yields
  $$\left|\int_\Omega (g_1 \varphi_1 + g_2 \varphi_2)\right| \le \int_\Omega \sqrt{g_1^2 + g_2^2} < \infty,$$
  so `TD2Variation Ω ψ ≤ ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) < ⊤` (in fact equal, with `energyB Ω ψ = ENNReal.ofReal (energyA Ω ψ)`).
- Neither boundedness, connectedness, Lipschitz boundary, nor any regularity of $\psi_b$ enters this inclusion; the remaining two conditions (`MemW11 Ω ψ` and `MemW110 Ω (ψ - ψb)`) are identical in `classA` and `classB`. Hence the generalized statement is true.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | standing | Planar domain $\Omega \subset \mathbb{R}^2$ (generalized from bounded connected Lipschitz domain under A2) |
| `(hΩ : IsOpen Ω)` | ruled (plan.md section 14) | Weakens A2 (bounded connected Lipschitz domain) to an arbitrary open set; verified true by the proof sketch above |
| `(ψb : ℝ × ℝ → ℝ)` | ruled (plan.md section 14) | Weakens A3 (admissible lifting of boundary flux $j$) to an arbitrary function; verified true by the proof sketch above (if `ψb` gives an empty `classA`, the inclusion holds vacuously, and otherwise the `L¹` density of `TD²ψ` yields finite variation) |
| Conclusion: `classA Ω ψb ⊆ classB Ω ψb` | source | Exact formalization of $\mathcal{A} \subset \mathcal{B}$ (line 1137, line 1763) using the already-approved definitions `CrowdCollision.classA` and `CrowdCollision.classB` |

## Vacuity, junk values, and readability

- **Vacuity:** Not vacuous for any domain/lifting with nonempty `classA Ω ψb` (e.g., $\psi_b \in \mathcal{A}$ under A3); the empty case is a standard set-inclusion edge case of dropping A3.
- **Junk values:** Neither `classA` nor `classB` depends on `Classical.choose` densities or division by zero; `TD2Variation` is an `ENNReal` supremum over $C_c^\infty(\Omega; \mathbb{R}^2)$ test fields bounded by 1.
- **Readability / conventions:** Exact match with the note `vault/Papers/AshrafyanGomes2026/AG-Class-Inclusion.md` and the challenge `Challenges.Papers.AshrafyanGomes2026.Supplementary`.
