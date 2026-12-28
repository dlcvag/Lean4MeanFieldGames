# Fidelity comparison: `AG-Smooth-Optimality`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Smooth-Optimality.md`
- **Lean declaration:** `CrowdCollision.smooth_optimality` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (lines 734–748)
- **Challenge config:** `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026` (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Proposition 5.8, `prop:dense_smooth_optimality`, lines 1942–2053, equation `eq:classical_EL_boundary`)
- **Fingerprint:** `b5cff862e2b56b260bed5b6fe923de074f0e4c001fb8b56ce61b5f9e00ea2c9c`

## Premises reconstructed from the source

From Proposition 5.8 (`prop:dense_smooth_optimality`, lines 1942–1971) together with Section 2 (lines 362–369) and Assumptions A2–A3 (`ass:dense_boundary` lines 612–620, `ass:dense_lifting` lines 726–742):

- **Assumptions A2–A3:** $\Omega \subset \mathbb{R}^2$ is a bounded, open, connected, simply connected domain with Lipschitz boundary $\Gamma = \partial\Omega$ (arclength $ds$, outer unit normal $\nu = (\nu_1, \nu_2)$ defined $ds$-a.e. on $\Gamma$), and $\psi_b \in \mathcal{A}$ is the boundary lifting (`CONVENTIONS.md`).
- **Smooth dual candidate $Z = (Z_1, Z_2)$:**
  - $Z$ is $C^2$ on an open neighborhood $U$ of $\overline{\Omega}$, with values in $\mathbb{R}^2$.
  - $|Z| \le 1$ on $\overline{\Omega}$ (Euclidean norm: $Z_1^2 + Z_2^2 \le 1$).
  - Interior equation (`eq:classical_EL_boundary`, line 1951): $2\partial_{xy} Z_1 + (\partial_{xx} - \partial_{yy}) Z_2 = 0$ in $\Omega$.
  - Natural boundary condition (`eq:classical_EL_boundary`, line 1953): $2 Z_1 \nu_1 \nu_2 + Z_2 (\nu_1^2 - \nu_2^2) = 0$ a.e. on $\Gamma$ (with respect to arclength $ds$).
- **Conclusions (lines 1957–1970):**
  1. For every $h \in W^{1,1}_0(\Omega)$ with $TD^2 h \in \mathcal{M}(\Omega; \mathbb{R}^2)$, $\int_\Omega Z \cdot d(TD^2 h) = 0$.
  2. If $\psi_* \in \mathcal{B}$ satisfies $\int_\Omega Z \cdot d(TD^2\psi_*) = |TD^2\psi_*|(\Omega)$, then $\psi_*$ minimizes $\mathcal{J}$ on $\mathcal{B}$.
  3. If moreover $\psi_* \in \mathcal{A}$, then $\psi_*$ also minimizes $J$ on $\mathcal{A}$.

## Lean statement

```lean
theorem smooth_optimality {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ₁ : ContDiffOn ℝ 2 Z₁ U) (hZ₂ : ContDiffOn ℝ 2 Z₂ U)
    (hZ : ∀ p ∈ closure Ω, Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1)
    (hint : ∀ p ∈ Ω, 2 * dx (dy Z₁) p + (dx (dx Z₂) p - dy (dy Z₂) p) = 0)
    {ν : Plane → Plane} (hν : IsOutwardNormal Ω ν)
    (hbdry : ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))),
      2 * Z₁ (y 0, y 1) * (ν y 0) * (ν y 1) +
        Z₂ (y 0, y 1) * ((ν y 0) ^ 2 - (ν y 1) ^ 2) = 0) :
    (∀ h, MemW110 Ω h → ∀ μ, RepresentsTD2 Ω h μ → measurePairing μ Z₁ Z₂ = 0) ∧
    ∀ ψ ∈ classB Ω ψb, ∀ μ, RepresentsTD2 Ω ψ μ →
      measurePairing μ Z₁ Z₂ = (TD2Variation Ω ψ).toReal →
        (∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ) ∧
        (ψ ∈ classA Ω ψb → ∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Proposition 5.8, line 1944). |
| `{ψb : ℝ × ℝ → ℝ}` | typing | Boundary lifting $\psi_b$ (Proposition 5.8, line 1945; `CONVENTIONS.md`). |
| `(hA : DenseAssumptions Ω ψb)` | source | Bundles Assumptions A2 and A3 (`ass:dense_boundary` and `ass:dense_lifting`, cited verbatim at lines 1944–1945); fields checked individually below. |
| `hA.isOpen : IsOpen Ω` | source | Assumption A2 (line 613): $\Omega$ is an open domain. |
| `hA.bounded : Bornology.IsBounded Ω` | source | Assumption A2 (line 613): $\Omega$ is bounded. |
| `hA.connected : IsConnected Ω` | source | Assumption A2 (line 613): a domain in $\mathbb{R}^2$ is connected (and nonempty). |
| `hA.simplyConnected : SimplyConnectedSpace Ω` | source | Assumption A2 (lines 613–614): $\Omega$ is simply connected. |
| `hA.lipschitz : HasLipschitzBoundary Ω` | source | Assumption A2 (line 614): $\Omega$ has Lipschitz boundary $\Gamma = \partial\Omega$. |
| `hA.lifting : ψb ∈ classA Ω ψb` | source | Assumption A3 (`ass:dense_lifting`, line 726, cited at line 1945): $\psi_b \in \mathcal{A}$. |
| `{U : Set (ℝ × ℝ)}` | typing | Open neighborhood of $\overline{\Omega}$ on which $Z$ is $C^2$ (line 1946). |
| `(hU : IsOpen U)` | source | "a neighborhood of $\overline{\Omega}$" (line 1946; every neighborhood contains an open one). |
| `(hΩU : closure Ω ⊆ U)` | source | $\overline{\Omega} \subseteq U$ (line 1946). |
| `{Z₁ Z₂ : ℝ × ℝ → ℝ}` | typing | Components of the field $Z = (Z_1, Z_2)$ with values in $\mathbb{R}^2$ (lines 1945–1947). |
| `(hZ₁ : ContDiffOn ℝ 2 Z₁ U)` | source | $Z_1 \in C^2(U)$ (line 1946). |
| `(hZ₂ : ContDiffOn ℝ 2 Z₂ U)` | source | $Z_2 \in C^2(U)$ (line 1946). |
| `(hZ : ∀ p ∈ closure Ω, Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1)` | source | $|Z| \le 1$ on $\overline{\Omega}$ in the Euclidean norm (lines 1947–1948). |
| `(hint : ∀ p ∈ Ω, 2 * dx (dy Z₁) p + (dx (dx Z₂) p - dy (dy Z₂) p) = 0)` | source | Interior PDE $2\partial_{xy} Z_1 + (\partial_{xx} - \partial_{yy}) Z_2 = 0$ in $\Omega$ (`eq:classical_EL_boundary`, lines 1951–1952). |
| `{ν : Plane → Plane}` | typing | Outward unit normal vector field on the Euclidean plane (Section 2, line 365; Proposition 5.8, line 1953). |
| `(hν : IsOutwardNormal Ω ν)` | source | $\nu = (\nu_1, \nu_2)$ is the outward unit normal of the Lipschitz boundary $\Gamma = \partial\Omega$ (Section 2, line 365; `docs/SPEC_CHANGES.md`, 10 December 2026). |
| `(hbdry : ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))), 2 * Z₁ (y 0, y 1) * (ν y 0) * (ν y 1) + Z₂ (y 0, y 1) * ((ν y 0) ^ 2 - (ν y 1) ^ 2) = 0)` | source | Natural boundary condition $2 Z_1 \nu_1 \nu_2 + Z_2 (\nu_1^2 - \nu_2^2) = 0$ a.e. on $\Gamma$ (`eq:classical_EL_boundary`, lines 1953–1954). |

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to all equations, signs, and conclusions of Proposition 5.8.**
   - **Interior equation (`hint`):** Because `U` is open with `Ω ⊆ closure Ω ⊆ U` and `Z₁, Z₂` are `C²` on `U`, `dx (dy Z₁) p`, `dx (dx Z₂) p`, and `dy (dy Z₂) p` at `p ∈ Ω` are the classical second partial derivatives, and the operator `2 ∂_{xy} Z₁ + (∂_{xx} - ∂_{yy}) Z₂` matches `eq:classical_EL_boundary` and `TD2Pairing` verbatim.
   - **Boundary condition (`hbdry`):** Lean elaborates `(ν y 0)` as `(ν y).ofLp 0 = ν₁(y)`, `(ν y 1)` as `(ν y).ofLp 1 = ν₂(y)`, and `(y 0, y 1)` as `(y.ofLp 0, y.ofLp 1) : ℝ × ℝ`, matching $2 Z_1(y)\nu_1(y)\nu_2(y) + Z_2(y)(\nu_1(y)^2 - \nu_2(y)^2) = 0$ for $\mathcal{H}^1$-a.e. $y \in \Gamma$. Because `Ω` is a bounded Lipschitz domain (`hA.bounded`, `hA.lipschitz`), an outward unit normal exists and any two `IsOutwardNormal Ω` fields agree `arclength`-a.e. on `frontier (toPlane '' Ω)`, so `hbdry` does not depend on the choice of `ν`. (Checked explicitly on Section 6.1's radial field `Z = (-cos 2θ, sin 2θ)` on an annular sector: both `hint` and `hbdry` vanish identically.)
   - **Conclusion 1:** `∀ h, MemW110 Ω h → ∀ μ, RepresentsTD2 Ω h μ → measurePairing μ Z₁ Z₂ = 0` matches $\int_\Omega Z \cdot d(TD^2 h) = 0$ for every $h \in W^{1,1}_0(\Omega)$ with $TD^2 h \in \mathcal{M}(\Omega; \mathbb{R}^2)$.
   - **Conclusions 2 and 3:** For `ψ ∈ classB Ω ψb` and `μ` representing `TD²ψ`, `measurePairing μ Z₁ Z₂ = (TD2Variation Ω ψ).toReal` yields minimality of `ψ` for `energyB` on `classB Ω ψb`, and if `ψ ∈ classA Ω ψb`, minimality for `energyA` on `classA Ω ψb`.
2. **No junk integrals or `toReal` truncation.**
   - *Vector measure integral:* Although `Z₁, Z₂` are only assumed `C²` on `U` and bounded by `1` on `closure Ω` (unconstrained outside `U`), every `μ` with `RepresentsTD2 Ω _ μ` satisfies `μ.variation Set.univ < ⊤` and `μ.variation Ωᶜ = 0`. Hence `Z₁ =ᵐ[μ.variation] Ω.indicator Z₁` and `Z₂ =ᵐ[μ.variation] Ω.indicator Z₂`; since `Ω` is open and `Z₁, Z₂` are continuous and bounded by `1` on `Ω`, both are `μ.Integrable`, and by Mathlib's `VectorMeasure.integral_congr_ae`, `measurePairing μ Z₁ Z₂` equals $\int_\Omega Z \cdot d\mu$ with no junk value and zero dependence on values of `Z` outside `Ω`.
   - *`.toReal` on `TD2Variation`:* In conclusion 2, `ψ ∈ classB Ω ψb` ensures `TD2Variation Ω ψ < ⊤`, so `(TD2Variation Ω ψ).toReal` is exact and never hits `⊤.toReal = 0`.
   - *`energyA`:* In conclusion 3, both `ψ` and `χ` lie in `classA Ω ψb`, so `energyA` evaluates strictly on its non-junk branch.
3. **Witness dependencies.** There are no existential witnesses or constants in the conclusion; all variables (`h`, `μ`, `ψ`, `χ`) are universally quantified.
4. **Non-vacuity.** The hypotheses are satisfied by trivial instances (e.g., $\Omega = (0,1)^2$, $\psi_b = 0$, $U = \mathbb{R}^2$, $Z = (0, 0)$, with any outward normal `ν` from `exists_isOutwardNormal`, certifying $\psi = 0$) as well as nontrivial instances such as Section 6.1's radial flow `sectorStream κ α` and `sectorField α` on an annular sector. The statement does not depend on `TD2WeakStar`.
5. **Challenge configuration and mechanical checks.** `CrowdCollision.smooth_optimality` is listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json` (line 37) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
