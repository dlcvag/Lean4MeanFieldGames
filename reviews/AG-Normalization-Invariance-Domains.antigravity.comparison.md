Verdict: PASS

Rechecked on 21 December 2026; the statement is unchanged (moved unchanged to Challenges.Papers.AshrafyanGomes2026.Supplementary).

# Fidelity audit: `AG-Normalization-Invariance-Domains`

**Note:** `vault/Papers/AshrafyanGomes2026/AG-Normalization-Invariance-Domains.md`
**Challenge:** `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean` (`Challenges.Papers.AshrafyanGomes2026.Supplementary`)
**Declarations:** `CrowdCollision.normalization_invariance`, `CrowdCollision.normalization_energy`
**Source:** Ashrafyan and Gomes (2026, `ashrafyanQuantifyingMinimizingCollision2026`), `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 4.5, eq. (4.16) (`eq:dense_normalization_invariance`, lines 1035–1052).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

From `main_lipschitz_final.tex` (lines 1035–1052):

- Standing setting of Proposition 4.4: $\Omega \subset \mathbb{R}^2$ is a bounded connected Lipschitz domain, and $\psi_b \in W^{1,1}(\Omega)$ with $TD^2 \psi_b \in L^1(\Omega; \mathbb{R}^2)$ is fixed.
- For $\psi \in W^{1,1}(\Omega)$ satisfying $\psi - \psi_b \in W^{1,1}_0(\Omega)$ (and $TD^2 \psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$ in the prescribed-trace hypotheses of Proposition 4.4), define $\widehat\psi := \psi - P_0 \psi$.
- **Equation (4.16):**
  $$\widehat\psi - \psi_b \in W^{1,1}_0(\Omega), \qquad TD^2 \widehat\psi = TD^2 \psi, \qquad P_0 \widehat\psi = 0.$$
- **Consequences (lines 1048–1052):**
  - "In particular, if $\psi \in \mathcal{A}$, then $\widehat\psi \in \mathcal{A}$ and $J[\widehat\psi] = J[\psi]$." (And in Section 5, the analogous invariance holds for the relaxed class $\mathcal{B}$ and relaxed energy $\mathcal{J}$.)
  - "When $\Omega$ is not a disk, the normalization is the identity."

## Lean signatures reviewed

In `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:605-623`:

```lean
theorem normalization_invariance {Ω : Set (ℝ × ℝ)} {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 Ω ψ) (htr : MemW110 Ω (fun p => ψ p - ψb p)) :
    MemW110 Ω (fun p => (ψ p - kernelProj Ω ψ p) - ψb p) ∧
    (∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω (fun p => ψ p - kernelProj Ω ψ p) Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂) ∧
    kernelProj Ω (fun p => ψ p - kernelProj Ω ψ p) = 0 ∧
    ((∀ c R, 0 < R → Ω ≠ euclDisk c R) → (fun p => ψ p - kernelProj Ω ψ p) = ψ)

theorem normalization_energy {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ} :
    (ψ ∈ classA Ω ψb →
      (fun p => ψ p - kernelProj Ω ψ p) ∈ classA Ω ψb ∧
      energyA Ω (fun p => ψ p - kernelProj Ω ψ p) = energyA Ω ψ) ∧
    (ψ ∈ classB Ω ψb →
      (fun p => ψ p - kernelProj Ω ψ p) ∈ classB Ω ψb ∧
      energyB Ω (fun p => ψ p - kernelProj Ω ψ p) = energyB Ω ψ)
```

## Proof sketches for `plan.md` section 14 generalizations

Both theorems drop boundedness, connectedness, Lipschitz boundary, and the lifting assumption on `ψb` (and `normalization_invariance` also drops openness of `Ω` and `TD²ψ ∈ 𝓜`). These generalizations are true by a direct case split on `h : ∃ cR : (ℝ × ℝ) × ℝ, 0 < cR.2 ∧ Ω = euclDisk cR.1 cR.2`:

1. **`normalization_invariance`:**
   - **Non-disk case (`¬ h`):** By definition, `kernelProj Ω ψ = 0`, so `fun p => ψ p - kernelProj Ω ψ p = ψ`. All four conjuncts reduce immediately to `htr`, `rfl`, `kernelProj Ω ψ = 0`, and `rfl`.
   - **Disk case (`h`):** Then `Ω = euclDisk c R` for the unique `c = (Classical.choose h).1` and `R = (Classical.choose h).2 > 0`, and `kernelProj Ω ψ = diskProj c R ψ = a • q₀` where `q₀ = diskGenerator c R` and `a = (∫_{B_R(c)} ψ q₀) / (∫_{B_R(c)} q₀²)`. Since `q₀ ∈ C^∞(ℝ²)` vanishes on `∂B_R(c)`, `q₀ ∈ W^{1,1}_0(B_R(c))` and `TD² q₀ = 0` pointwise (hence distributionally via integration by parts against `IsTestFn`). Therefore:
     - `((ψ - a q₀) - ψb) = (ψ - ψb) - a q₀ ∈ W^{1,1}_0(B_R(c))` by linearity of `MemW110`;
     - `TD2Pairing Ω (ψ - a q₀) Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂ - a * TD2Pairing Ω q₀ Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂` because `ψ` and `q₀` are integrable on `Ω` and test functions are smooth with compact support;
     - `∫_{B_R(c)} (ψ - a q₀) q₀ = ∫_{B_R(c)} ψ q₀ - a ∫_{B_R(c)} q₀² = 0` (using `IntegrableOn ψ Ω`, boundedness of `q₀`, and `∫_{B_R(c)} q₀² > 0`), so `diskProj c R (ψ - a q₀) = 0`;
     - the fourth conjunct holds vacuously since `Ω = euclDisk c R` with `0 < R`.
   - Neither `ψb`'s regularity nor any assumption on `TD²ψ` enters any step.

2. **`normalization_energy`:**
   - **Non-disk case (`¬ h`):** `kernelProj Ω ψ = 0`, so `fun p => ψ p - kernelProj Ω ψ p = ψ`, and both implications hold identically.
   - **Disk case (`h`):** Again `Ω = euclDisk c R` with `R > 0` and `kernelProj Ω ψ = diskProj c R ψ`. Note `ψ ∈ classA Ω ψb` or `ψ ∈ classB Ω ψb` already supplies `MemW11 Ω ψ` and `MemW110 Ω (ψ - ψb)`. By `normalization_invariance`, `ψ̂ = ψ - P₀ ψ` lies in `W^{1,1}(Ω)` (since `q₀ ∈ W^{1,1}_0(Ω) ⊆ W^{1,1}(Ω)`), satisfies `ψ̂ - ψb ∈ W^{1,1}_0(Ω)`, and has identical `TD2Pairing` with every pair of test functions. Hence:
     - any `TD²` density `(g₁, g₂)` of `ψ` is also a `TD²` density of `ψ̂`, and conversely, so `ψ̂ ∈ classA Ω ψb` and `energyA Ω ψ̂ = energyA Ω ψ` (by a.e. uniqueness of `TD²` densities on the open set `Ω`, where `hΩ : IsOpen Ω` ensures the fundamental lemma of the calculus of variations holds);
     - `TD2Variation Ω ψ̂ = TD2Variation Ω ψ` directly from equality of pairings, so `ψ̂ ∈ classB Ω ψb` and `energyB Ω ψ̂ = energyB Ω ψ`.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` (`normalization_invariance`) | ruled (plan.md section 14) | Generalizes bounded connected Lipschitz domain to any set `Ω ⊆ ℝ²` (verified by case split proof sketch above). |
| `{ψb : ℝ × ℝ → ℝ}` (`normalization_invariance`) | ruled (plan.md section 14) | Arbitrary boundary lifting function; paper's Assumption A3 is unused (verified above). |
| `{ψ : ℝ × ℝ → ℝ}` (`normalization_invariance`) | source | Stream function `ψ` in eq. (4.16). |
| `(hψ : MemW11 Ω ψ)` (`normalization_invariance`) | source | `ψ ∈ W^{1,1}(Ω)` (Proposition 4.4 / eq. (4.16)). |
| `(htr : MemW110 Ω (fun p => ψ p - ψb p))` (`normalization_invariance`) | source | `ψ - ψb ∈ W^{1,1}_0(Ω)` (Proposition 4.4 / eq. (4.16)). |
| `{Ω : Set (ℝ × ℝ)}` (`normalization_energy`) | ruled (plan.md section 14) | Generalizes bounded connected Lipschitz domain to any open set `Ω ⊆ ℝ²` (verified above). |
| `(hΩ : IsOpen Ω)` (`normalization_energy`) | source | Openness of `Ω` (used for a.e. uniqueness of `TD²` density in `energyA`). |
| `{ψb : ℝ × ℝ → ℝ}` (`normalization_energy`) | ruled (plan.md section 14) | Arbitrary boundary lifting function; paper's Assumption A3 is unused (verified above). |
| `{ψ : ℝ × ℝ → ℝ}` (`normalization_energy`) | source | Stream function `ψ` in the `𝒜` and `ℬ` invariance consequences of eq. (4.16). |

## Conclusion, edge cases, and junk values

- **Conjuncts of `normalization_invariance`:**
  1. `MemW110 Ω (fun p => (ψ p - kernelProj Ω ψ p) - ψb p)` matches `ψ̂ - ψb ∈ W^{1,1}_0(Ω)`.
  2. Equality of `TD2Pairing Ω` for all `IsTestFn Ω` pairs `(Φ₁, Φ₂)` matches `TD²ψ̂ = TD²ψ` as distributions.
  3. `kernelProj Ω (fun p => ψ p - kernelProj Ω ψ p) = 0` holds pointwise on `ℝ × ℝ`, matching `P₀ψ̂ = 0`.
  4. When `Ω` is not an open Euclidean disk of positive radius, `fun p => ψ p - kernelProj Ω ψ p = ψ` holds pointwise on `ℝ × ℝ`, matching "When `Ω` is not a disk, the normalization is the identity."
- **Conjuncts of `normalization_energy`:**
  - `classA` invariance and `energyA` equality match `ψ ∈ 𝒜 → ψ̂ ∈ 𝒜 ∧ J[ψ̂] = J[ψ]`.
  - `classB` invariance and `energyB` equality state the relaxed counterpart used in Section 5.
- **No junk values or arbitrary choices:** In `kernelProj`, `(c, R)` with `R > 0` is uniquely determined by `euclDisk c R`. For `R > 0`, `∫_{B_R(c)} q₀² > 0`, avoiding division by `0`. In `energyA`, `Classical.choose` is independent of the chosen `TD²` density because `hΩ : IsOpen Ω` ensures a.e. uniqueness of `TD²` densities; and the `else 0` branch is never reached when `ψ ∈ classA Ω ψb`.
- **Witness dependence:** No existential witnesses in either conclusion.
- **Non-vacuity:** Satisfied by `Ω = euclDisk (0, 0) 1` (disk case, e.g. `ψ = diskGenerator (0, 0) 1`, `ψb = 0`) and `Ω = unitSquare` (non-disk case, e.g. `ψ = ψb = 0`).
- **Coherence:** `mfg.py coherence` reports `1859 notes, 0 problems`.

## Fidelity section check

The note's `## Fidelity` section accurately documents the generalized domains (any set / any open set), the distributional reading of `TD²ψ̂ = TD²ψ`, the added `classB`/`energyB` invariance, the arbitrary `ψb`, and the pointwise function equalities.

## Verdict

PASS. `CrowdCollision.normalization_invariance` and `CrowdCollision.normalization_energy` faithfully formalize equation (4.16) and its consequences (lines 1045–1052) in Ashrafyan and Gomes (2026), with valid generalizations to arbitrary sets and open sets.
