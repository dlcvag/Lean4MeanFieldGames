/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Coercivity
import Papers.AshrafyanGomes2026.CollisionIntegral
import Papers.AshrafyanGomes2026.Duality
import Papers.AshrafyanGomes2026.Influx
import Papers.AshrafyanGomes2026.KernelGeometry
import Papers.AshrafyanGomes2026.KernelProjection
import Papers.AshrafyanGomes2026.RelaxedFinal
import Papers.AshrafyanGomes2026.Square
import Papers.AshrafyanGomes2026.SquareMin
import Papers.AshrafyanGomes2026.ZeroEnergy

/-!
# The headline results

The targets of the headline challenge `Challenges.Papers.AshrafyanGomes2026.MainTheorems` that
join several results of the formalization into one statement of the paper: Lemma 3.1,
Propositions 3.2, 4.2 and 4.4, Theorem 5.6, Proposition 5.7, Corollary 6.2 and Proposition 6.3.
Each is proved by putting together the theorems that state its parts.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory Filter Topology NNReal Matrix Polynomial

/-- **Lemma 3.1** (`lem:Fr_asymptotics`), small-radius asymptotics of the influx. Under
Assumption 1 (`v ∈ C^{1,α}_loc`, `m ∈ C^{0,1}_loc`, `m ≥ 0`, `0 < α ≤ 1`):
`F_r(x) = r² m(x) ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ + O(r^{2+α})` uniformly for `x ∈ K` and
`0 < r < ρ`, for every compact `K ⊆ Ω` and every `ρ > 0` whose closed `ρ`-neighbourhood lies in
`Ω` (the paper's `ρ_K = dist(K, ∂Ω)/2` is such a `ρ`); and consequently
`F_r(x) / (π r²) → m(x)/π ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ` as `r ↓ 0`, for every `x ∈ Ω`. -/
theorem influx_smallRadius {Ω : Set (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ × ℝ} {α : ℝ≥0}
    (hΩ : IsOpen Ω) (hA1 : LocalRegularity Ω m v α) :
    (∀ K ⊆ Ω, IsCompact K → ∀ ρ : ℝ, 0 < ρ → Metric.cthickening ρ K ⊆ Ω →
      ∃ C : ℝ, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < ρ →
        |influx m v x r - r ^ 2 * m x * influxDensity v x| ≤ C * r ^ (2 + (α : ℝ))) ∧
    ∀ x ∈ Ω, Tendsto (fun r => influx m v x r / (π * r ^ 2)) (𝓝[>] 0)
      (𝓝 (m x / π * influxDensity v x)) :=
  ⟨fun _K hKΩ hK _ρ hρ hKρ => influx_asymptotics hΩ hA1 hKΩ hK hρ hKρ,
    fun _x hx => tendsto_influx_div hΩ hA1 hx⟩

/-- **Proposition 3.2** (`prop:collision_integral`), the explicit form of the collision integral:
for a real symmetric `2 × 2` matrix `A`, `I(A)` depends only on the eigenvalues, that is, on the
characteristic polynomial; and if the eigenvalues are `λ₁ ≥ λ₂`, given as the roots of the
characteristic polynomial, then `I(A) = 0` when `λ₂ ≥ 0`, `I(A) = -π (λ₁ + λ₂)` when `λ₁ ≤ 0`,
and `I(A) = 2 √(-λ₁λ₂) - (λ₁ + λ₂) arccos ((λ₁ + λ₂) / (λ₁ - λ₂))` when `λ₁ > 0 > λ₂`. -/
theorem collisionIntegral_closedForm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    (∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm → A.charpoly = B.charpoly →
      collisionIntegral A = collisionIntegral B) ∧
    ∀ l₁ l₂ : ℝ, l₂ ≤ l₁ → A.charpoly = (X - C l₁) * (X - C l₂) →
      (0 ≤ l₂ → collisionIntegral A = 0) ∧
      (l₁ ≤ 0 → collisionIntegral A = -π * (l₁ + l₂)) ∧
      (l₂ < 0 → 0 < l₁ → collisionIntegral A =
        2 * √(-(l₁ * l₂)) - (l₁ + l₂) * arccos ((l₁ + l₂) / (l₁ - l₂))) :=
  ⟨fun _B hB h => collisionIntegral_eq_of_charpoly_eq hA hB h,
    fun _l₁ _l₂ hl hchar => ⟨fun h₂ => collisionIntegral_eq_zero_of_nonneg hA hl hchar h₂,
      fun h₁ => collisionIntegral_eq_of_nonpos hA hl hchar h₁,
      fun h₂ h₁ => collisionIntegral_eq_of_neg_of_pos hA hchar h₂ h₁⟩⟩

/-- **Proposition 4.2** (`prop:dense_kernel_geometry`), the geometry of the zero-trace kernel
`𝒦₀ = {q ∈ W^{1,1}_0(Ω) : TD²q = 0}`: on a bounded connected domain, `𝒦₀ = {0}` (up to equality
a.e.) unless `Ω` is a disk, and on the disk `Ω = B_R(c)`, `𝒦₀ = span{q₀}`. The paper assumes `Ω`
Lipschitz; the statement uses that only through `hext`: every boundary point is a limit of
interior points of the complement, which a Lipschitz domain satisfies. -/
theorem zeroTraceKernel_geometry {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hext : frontier Ω ⊆ closure (interior Ωᶜ)) :
    ((∀ c R, 0 < R → Ω ≠ euclDisk c R) →
      ∀ q ∈ zeroTraceKernel Ω, q =ᵐ[volume.restrict Ω] 0) ∧
    ∀ c R, 0 < R → Ω = euclDisk c R → ∀ q : ℝ × ℝ → ℝ,
      q ∈ zeroTraceKernel Ω ↔
        ∃ t : ℝ, q =ᵐ[volume.restrict Ω] fun p => t * diskGenerator c R p := by
  refine ⟨fun hnd _q hq => zeroTraceKernel_ae_eq_zero hΩ hb hc hext hnd hq, ?_⟩
  rintro c R hR rfl q
  exact mem_zeroTraceKernel_euclDisk_iff c hR q

/-- **Proposition 4.4** (`prop:dense_coercivity`), coercivity. On a bounded connected Lipschitz
domain, `P₀ : W^{1,1}(Ω) → 𝒦₀` is a continuous linear projection: `P₀` is linear on `L¹(Ω)`,
takes its values in `𝒦₀`, is the identity on `𝒦₀` up to equality a.e., and
`‖P₀u‖_{W^{1,1}} ≤ C ‖u‖_{L¹}`. There is `C₀ > 0` with `‖u - P₀u‖_{W^{1,1}} ≤ C₀ |TD²u|(Ω)` for
every `u ∈ W^{1,1}_0(Ω)` with `TD²u ∈ 𝓜(Ω; ℝ²)`, equation `eq:dense_zero_trace_coercivity`; and,
for a fixed `ψ_b ∈ W^{1,1}(Ω)` with `TD²ψ_b ∈ L¹`, there is `C > 0` with
`‖ψ - P₀ψ‖_{W^{1,1}} ≤ C (1 + |TD²ψ|(Ω))` whenever `ψ ∈ W^{1,1}(Ω)`, `TD²ψ ∈ 𝓜(Ω; ℝ²)` and
`ψ - ψ_b ∈ W^{1,1}_0(Ω)`, equation `eq:dense_coercivity`. The norm is `‖v‖_{L¹} + ‖Dv‖_{L¹}` with
`Dv` any integrable weak gradient. -/
theorem dense_coercivity {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    ((∀ u v, IntegrableOn u Ω → IntegrableOn v Ω → ∀ a b : ℝ,
      kernelProj Ω (fun p => a * u p + b * v p) =
        fun p => a * kernelProj Ω u p + b * kernelProj Ω v p) ∧
    (∀ u, kernelProj Ω u ∈ zeroTraceKernel Ω) ∧
    (∀ q ∈ zeroTraceKernel Ω, kernelProj Ω q =ᵐ[volume.restrict Ω] q) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ u, IntegrableOn u Ω → ∀ g₁ g₂, IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (kernelProj Ω u) g₁ g₂ →
        ∫ p in Ω, (|kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤ C * ∫ p in Ω, |u p|) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u, MemW110 Ω u → TD2Variation Ω u < ⊤ → ∀ g₁ g₂,
      IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (fun p => u p - kernelProj Ω u p) g₁ g₂ →
        ∫ p in Ω, (|u p - kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤
          C₀ * (TD2Variation Ω u).toReal) ∧
    ∀ ψb, MemW11 Ω ψb → (∃ g₁ g₂, HasTD2Density Ω ψb g₁ g₂) →
      ∃ C : ℝ, 0 < C ∧ ∀ ψ, MemW11 Ω ψ → TD2Variation Ω ψ < ⊤ →
        MemW110 Ω (fun p => ψ p - ψb p) → ∀ g₁ g₂,
        IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
        HasWeakGrad Ω (fun p => ψ p - kernelProj Ω ψ p) g₁ g₂ →
          ∫ p in Ω, (|ψ p - kernelProj Ω ψ p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤
            C * (1 + (TD2Variation Ω ψ).toReal) :=
  ⟨kernelProj_isProjection hΩ hb hc hL, coercivity hΩ hb hc hL⟩

/-- **Theorem 5.6** (`thm:relaxed_dense_relaxation_identity`), the relaxation identity: for every
`ψ ∈ W^{1,1}(Ω)`, `J_rel[ψ] = 𝒥̄[ψ]`, equation `eq:relaxation_identity_pointwise`; consequently
`inf_ℬ 𝒥 = inf_𝒜 J`, equation `eq:relaxed_min_equals_unrelaxed_inf`. That the infimum over `ℬ`
is attained is Theorem 5.4 (`relaxed_existence`). The statement needs only that `Ω` is open. -/
theorem relaxation_identity_min {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
    (∀ ψ, MemW11 Ω ψ → relaxEnergy Ω ψb ψ = extEnergyB Ω ψb ψ) ∧
    ⨅ ψ ∈ classB Ω ψb, energyB Ω ψ = ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) :=
  ⟨fun _ψ hψ => relaxation_identity hΩ hψ, iInf_energyB_eq_iInf_energyA hΩ ψb⟩

/-- **Proposition 5.7** (`prop:dense_duality`), duality and optimality, for a lifting `ψ_b ∈ 𝒜`
and a density `(gb₁, gb₂)` of `TD²ψ_b`: the maximum of `∫_Ω Z · TD²ψ_b` over `Z ∈ 𝒵` is attained,
and `inf_𝒜 J = π⁻¹ max_{Z ∈ 𝒵} ∫_Ω Z · TD²ψ_b` (with Theorems 5.4 and 5.6 this is also
`min_ℬ 𝒥`); `ψ ∈ 𝒜` minimizes `J` on `𝒜` if and only if some `Z ∈ 𝒵` has `Z · TD²ψ = |TD²ψ|`
a.e. in `Ω`, equation `eq:weak_EL_certificate`; and every dual maximizer `Z` satisfies
`Z · TD²ψ = |TD²ψ|` a.e. at every minimizer `ψ` of `J` on `𝒜`. Here `TD²ψ` is any of its
densities. The statement needs only that `Ω` is open. -/
theorem dense_duality_optimality {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) {gb₁ gb₂ : ℝ × ℝ → ℝ} (hgb : HasTD2Density Ω ψb gb₁ gb₂) :
    (∃ Z₁ Z₂, IsDualField Ω Z₁ Z₂ ∧
      (∀ W₁ W₂, IsDualField Ω W₁ W₂ →
        ∫ p in Ω, (W₁ p * gb₁ p + W₂ p * gb₂ p) ≤ ∫ p in Ω, (Z₁ p * gb₁ p + Z₂ p * gb₂ p)) ∧
      ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) =
        ENNReal.ofReal (π⁻¹ * ∫ p in Ω, (Z₁ p * gb₁ p + Z₂ p * gb₂ p))) ∧
    (∀ ψ ∈ classA Ω ψb, ∀ g₁ g₂, HasTD2Density Ω ψ g₁ g₂ →
      ((∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) ↔
        ∃ Z₁ Z₂, IsDualField Ω Z₁ Z₂ ∧
          ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2))) ∧
    ∀ Z₁ Z₂, IsDualField Ω Z₁ Z₂ →
      (∀ W₁ W₂, IsDualField Ω W₁ W₂ →
        ∫ p in Ω, (W₁ p * gb₁ p + W₂ p * gb₂ p) ≤ ∫ p in Ω, (Z₁ p * gb₁ p + Z₂ p * gb₂ p)) →
      ∀ ψ ∈ classA Ω ψb, (∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) →
        ∀ g₁ g₂, HasTD2Density Ω ψ g₁ g₂ →
          ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2) :=
  ⟨dense_duality hΩ hψb hgb, fun _ψ hψ _g₁ _g₂ hg => isMinOn_energyA_iff hΩ hψb hψ hg,
    fun _Z₁ _Z₂ hZ hmax _ψ hψ hmin _g₁ _g₂ hg =>
      dualMaximizer_certificate hΩ hψb hgb hZ hmax hψ hmin hg⟩

/-- **Corollary 6.2** (`cor:zero_collision_minimizers`), zero-energy minimizers: on a bounded
connected domain, for the lifting `ψ_b = q`, a polynomial `α/2 (x² + y²) + βx + γy + δ`, the
minima of `J` on `𝒜` and of `𝒥` on `ℬ` are `0`, attained at `q`; the minimizers in both classes
are exactly the functions of `q + 𝒦₀`, all of which lie in `𝒜`; so `q` is the unique minimizer
(up to equality a.e.) when `Ω` is not a disk, and on the disk `B_R(c)` the minimizers are
`q + t q₀`, `t ∈ ℝ`. The paper assumes `Ω` Lipschitz; the statement uses that only through
`hext`, as in Proposition 4.2. -/
theorem zeroCollision_minimizers {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hext : frontier Ω ⊆ closure (interior Ωᶜ)) (α β γ δ : ℝ) :
    ((kernelPoly α β γ δ ∈ classA Ω (kernelPoly α β γ δ) ∧
      energyA Ω (kernelPoly α β γ δ) = 0 ∧
      kernelPoly α β γ δ ∈ classB Ω (kernelPoly α β γ δ) ∧
      energyB Ω (kernelPoly α β γ δ) = 0) ∧
    (∀ ψ ∈ classA Ω (kernelPoly α β γ δ), 0 ≤ energyA Ω ψ) ∧
    (∀ ψ ∈ classA Ω (kernelPoly α β γ δ),
      energyA Ω ψ = 0 ↔ (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel Ω) ∧
    (∀ ψ ∈ classB Ω (kernelPoly α β γ δ),
      energyB Ω ψ = 0 ↔ (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel Ω) ∧
    (∀ ψ, (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel Ω →
      ψ ∈ classA Ω (kernelPoly α β γ δ))) ∧
    ((∀ c R, 0 < R → Ω ≠ euclDisk c R) →
      (∀ ψ ∈ classA Ω (kernelPoly α β γ δ),
        energyA Ω ψ = 0 ↔ ψ =ᵐ[volume.restrict Ω] kernelPoly α β γ δ) ∧
      (∀ ψ ∈ classB Ω (kernelPoly α β γ δ),
        energyB Ω ψ = 0 ↔ ψ =ᵐ[volume.restrict Ω] kernelPoly α β γ δ)) ∧
    ∀ c R, 0 < R → Ω = euclDisk c R →
      (∀ ψ ∈ classA Ω (kernelPoly α β γ δ), energyA Ω ψ = 0 ↔
        ∃ t : ℝ, ψ =ᵐ[volume.restrict Ω]
          fun p => kernelPoly α β γ δ p + t * diskGenerator c R p) ∧
      (∀ ψ ∈ classB Ω (kernelPoly α β γ δ), energyB Ω ψ = 0 ↔
        ∃ t : ℝ, ψ =ᵐ[volume.restrict Ω]
          fun p => kernelPoly α β γ δ p + t * diskGenerator c R p) := by
  refine ⟨zeroEnergy_minimizers hΩ hb α β γ δ,
    fun hnd => zeroEnergy_unique_of_not_disk hΩ hb hc hext hnd α β γ δ, ?_⟩
  rintro c R hR rfl
  exact zeroEnergy_disk c hR α β γ δ

/-- **Proposition 6.3** (`prop:nonuniqueness`), non-uniqueness on the square `(0,1)²`: with the
lifting `ψ_b = xy`, every `ψ_a = xy + a sin(πx) sin(πy)`, `0 ≤ a ≤ π⁻²`, lies in `𝒜_{xy}` and in
`ℬ_{xy}`, minimizes `J` on `𝒜_{xy}` and `𝒥` on `ℬ_{xy}`, and both minima are `2/π`; and distinct
`a` give distinct stream functions and distinct local collision intensities on the square. -/
theorem squareFamily_nonuniqueness :
    (∀ a : ℝ, 0 ≤ a → a ≤ (π ^ 2)⁻¹ →
      squareFamily a ∈ classA unitSquare (fun p => p.1 * p.2) ∧
      squareFamily a ∈ classB unitSquare (fun p => p.1 * p.2) ∧
      (∀ χ ∈ classA unitSquare (fun p => p.1 * p.2),
        energyA unitSquare (squareFamily a) ≤ energyA unitSquare χ) ∧
      (∀ χ ∈ classB unitSquare (fun p => p.1 * p.2),
        energyB unitSquare (squareFamily a) ≤ energyB unitSquare χ) ∧
      energyA unitSquare (squareFamily a) = 2 / π ∧
      energyB unitSquare (squareFamily a) = ENNReal.ofReal (2 / π)) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ (π ^ 2)⁻¹ → 0 ≤ b → b ≤ (π ^ 2)⁻¹ → a ≠ b →
      (∃ p ∈ unitSquare, squareFamily a p ≠ squareFamily b p) ∧
      ∃ p ∈ unitSquare, intensity (squareFamily a) p ≠ intensity (squareFamily b) p :=
  ⟨fun _a h₀ h₁ => squareFamily_isMin h₀ h₁,
    fun _a _b ha₀ ha₁ hb₀ hb₁ hab => squareFamily_injective ha₀ ha₁ hb₀ hb₁ hab⟩

end CrowdCollision
