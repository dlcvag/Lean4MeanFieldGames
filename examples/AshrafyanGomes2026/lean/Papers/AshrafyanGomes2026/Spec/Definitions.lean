/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The definitions of the challenge

An identical copy, in the same order, of every definition of the challenge
`Challenges.Papers.AshrafyanGomes2026.MainTheorems`, for the proofs to use. Keeping the order
keeps the names of the auxiliary declarations Lean generates, which the comparison with the
challenge also checks. Don't edit one file without the other.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory
open scoped ContDiff NNReal

/-! ## Assumption A1 and the influx (Section 3) -/

/-- Assumption A1 (`ass:local_regularity`, line 424): `v ∈ C^{1,α}_loc(Ω; ℝ²)`,
`m ∈ C^{0,1}_loc(Ω)`, `m ≥ 0`, `0 < α ≤ 1`, read on compact subsets of `Ω` (see
`CONVENTIONS.md` in the package). Note that `holder` and `lipschitz` ask for a constant on
every compact
`K ⊆ Ω`, not one constant on all of `Ω`. -/
structure LocalRegularity (Ω : Set (ℝ × ℝ)) (m : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ) (α : ℝ≥0) :
    Prop where
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  contDiffOn : ContDiffOn ℝ 1 v Ω
  holder : ∀ K ⊆ Ω, IsCompact K → ∃ C, HolderOnWith C α (fderiv ℝ v) K
  lipschitz : ∀ K ⊆ Ω, IsCompact K → ∃ C, LipschitzOnWith C m K
  nonneg : ∀ x ∈ Ω, 0 ≤ m x

/-- The unit vector `e(θ) = (cos θ, sin θ)` of equation `etheta` (line 390), as a point of the
plane `ℝ × ℝ`. -/
def ePlane (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

/-- The Euclidean inner product `a · b = a₁ b₁ + a₂ b₂` on `ℝ × ℝ`. -/
def dotPlane (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

/-- The influx `F_r(x) = ∫_{∂B_r(x)} m(y) (-(v(y) - v(x)) · ν(y))⁺ ds` of line 438, written in the
parametrization `y = x + r e(θ)`, `ν(y) = e(θ)`, `ds = r dθ`, `θ ∈ [0, 2π]` of lines 388–391,
with `a⁺ = max {a, 0}` (line 383). -/
def influx (m : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π,
    m (x + r • ePlane θ) * max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r

/-- The angular integral `∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ` of `eq:Fr_asymptotics`, with
`a⁻ = max {-a, 0}` (line 383). -/
def influxDensity (v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0

/-! ## The collision integral (Section 3) -/

/-- The unit vector `e(θ) = (cos θ, sin θ)`, equation `etheta`, line 390.
A vector of `Fin 2 → ℝ`, unlike `ePlane`, which is a point of `ℝ × ℝ`. -/
def unitVec (θ : ℝ) : Fin 2 → ℝ := ![cos θ, sin θ]

open Matrix in
/-- The collision integral `I(A) = ∫₀^{2π} (e(θ)ᵀ A e(θ))⁻ dθ`, line 513, where
`a⁻ = max {-a, 0}` (line 383). -/
def collisionIntegral (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, max (-(unitVec θ ⬝ᵥ (A *ᵥ unitVec θ))) 0

/-- The symmetric velocity gradient `A[ψ]` of `D^⊥ψ`, line 652, written in terms of the second
derivatives `ψ_xx = h₁₁`, `ψ_xy = h₁₂`, `ψ_yy = h₂₂`. -/
def symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h₁₂, (h₂₂ - h₁₁) / 2; (h₂₂ - h₁₁) / 2, -h₁₂]

/-! ## Derivatives, `TD²` and the dense energy (Sections 4 and 6) -/

/-- The partial derivative `∂_x f`. -/
def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- The partial derivative `∂_y f`. -/
def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- `TD²ψ = (2ψ_xy, ψ_xx - ψ_yy)`, equation `eq:TD2_definition_dense`, line 700. -/
def TD2 (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * dx (dy ψ) p, dx (dx ψ) p - dy (dy ψ) p)

/-- The Euclidean norm of a vector of `ℝ²`. -/
def euclNorm (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

/-- The local collision intensity of the dense flow `D^⊥ψ`, `𝒞 = π⁻¹ |TD²ψ|` (lines 497 and
709). -/
def intensity (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := π⁻¹ * euclNorm (TD2 ψ p)

/-- The dense collision energy `J[ψ] = π⁻¹ ∫_Ω |TD²ψ|`, equation `eq:dense_energy_TD2`. -/
def denseEnergy (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) : ℝ := ∫ p in Ω, intensity ψ p

/-! ## Test functions, Sobolev spaces and the kernel of `TD²` (Section 4) -/

/-- `φ ∈ C_c^∞(Ω)`: a smooth function with compact support inside `Ω`. -/
def IsTestFn (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `(g₁, g₂)` is the weak gradient of `u` on `Ω`. -/
def HasWeakGrad (Ω : Set (ℝ × ℝ)) (u g₁ g₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ, IsTestFn Ω φ →
    ∫ p in Ω, u p * dx φ p = -∫ p in Ω, g₁ p * φ p ∧
    ∫ p in Ω, u p * dy φ p = -∫ p in Ω, g₂ p * φ p

/-- `u ∈ W^{1,1}(Ω)`. -/
def MemW11 (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ HasWeakGrad Ω u g₁ g₂

/-- `u ∈ W^{1,1}_0(Ω)`, the closure of `C_c^∞(Ω)` in `W^{1,1}(Ω)` (owner's ruling, 29 November
2026; the paper's "zero trace", line 199): some `φₙ ∈ C_c^∞(Ω)` converge to `u` in `L¹(Ω)` and
their gradients to some `(g₁, g₂)` in `L¹(Ω)`. -/
def MemW110 (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧
    ∃ φ : ℕ → ℝ × ℝ → ℝ, (∀ n, IsTestFn Ω (φ n)) ∧
      Filter.Tendsto (fun n => ∫ p in Ω,
        (|φ n p - u p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|)) Filter.atTop (nhds 0)

/-- `TD²u = 0` in distributions on `Ω`: `∫_Ω u ∂_{xy}φ = 0` and `∫_Ω u (∂_{xx} - ∂_{yy})φ = 0`
for every `φ ∈ C_c^∞(Ω)`. -/
def TD2VanishesOn (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ, IsTestFn Ω φ →
    ∫ p in Ω, u p * dx (dy φ) p = 0 ∧ ∫ p in Ω, u p * (dx (dx φ) p - dy (dy φ) p) = 0

/-- The polynomials `α/2 (x² + y²) + βx + γy + δ` of equation `eq:dense_distributional_kernel`. -/
def kernelPoly (α β γ δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  α / 2 * (p.1 ^ 2 + p.2 ^ 2) + β * p.1 + γ * p.2 + δ

/-- The zero-trace kernel `𝒦₀ = {q ∈ W^{1,1}_0(Ω) : TD²q = 0}`, equation
`eq:dense_zero_trace_kernel`. -/
def zeroTraceKernel (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ → ℝ) :=
  {q | MemW110 Ω q ∧ TD2VanishesOn Ω q}

/-- The open Euclidean disk with centre `c` and radius `R`.
It is a Euclidean disk, not a ball of the sup norm of `ℝ × ℝ`. -/
def euclDisk (c : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < R ^ 2}

/-- The generator `q₀ = ((x - x₀)² + (y - y₀)² - R²)/2`, equation
`eq:dense_disk_kernel_generator`. -/
def diskGenerator (c : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 - R ^ 2) / 2

/-! ## The admissible classes and energies (Sections 4 and 5) -/

/-- The pairing `⟨TD²ψ, Φ⟩ = ∫_Ω ψ (2∂_{xy}Φ₁ + (∂_{xx} - ∂_{yy})Φ₂)` (line 1112). -/
def TD2Pairing (Ω : Set (ℝ × ℝ)) (ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in Ω, ψ p * (2 * dx (dy Φ₁) p + (dx (dx Φ₂) p - dy (dy Φ₂) p))

/-- `TD²ψ ∈ L¹(Ω; ℝ²)`, with density `(g₁, g₂)`. -/
def HasTD2Density (Ω : Set (ℝ × ℝ)) (ψ g₁ g₂ : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧
    ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω ψ Φ₁ Φ₂ = ∫ p in Ω, (g₁ p * Φ₁ p + g₂ p * Φ₂ p)

/-- The admissible class `𝒜` with lifting `ψ_b`, equation `eq:unrelaxed_class_A`. -/
def classA (Ω : Set (ℝ × ℝ)) (ψb : ℝ × ℝ → ℝ) : Set (ℝ × ℝ → ℝ) :=
  {ψ | MemW11 Ω ψ ∧ (∃ g₁ g₂, HasTD2Density Ω ψ g₁ g₂) ∧ MemW110 Ω (fun p => ψ p - ψb p)}

open Classical in
/-- The dense energy `J[ψ] = π⁻¹ ∫_Ω |TD²ψ|` of `ψ` with `TD²ψ ∈ L¹`, through a density of `TD²ψ`
(which is unique a.e.); `0` when `TD²ψ ∉ L¹`, where it is not used. -/
def energyA (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) : ℝ :=
  if h : ∃ g : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), HasTD2Density Ω ψ g.1 g.2 then
    π⁻¹ * ∫ p in Ω, √((Classical.choose h).1 p ^ 2 + (Classical.choose h).2 p ^ 2)
  else 0

/-- `|TD²ψ|(Ω)`: the supremum of `⟨TD²ψ, Φ⟩` over `Φ ∈ C_c^∞(Ω; ℝ²)` with `|Φ| ≤ 1`. -/
def TD2Variation (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) : ENNReal :=
  ⨆ (Φ₁ : ℝ × ℝ → ℝ) (Φ₂ : ℝ × ℝ → ℝ) (_ : IsTestFn Ω Φ₁) (_ : IsTestFn Ω Φ₂)
    (_ : ∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1), ENNReal.ofReal (TD2Pairing Ω ψ Φ₁ Φ₂)

/-- The relaxed class `ℬ = {ψ ∈ W^{1,1}(Ω) : TD²ψ ∈ 𝓜(Ω; ℝ²), ψ - ψ_b ∈ W^{1,1}_0(Ω)}`, equation
`eq:relaxed_class_B`, with `TD²ψ ∈ 𝓜` read as `|TD²ψ|(Ω) < ∞`. -/
def classB (Ω : Set (ℝ × ℝ)) (ψb : ℝ × ℝ → ℝ) : Set (ℝ × ℝ → ℝ) :=
  {ψ | MemW11 Ω ψ ∧ TD2Variation Ω ψ < ⊤ ∧ MemW110 Ω (fun p => ψ p - ψb p)}

/-- The relaxed energy `𝒥[ψ] = π⁻¹ |TD²ψ|(Ω)`. -/
def energyB (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) : ENNReal :=
  ENNReal.ofReal π⁻¹ * TD2Variation Ω ψ

/-- The projection `P₀u = (∫_Ω u q₀ / ∫_Ω q₀²) q₀` onto `𝒦₀` on the disk `Ω = B_R(c)`, equation
`eq:dense_kernel_projection` (line 948). Off disks `P₀ = 0`.
Division by `0` is `0` in Lean, but the denominator is positive for `R > 0`. -/
def diskProj (c : ℝ × ℝ) (R : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ x in euclDisk c R, u x * diskGenerator c R x) /
    (∫ x in euclDisk c R, diskGenerator c R x ^ 2) * diskGenerator c R p

/-! ## The BD norm (Section 4) -/

/-- The pairing `⟨Ew, Σ⟩ = -∫_Ω w · div Σ` of the symmetric gradient of `w = (w₁, w₂)` with a
symmetric test field `Σ = (σ₁₁ σ₁₂; σ₁₂ σ₂₂)` (line 409). -/
def symGradPairing (Ω : Set (ℝ × ℝ)) (w₁ w₂ σ₁₁ σ₁₂ σ₂₂ : ℝ × ℝ → ℝ) : ℝ :=
  -∫ p in Ω, (w₁ p * (dx σ₁₁ p + dy σ₁₂ p) + w₂ p * (dx σ₁₂ p + dy σ₂₂ p))

/-- `|Ew|(Ω)`: the supremum of `⟨Ew, Σ⟩` over symmetric `Σ ∈ C_c^∞(Ω; ℝ^{2×2}_sym)` with
Frobenius norm `|Σ| ≤ 1` (line 415). -/
def symGradVariation (Ω : Set (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ → ℝ) : ENNReal :=
  ⨆ (σ₁₁ : ℝ × ℝ → ℝ) (σ₁₂ : ℝ × ℝ → ℝ) (σ₂₂ : ℝ × ℝ → ℝ) (_ : IsTestFn Ω σ₁₁)
    (_ : IsTestFn Ω σ₁₂) (_ : IsTestFn Ω σ₂₂)
    (_ : ∀ p, σ₁₁ p ^ 2 + 2 * σ₁₂ p ^ 2 + σ₂₂ p ^ 2 ≤ 1),
    ENNReal.ofReal (symGradPairing Ω w₁ w₂ σ₁₁ σ₁₂ σ₂₂)

/-- `‖w‖_{BD(Ω)} = ‖w‖_{L¹(Ω)} + |Ew|(Ω)` (line 416), with the Euclidean norm of `w`. -/
def bdNorm (Ω : Set (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ → ℝ) : ENNReal :=
  ENNReal.ofReal (∫ p in Ω, √(w₁ p ^ 2 + w₂ p ^ 2)) + symGradVariation Ω w₁ w₂

/-! ## The examples of Section 6 -/

/-- The open unit square `(0,1)²` of Section 6.3. -/
def unitSquare : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- The square family `ψ_a(x,y) = xy + a sin(πx) sin(πy)`, equation `eq:psi_a_nonunique`. -/
def squareFamily (a : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * p.2 + a * sin (π * p.1) * sin (π * p.2)

/-- The open disk `x² + y² < R²` (a Euclidean disk, not a ball of the sup norm). -/
def disk (R : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}

/-- The disk competitors `ψ_t = κxy + t xy (R² - x² - y²)` of Section 6.4. -/
def diskFamily (κ R t : ℝ) (p : ℝ × ℝ) : ℝ :=
  κ * p.1 * p.2 + t * p.1 * p.2 * (R ^ 2 - p.1 ^ 2 - p.2 ^ 2)

/-- The kernel generator `q₀ = (x² + y² - R²)/2` of the disk centred at the origin,
equation `eq:dense_disk_kernel_generator`. -/
def diskKernel (R : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2 - R ^ 2) / 2

/-- The annular sector `{r e(θ) : ρ < r < R, 0 < θ < α}` of Section 6.1. -/
def annularSector (ρ R α : ℝ) : Set (ℝ × ℝ) :=
  (fun q : ℝ × ℝ => (q.1 * cos q.2, q.1 * sin q.2)) '' (Set.Ioo ρ R ×ˢ Set.Ioo 0 α)

/-- A branch of the polar angle with values in `(α/2 - π, α/2 + π]`. For `0 < α < 2π` it is
smooth on a neighbourhood of the closed sector, as the paper requires (line 2187). -/
def sectorAngle (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  α / 2 + Complex.arg (⟨p.1, p.2⟩ * Complex.exp (-(α / 2 : ℝ) * Complex.I))

/-- The radial stream function `ψ_*(r e(θ)) = κθ` of Proposition 6.1. -/
def sectorStream (κ α : ℝ) (p : ℝ × ℝ) : ℝ := κ * sectorAngle α p

/-- The dual field `Z(r e(θ)) = (-cos 2θ, sin 2θ)` of the proof of Proposition 6.1. -/
def sectorField (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-cos (2 * sectorAngle α p), sin (2 * sectorAngle α p))

/-! ## Section 3, Lemma 3.1 -/

section
open Filter Topology NNReal

end

/-! ## Section 3, Proposition 3.2 and Remark 3.3 -/

section
open Matrix Polynomial

end

/-! ## Section 4.2, the dense energy density -/

section
open Matrix Polynomial

end

/-! ## Section 4.1, the kernel of `TD²` -/

/-! ## Section 4, equation (4.12), the BD norm -/

/-! ## Section 4.3, the normalization on a disk -/

/-! ## Section 6.1, radial flow in an annular sector -/

/-! ## Section 6.2, zero-energy minimizers -/

/-! ## Section 6.3, the square -/

/-! ## Section 6.4, the saddle flow on a disk -/

/-! ## The relaxed problem (Sections 4.3 and 5) -/

/-- The Euclidean plane `ℝ²`, the value space of vector measures, whose norm is Euclidean. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point `(x, y)` of `ℝ × ℝ` as a point of the Euclidean plane. -/
def toPlane (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]

/-- `Ω` has a Lipschitz boundary: near each point `x` of its boundary, after a rigid motion `e` of
the Euclidean plane, `Ω` is the region strictly above the graph of a Lipschitz function `φ`
(Assumption A2, `ass:dense_boundary`, line 612). This is the library's
`AnalysisBase.Domains.HasLipschitzBoundary` in the plane, written for `ℝ × ℝ` through `toPlane`. -/
def HasLipschitzBoundary (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ),
    LipschitzWith L φ ∧ 0 < r ∧
      e '' (toPlane '' Ω ∩ Metric.ball (toPlane x) r) =
        {y : Plane | φ (y 1) < y 0} ∩ e '' Metric.ball (toPlane x) r

/-- Assumptions A2 and A3 (`ass:dense_boundary`, line 612, and `ass:dense_lifting`, line 726),
with the boundary data given by its lifting `ψ_b` (see `CONVENTIONS.md`): `Ω` is a bounded, simply
connected open set with Lipschitz boundary, and `ψ_b ∈ W^{1,1}(Ω)` has `TD²ψ_b ∈ L¹`, so that
`ψ_b ∈ 𝒜`. -/
structure DenseAssumptions (Ω : Set (ℝ × ℝ)) (ψb : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  connected : IsConnected Ω
  simplyConnected : SimplyConnectedSpace Ω
  lipschitz : HasLipschitzBoundary Ω
  lifting : ψb ∈ classA Ω ψb

open Classical in
/-- The projection `P₀` of equation `eq:dense_kernel_projection` (line 948) on any `Ω`: `diskProj`
when `Ω` is the disk `B_R(c)` with `R > 0`, and `0` otherwise. -/
def kernelProj (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if h : ∃ cR : (ℝ × ℝ) × ℝ, 0 < cR.2 ∧ Ω = euclDisk cR.1 cR.2 then
    diskProj (Classical.choose h).1 (Classical.choose h).2 u p
  else 0

/-- `ψₙ → ψ` in `W^{1,1}(Ω)`: every `ψₙ` and `ψ` lie in `W^{1,1}(Ω)`, with weak gradients
`(g₁ₙ, g₂ₙ)` and `(h₁, h₂)` such that `‖ψₙ - ψ‖_{L¹} + ‖Dψₙ - Dψ‖_{L¹} → 0`. -/
def TendstoW11 (Ω : Set (ℝ × ℝ)) (ψs : ℕ → ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∃ (g₁ g₂ : ℕ → ℝ × ℝ → ℝ) (h₁ h₂ : ℝ × ℝ → ℝ),
    (IntegrableOn ψ Ω ∧ IntegrableOn h₁ Ω ∧ IntegrableOn h₂ Ω ∧ HasWeakGrad Ω ψ h₁ h₂) ∧
    (∀ n, IntegrableOn (ψs n) Ω ∧ IntegrableOn (g₁ n) Ω ∧ IntegrableOn (g₂ n) Ω ∧
      HasWeakGrad Ω (ψs n) (g₁ n) (g₂ n)) ∧
    Filter.Tendsto
      (fun n => ∫ p in Ω, (|ψs n p - ψ p| + |g₁ n p - h₁ p| + |g₂ n p - h₂ p|))
      Filter.atTop (nhds 0)

/-- The pairing `∫ Φ · dμ` of a field `Φ = (Φ₁, Φ₂)` with a vector measure `μ` with values in the
plane. -/
def measurePairing (μ : VectorMeasure (ℝ × ℝ) Plane) (Φ₁ Φ₂ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ᵛ p, Φ₁ p ∂•μ) 0 + (∫ᵛ p, Φ₂ p ∂•μ) 1

/-- The finite vector measure `μ`, with no mass outside `Ω`, represents the distribution `TD²ψ`
on `Ω`: `⟨TD²ψ, Φ⟩ = ∫ Φ · dμ` for every test field `Φ`. This is the paper's
`TD²ψ ∈ 𝓜(Ω; ℝ²)` (line 1103), with `|TD²ψ|(Ω)` the total variation of `μ`, which is Euclidean. -/
def RepresentsTD2 (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) (μ : VectorMeasure (ℝ × ℝ) Plane) : Prop :=
  μ.variation Set.univ < ⊤ ∧ μ.variation Ωᶜ = 0 ∧
    ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ → TD2Pairing Ω ψ Φ₁ Φ₂ = measurePairing μ Φ₁ Φ₂

/-- Weak-* convergence `TD²ψₙ ⇀* TD²ψ` in `𝓜(Ω; ℝ²) = C₀(Ω; ℝ²)*` (lines 400–401): the vector
measures `μₙ` representing `TD²ψₙ` have uniformly bounded total variations `|TD²ψₙ|(Ω)`, and
converge to the vector measure `μ` representing `TD²ψ` when tested against continuous fields with
compact support in `Ω`. Since `C_c(Ω; ℝ²)` is dense in `C₀(Ω; ℝ²)`, the bound makes this
equivalent to testing against all of `C₀(Ω; ℝ²)`; conversely weak-* convergence implies the bound
by uniform boundedness. -/
def TD2WeakStar (Ω : Set (ℝ × ℝ)) (ψs : ℕ → ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∃ (μs : ℕ → VectorMeasure (ℝ × ℝ) Plane) (μ : VectorMeasure (ℝ × ℝ) Plane),
    (∀ n, RepresentsTD2 Ω (ψs n) (μs n)) ∧ RepresentsTD2 Ω ψ μ ∧
    (∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C) ∧
    ∀ Φ₁ Φ₂ : ℝ × ℝ → ℝ, Continuous Φ₁ → Continuous Φ₂ → HasCompactSupport Φ₁ →
      HasCompactSupport Φ₂ → tsupport Φ₁ ⊆ Ω → tsupport Φ₂ ⊆ Ω →
        Filter.Tendsto (fun n => measurePairing (μs n) Φ₁ Φ₂) Filter.atTop
          (nhds (measurePairing μ Φ₁ Φ₂))

/-- The relaxation `J_rel[ψ]` of `J` on `𝒜` for strong `W^{1,1}` convergence,
equation `eq:J_rel_definition` (line 1665), with `inf ∅ = +∞`. -/
def relaxEnergy (Ω : Set (ℝ × ℝ)) (ψb ψ : ℝ × ℝ → ℝ) : ENNReal :=
  ⨅ (ψs : ℕ → ℝ × ℝ → ℝ) (_ : ∀ k, ψs k ∈ classA Ω ψb) (_ : TendstoW11 Ω ψs ψ),
    Filter.liminf (fun k => ENNReal.ofReal (energyA Ω (ψs k))) Filter.atTop

open Classical in
/-- `𝒥̄[ψ]`: `𝒥[ψ]` on `ℬ` and `+∞` off it (line 1683). -/
def extEnergyB (Ω : Set (ℝ × ℝ)) (ψb ψ : ℝ × ℝ → ℝ) : ENNReal :=
  if ψ ∈ classB Ω ψb then energyB Ω ψ else ⊤

/-- The admissible variations `𝒱₀ = {h ∈ W^{1,1}_0(Ω) : TD²h ∈ L¹(Ω; ℝ²)}` (line 1803). -/
def admissibleVariations (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ → ℝ) :=
  {h | MemW110 Ω h ∧ ∃ g₁ g₂, HasTD2Density Ω h g₁ g₂}

/-- `Z = (Z₁, Z₂) ∈ 𝒵` (line 1808): `Z ∈ L^∞(Ω; ℝ²)` with `|Z| ≤ 1` a.e. in `Ω` and
`∫_Ω Z · TD²h = 0` for every `h ∈ 𝒱₀`, with `TD²h` given by any of its densities. -/
def IsDualField (Ω : Set (ℝ × ℝ)) (Z₁ Z₂ : ℝ × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable Z₁ (volume.restrict Ω) ∧ AEStronglyMeasurable Z₂ (volume.restrict Ω) ∧
    (∀ᵐ p ∂(volume.restrict Ω), Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1) ∧
    ∀ h ∈ admissibleVariations Ω, ∀ g₁ g₂, HasTD2Density Ω h g₁ g₂ →
      ∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p) = 0

/-- The outward unit normal given by a graph chart `(e, φ)`: at a point `y` of the plane, the unit
vector `(-1, φ'(s)) / √(1 + φ'(s)²)` in chart coordinates, `s = (e y)₁`, rotated back by the
linear part of `e`. This is the library's `AnalysisBase.Domains.LipschitzChart.outwardNormal` in
the plane. Where `φ` is not differentiable, `φ' = 0` in Lean and the value is `e⁻¹(-1, 0)`; those
`s` form a null set, since `φ` is Lipschitz. -/
def chartNormal (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (y : Plane) : Plane :=
  e.linearIsometryEquiv.symm
    ((√(1 + deriv φ ((e y) 1) ^ 2))⁻¹ • !₂[-1, deriv φ ((e y) 1)])

/-- Arclength `ds` on the plane: the one-dimensional Hausdorff measure of the Euclidean plane,
which on a rectifiable curve is its length measure (the library's `surfaceHausdorff 1`, whose
normalizing factor is `1`). -/
def arclength : Measure Plane := Measure.hausdorffMeasure 1

/-- `ν` is an outward unit normal of `Ω` on its boundary `Γ`: `ν` is measurable and, for every
graph chart `(e, φ)` fitting `Ω` near a boundary point as in `HasLipschitzBoundary`, it equals the
chart's normal at arclength-almost every point of `Γ` in the chart ball. This is the library's
`AnalysisBase.Domains.IsOutwardNormal` in the plane. -/
def IsOutwardNormal (Ω : Set (ℝ × ℝ)) (ν : Plane → Plane) : Prop :=
  Measurable ν ∧ ∀ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ) (x : ℝ × ℝ),
    LipschitzWith L φ → 0 < r →
    e '' (toPlane '' Ω ∩ Metric.ball (toPlane x) r) =
      {y : Plane | φ (y 1) < y 0} ∩ e '' Metric.ball (toPlane x) r →
    ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))),
      y ∈ Metric.ball (toPlane x) r → ν y = chartNormal e φ y

end CrowdCollision
