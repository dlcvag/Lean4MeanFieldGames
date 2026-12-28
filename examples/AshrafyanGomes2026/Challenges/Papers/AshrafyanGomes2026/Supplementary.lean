/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Supplementary challenge: the further results of Ashrafyan and Gomes (2026)

The paper's headline results are the challenge `Challenges.Papers.AshrafyanGomes2026.MainTheorems`.
This file states, with the same definitions, the paper's further results that the formalization
also checks, each proved as the theorem of the same name under `lean/`, with the same statement
(`python3 tools/mfg.py verify-paper AshrafyanGomes2026`):

* Remark 3.3, and the identities and claims of the running text of Section 4.2;
* equation (4.12), Example 4.3, Claim 1 (`cl:fixed_trace_compactness`), the assertion of
  Proposition 4.4 that `P₀` is a continuous linear projection, equation (4.16) and Remark 4.5;
* Section 5.1 (`𝒥 = J` on `𝒜`, the reading of `TD²ψ ∈ 𝓜(Ω; ℝ²)`, `𝒜 ⊂ ℬ`, the Lebesgue
  decomposition), Lemma 5.1, Proposition 5.2 and Corollary 5.3;
* Proposition 6.1 for either sign of `κ`, and the saddle flow on a disk of Section 6.4.

Every definition is identical to its copy in `Spec/` and in the headline challenge. The conventions
are those of the headline challenge: see `CONVENTIONS.md` in the package.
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

/-! ## Section 3, Remark 3.3 -/

section
open Matrix Polynomial

/-- Remark 3.3, `rem:traceless_collision_integral`, line 579: for a traceless symmetric matrix,
`I(A) = 2 √(-det A)`. -/
theorem collisionIntegral_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (htr : A.trace = 0) :
    collisionIntegral A = 2 * √(-A.det) := by
  sorry

end

/-! ## Section 4.2, the dense energy density -/

section
open Matrix Polynomial

/-- Line 664: `A[ψ]` is traceless with eigenvalues `±λ`,
`λ = √(ψ_xy² + (ψ_xx - ψ_yy)² / 4)`. -/
theorem charpoly_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
    (symVelGrad h₁₁ h₁₂ h₂₂).charpoly =
      (X - C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4)) * (X + C √(h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2 / 4)) := by
  sorry

/-- Line 679: `∫₀^{2π} (e(θ)ᵀ A[ψ] e(θ))⁻ dθ = 2λ = √(4ψ_xy² + (ψ_xx - ψ_yy)²) = |TD²ψ|`,
the integrand of the dense energy `eq:dense_energy_original`. -/
theorem collisionIntegral_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
    collisionIntegral (symVelGrad h₁₁ h₁₂ h₂₂) = √(4 * h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2) := by
  sorry

/-- Lines 714 and 919: the Frobenius norm of `E(D^⊥ψ) = A[ψ]` is `|TD²ψ| / √2`, the identity
behind `J = (√2/π) ∫ |E(D^⊥ψ)|` and `eq:dense_BD_norm`. -/
theorem sum_sq_symVelGrad (h₁₁ h₁₂ h₂₂ : ℝ) :
    ∑ i, ∑ j, symVelGrad h₁₁ h₁₂ h₂₂ i j ^ 2 = (4 * h₁₂ ^ 2 + (h₁₁ - h₂₂) ^ 2) / 2 := by
  sorry

/-- Lines 486–503 and 641–681, the reduction of the total collision functional: for `ψ ∈ C²(Ω)`
and the dense velocity `v = D^⊥ψ = (ψ_y, -ψ_x)`, the symmetric part `½(Dv + Dvᵀ)` of the
Jacobian of `v` is `A[ψ]`, and `∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ = |TD²ψ(x)|`. -/
theorem influxDensity_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {x : ℝ × ℝ} (hx : x ∈ Ω) :
    (let v : ℝ × ℝ → ℝ × ℝ := fun p => (dy ψ p, -dx ψ p)
      let Dv : Matrix (Fin 2) (Fin 2) ℝ :=
        !![dx (fun p => (v p).1) x, dy (fun p => (v p).1) x;
          dx (fun p => (v p).2) x, dy (fun p => (v p).2) x]
      (1 / 2 : ℝ) • (Dv + Dvᵀ) = symVelGrad (dx (dx ψ) x) (dx (dy ψ) x) (dy (dy ψ) x)) ∧
    influxDensity (fun p => (dy ψ p, -dx ψ p)) x = euclNorm (TD2 ψ x) := by
  sorry

/-- Equations `eq:total_collision` (line 501) and `eq:dense_energy_original` (line 687): in the
dense regime `m ≡ 1`, `v = D^⊥ψ`, the total collision functional
`𝒞_Ω = ∫_Ω m(x) (m(x)/π) ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ dx` is finite and equal to `J[ψ]`, for
`Ω` bounded and `ψ ∈ C²(Ω̄)` (line 641), read as `C²` on an open neighbourhood of `Ω̄`. -/
theorem totalCollision_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U)
    {m : ℝ × ℝ → ℝ} (hm : ∀ x ∈ Ω, m x = 1) :
    IntegrableOn
        (fun x => m x * (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x)) Ω ∧
      ∫ x in Ω, m x * (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x) =
        denseEnergy Ω ψ := by
  sorry

/-- Line 713: `J[ψ] = (√2/π) ∫_Ω |E(D^⊥ψ)|`, both finite, for `Ω` bounded and `ψ ∈ C²(Ω̄)`
(line 641), read as `C²` on an open neighbourhood of `Ω̄`, where `E(D^⊥ψ)` is the symmetric part
of the Jacobian of `D^⊥ψ = (ψ_y, -ψ_x)` and `|·|` is the Frobenius norm. -/
theorem denseEnergy_eq_symGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U) :
    let Dv : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
      !![dx (dy ψ) x, dy (dy ψ) x; dx (fun p => -dx ψ p) x, dy (fun p => -dx ψ p) x]
    IntegrableOn (intensity ψ) Ω ∧
      denseEnergy Ω ψ =
        ∫ x in Ω, √2 / π * √(∑ i, ∑ j, ((1 / 2 : ℝ) • (Dv x + (Dv x)ᵀ)) i j ^ 2) := by
  sorry

open Filter Topology in
/-- Section 4.2, lines 645–648 of the revision of 21 December 2026: for `m ≡ 1` and
`v = D^⊥ψ = (ψ_y, -ψ_x)` with `ψ ∈ C²(Ω)`, the limit of Lemma 3.1 holds without Assumption A1:
`F_r(x) / (π r²) → m(x)/π ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ` as `r ↓ 0`. -/
theorem tendsto_influx_div_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {m : ℝ × ℝ → ℝ} (hm : ∀ x ∈ Ω, m x = 1) {x : ℝ × ℝ}
    (hx : x ∈ Ω) :
    Tendsto (fun r => influx m (fun p => (dy ψ p, -dx ψ p)) x r / (π * r ^ 2)) (𝓝[>] 0)
      (𝓝 (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x)) := by
  sorry

end

/-! ## Section 4, equation (4.12), the BD norm -/

/-- **Equation (4.12)** (`eq:dense_BD_norm`, line 919): for `ψ ∈ W^{1,1}(Ω)` with weak gradient
`(g₁, g₂)`, the field `D^⊥ψ = (g₂, -g₁)` has `|E(D^⊥ψ)|(Ω) = 2^{-1/2} |TD²ψ|(Ω)`, hence
`‖D^⊥ψ‖_{BD} = ‖Dψ‖_{L¹} + 2^{-1/2} |TD²ψ|(Ω)`; in particular `D^⊥ψ ∈ BD(Ω)` when
`TD²ψ ∈ 𝓜(Ω; ℝ²)`. -/
theorem bdNorm_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ g₁ g₂ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ Ω) (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hg : HasWeakGrad Ω ψ g₁ g₂) :
    symGradVariation Ω g₂ (fun p => -g₁ p) = ENNReal.ofReal (1 / √2) * TD2Variation Ω ψ ∧
    bdNorm Ω g₂ (fun p => -g₁ p) =
      ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) +
        ENNReal.ofReal (1 / √2) * TD2Variation Ω ψ := by
  sorry

/-! ## Section 4.3, the normalization on a disk -/

/-- **Example 4.3** (`ex:dense_disk_kernel`, line 926): on a disk, for a lifting `ψ_b` with
`ψ_b ∈ W^{1,1}` and `TD²ψ_b ∈ L¹`, the functions `ψ_n = ψ_b + n q₀` lie in `𝒜`, have
`J[ψ_n] = J[ψ_b]`, and `‖ψ_n‖_{L¹} → ∞` (hence `‖ψ_n‖_{W^{1,1}} → ∞`). -/
theorem disk_coercivity_failure (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb : ℝ × ℝ → ℝ}
    (hψb : MemW11 (euclDisk c R) ψb) (hTD : ∃ g₁ g₂, HasTD2Density (euclDisk c R) ψb g₁ g₂) :
    (∀ n : ℕ, (fun p => ψb p + n * diskGenerator c R p) ∈ classA (euclDisk c R) ψb ∧
      energyA (euclDisk c R) (fun p => ψb p + n * diskGenerator c R p) =
        energyA (euclDisk c R) ψb) ∧
    Filter.Tendsto (fun n : ℕ => ∫ p in euclDisk c R, |ψb p + n * diskGenerator c R p|)
      Filter.atTop Filter.atTop := by
  sorry

/-- The claim `cl:fixed_trace_compactness` of the revision of 21 December 2026 (lines 954–962):
on a bounded Lipschitz domain, functions `uₙ ∈ W^{1,1}(Ω)` with the same trace
(`uₙ - uₘ ∈ W^{1,1}_0(Ω)`), `TD²uₙ ∈ 𝓜(Ω; ℝ²)` and `‖Duₙ‖_{L¹} + |TD²uₙ|(Ω)` bounded have a
subsequence that converges strongly in `W^{1,1}(Ω)`. The bound is written as two bounds, `M` on
`|TD²uₙ|(Ω)` and `C` on `‖Duₙ‖_{L¹}` for some weak gradient, which is the same condition. -/
theorem fixedTrace_compactness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {us : ℕ → ℝ × ℝ → ℝ} (hu : ∀ n, MemW11 Ω (us n))
    (htr : ∀ n m, MemW110 Ω (fun p => us n p - us m p)) {M : ENNReal} (hM : M < ⊤)
    (hT : ∀ n, TD2Variation Ω (us n) ≤ M) {C : ℝ}
    (hg : ∀ n, ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ HasWeakGrad Ω (us n) g₁ g₂ ∧
      ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u, TendstoW11 Ω (fun n => us (φ n)) u := by
  sorry

/-- **Proposition 4.4**, the first assertion (`prop:dense_coercivity`, line 961): on a bounded
connected Lipschitz domain, `P₀ : W^{1,1}(Ω) → 𝒦₀` is a continuous linear projection. `P₀` is
linear on `L¹(Ω)`, takes its values in `𝒦₀`, is the identity on `𝒦₀` up to equality a.e., and
`‖P₀u‖_{W^{1,1}} ≤ C ‖u‖_{L¹}`, where the norm is `‖v‖_{L¹} + ‖Dv‖_{L¹}` with `Dv` any integrable
weak gradient. -/
theorem kernelProj_isProjection {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    (∀ u v, IntegrableOn u Ω → IntegrableOn v Ω → ∀ a b : ℝ,
      kernelProj Ω (fun p => a * u p + b * v p) =
        fun p => a * kernelProj Ω u p + b * kernelProj Ω v p) ∧
    (∀ u, kernelProj Ω u ∈ zeroTraceKernel Ω) ∧
    (∀ q ∈ zeroTraceKernel Ω, kernelProj Ω q =ᵐ[volume.restrict Ω] q) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ u, IntegrableOn u Ω → ∀ g₁ g₂, IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (kernelProj Ω u) g₁ g₂ →
        ∫ p in Ω, (|kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤ C * ∫ p in Ω, |u p| := by
  sorry

/-- **Equation (4.16)** (`eq:dense_normalization_invariance`, line 1045), on the disk: if
`ψ ∈ W^{1,1}` and `ψ - ψ_b ∈ W^{1,1}_0`, then `ψ̂ = ψ - P₀ψ` has `ψ̂ - ψ_b ∈ W^{1,1}_0`,
`TD²ψ̂ = TD²ψ` and `P₀ψ̂ = 0`. -/
theorem diskNormalization_invariance (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 (euclDisk c R) ψ) (htr : MemW110 (euclDisk c R) (fun p => ψ p - ψb p)) :
    MemW110 (euclDisk c R) (fun p => (ψ p - diskProj c R ψ p) - ψb p) ∧
    (∀ Φ₁ Φ₂, IsTestFn (euclDisk c R) Φ₁ → IsTestFn (euclDisk c R) Φ₂ →
      TD2Pairing (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) Φ₁ Φ₂ =
        TD2Pairing (euclDisk c R) ψ Φ₁ Φ₂) ∧
    diskProj c R (fun p => ψ p - diskProj c R ψ p) = 0 := by
  sorry

/-- **Equation (4.16)**, the consequence (line 1056): `ψ ∈ 𝒜` gives `ψ̂ ∈ 𝒜` and `J[ψ̂] = J[ψ]`;
likewise `ψ ∈ ℬ` gives `ψ̂ ∈ ℬ` and `𝒥[ψ̂] = 𝒥[ψ]`. -/
theorem diskNormalization_energy (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb ψ : ℝ × ℝ → ℝ} :
    (ψ ∈ classA (euclDisk c R) ψb →
      (fun p => ψ p - diskProj c R ψ p) ∈ classA (euclDisk c R) ψb ∧
      energyA (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) = energyA (euclDisk c R) ψ) ∧
    (ψ ∈ classB (euclDisk c R) ψb →
      (fun p => ψ p - diskProj c R ψ p) ∈ classB (euclDisk c R) ψb ∧
      energyB (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) = energyB (euclDisk c R) ψ) := by
  sorry

/-- **Equation (4.16)** (`eq:dense_normalization_invariance`, line 1045) on any `Ω`: if
`ψ ∈ W^{1,1}` and `ψ - ψ_b ∈ W^{1,1}_0`, then `ψ̂ = ψ - P₀ψ` has `ψ̂ - ψ_b ∈ W^{1,1}_0`,
`TD²ψ̂ = TD²ψ` and `P₀ψ̂ = 0`; and when `Ω` is not a disk the normalization is the identity
(line 1051). -/
theorem normalization_invariance {Ω : Set (ℝ × ℝ)} {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 Ω ψ) (htr : MemW110 Ω (fun p => ψ p - ψb p)) :
    MemW110 Ω (fun p => (ψ p - kernelProj Ω ψ p) - ψb p) ∧
    (∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω (fun p => ψ p - kernelProj Ω ψ p) Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂) ∧
    kernelProj Ω (fun p => ψ p - kernelProj Ω ψ p) = 0 ∧
    ((∀ c R, 0 < R → Ω ≠ euclDisk c R) → (fun p => ψ p - kernelProj Ω ψ p) = ψ) := by
  sorry

/-- **Equation (4.16)**, the consequence (line 1049), on any open `Ω`: `ψ ∈ 𝒜` gives `ψ̂ ∈ 𝒜` and
`J[ψ̂] = J[ψ]`; likewise `ψ ∈ ℬ` gives `ψ̂ ∈ ℬ` and `𝒥[ψ̂] = 𝒥[ψ]`. -/
theorem normalization_energy {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ} :
    (ψ ∈ classA Ω ψb →
      (fun p => ψ p - kernelProj Ω ψ p) ∈ classA Ω ψb ∧
      energyA Ω (fun p => ψ p - kernelProj Ω ψ p) = energyA Ω ψ) ∧
    (ψ ∈ classB Ω ψb →
      (fun p => ψ p - kernelProj Ω ψ p) ∈ classB Ω ψb ∧
      energyB Ω (fun p => ψ p - kernelProj Ω ψ p) = energyB Ω ψ) := by
  sorry

/-- **Remark 4.5** (`rem:dense_normalization_interpretation`, line 1054): on a disk,
`∫_Ω ψ̂ q₀ = 0`, `ψ̂ ∈ ψ + 𝒦₀`, and `ψ̂` is the only element of `ψ + 𝒦₀` with this property, up to
equality a.e. -/
theorem diskNormalization_unique (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ (euclDisk c R)) :
    ∫ p in euclDisk c R, (ψ p - diskProj c R ψ p) * diskGenerator c R p = 0 ∧
    (fun p => (ψ p - diskProj c R ψ p) - ψ p) ∈ zeroTraceKernel (euclDisk c R) ∧
    ∀ k ∈ zeroTraceKernel (euclDisk c R),
      ∫ p in euclDisk c R, (ψ p + k p) * diskGenerator c R p = 0 →
        (fun p => ψ p + k p) =ᵐ[volume.restrict (euclDisk c R)]
          fun p => ψ p - diskProj c R ψ p := by
  sorry

/-- **Remark 4.5**, line 1063: `D^⊥q₀ = (∂_y q₀, -∂_x q₀) = (y - y₀, -(x - x₀))`, a rigid rotation
about the centre. -/
theorem perpGrad_diskGenerator (c : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) :
    dy (diskGenerator c R) p = p.2 - c.2 ∧ -dx (diskGenerator c R) p = -(p.1 - c.1) := by
  sorry

/-! ## Section 5, the relaxed problem -/

section
open Filter Topology

/-- **Section 5.1**, line 1160: on `𝒜` the relaxed energy is the dense energy, `𝒥[ψ] = J[ψ]`. -/
theorem energyB_eq_energyA {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : ψ ∈ classA Ω ψb) : energyB Ω ψ = ENNReal.ofReal (energyA Ω ψ) := by
  sorry

/-- **The reading of `TD²ψ ∈ 𝓜(Ω; ℝ²)`** (`CONVENTIONS.md`): for `ψ ∈ W^{1,1}(Ω)`, the supremum
`|TD²ψ|(Ω)` is finite exactly when a finite vector measure represents `TD²ψ`; that measure is
unique, and its total variation is `|TD²ψ|(Ω)` (the Riesz representation theorem). -/
theorem representsTD2_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ} (hψ : MemW11 Ω ψ) :
    (TD2Variation Ω ψ < ⊤ ↔ ∃ μ, RepresentsTD2 Ω ψ μ) ∧
    (∀ μ, RepresentsTD2 Ω ψ μ → μ.variation Set.univ = TD2Variation Ω ψ) ∧
    ∀ μ ν, RepresentsTD2 Ω ψ μ → RepresentsTD2 Ω ψ ν → μ = ν := by
  sorry

/-- **Section 5.1**, line 1137: `𝒜 ⊂ ℬ`. -/
theorem classA_subset_classB {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
    classA Ω ψb ⊆ classB Ω ψb := by
  sorry

/-- **Section 5.1**, lines 1146–1155, the Lebesgue decomposition of the relaxed energy: if the
measure `μ` representing `TD²ψ` is `g ℒ² ⌊Ω + μˢ` with `g = (g₁, g₂) ∈ L¹(Ω; ℝ²)` and `μˢ`
singular with respect to Lebesgue measure, then
`𝒥[ψ] = π⁻¹ ∫_Ω |g| + π⁻¹ |μˢ|(Ω)`. -/
theorem energyB_lebesgue {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ} (hψ : MemW11 Ω ψ)
    {μ μs : VectorMeasure (ℝ × ℝ) Plane} {g₁ g₂ : ℝ × ℝ → ℝ} (hμ : RepresentsTD2 Ω ψ μ)
    (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hdec : μ = (volume.restrict Ω).withDensityᵥ (fun p => toPlane (g₁ p, g₂ p)) + μs)
    (hs : μs.variation ⟂ₘ volume) :
    energyB Ω ψ = ENNReal.ofReal π⁻¹ *
      (ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) + μs.variation Set.univ) := by
  sorry

/-- **Lemma 5.1** (`lem:relaxed_dense_closedness`, line 1177). If `ψₙ ∈ ℬ`, `ψₙ → ψ` in
`W^{1,1}(Ω)` and `sup_n 𝒥[ψₙ] < ∞`, then `ψ ∈ ℬ`, `TD²ψₙ ⇀* TD²ψ` in `𝓜(Ω; ℝ²)` for the whole
sequence, and `𝒥[ψ] ≤ liminf 𝒥[ψₙ]`. -/
theorem relaxed_closedness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    {ψs : ℕ → ℝ × ℝ → ℝ} (hψs : ∀ n, ψs n ∈ classB Ω ψb) (hconv : TendstoW11 Ω ψs ψ)
    (hbd : ∃ M : ENNReal, M < ⊤ ∧ ∀ n, energyB Ω (ψs n) ≤ M) :
    ψ ∈ classB Ω ψb ∧ TD2WeakStar Ω ψs ψ ∧
      energyB Ω ψ ≤ liminf (fun n => energyB Ω (ψs n)) atTop := by
  sorry

/-- **Proposition 5.2** (`prop:relaxed_dense_compactness`, line 1248). Under A2–A3, if `ψₙ ∈ ℬ`
and `sup_n |TD²ψₙ|(Ω) < ∞`, then `ψ̂ₙ = ψₙ - P₀ψₙ` has `ψ̂ₙ ∈ ℬ`, `TD²ψ̂ₙ = TD²ψₙ` and
`𝒥[ψ̂ₙ] = 𝒥[ψₙ]`, equation `eq:relaxed_normalization_invariance`; and along a subsequence
`ψ̂ₙ → ψ` in `W^{1,1}(Ω)` and `TD²ψₙ ⇀* TD²ψ`, for some `ψ ∈ ℬ` with `P₀ψ = 0`. (Off disks
`ψ̂ₙ = ψₙ` by definition of `kernelProj`.) -/
theorem relaxed_compactness {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb)
    {ψs : ℕ → ℝ × ℝ → ℝ} (hψs : ∀ n, ψs n ∈ classB Ω ψb)
    (hbd : ∃ M : ENNReal, M < ⊤ ∧ ∀ n, TD2Variation Ω (ψs n) ≤ M) :
    (∀ n, (fun p => ψs n p - kernelProj Ω (ψs n) p) ∈ classB Ω ψb ∧
      (∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
        TD2Pairing Ω (fun p => ψs n p - kernelProj Ω (ψs n) p) Φ₁ Φ₂ =
          TD2Pairing Ω (ψs n) Φ₁ Φ₂) ∧
      energyB Ω (fun p => ψs n p - kernelProj Ω (ψs n) p) = energyB Ω (ψs n)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ ∈ classB Ω ψb, kernelProj Ω ψ = 0 ∧
      TendstoW11 Ω (fun n p => ψs (φ n) p - kernelProj Ω (ψs (φ n)) p) ψ ∧
      TD2WeakStar Ω (fun n => ψs (φ n)) ψ := by
  sorry

/-- **Corollary 5.3** (`cor:relaxed_sublevels`, line 1310). Under A2–A3, for finite `M ≥ 0`, the
normalized sublevel `ℬ̂_M = {ψ ∈ ℬ : 𝒥[ψ] ≤ M, P₀ψ = 0}` is sequentially compact in `W^{1,1}(Ω)`;
and if `Ω` is a disk, every nonempty sublevel `ℬ_M = {ψ ∈ ℬ : 𝒥[ψ] ≤ M}` is unbounded in
`L¹(Ω)`, hence in `W^{1,1}(Ω)`. (Off disks `ℬ̂_M = ℬ_M`, since `P₀ = 0` there by definition.) -/
theorem relaxed_sublevels {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb)
    (M : ENNReal) (hM : M < ⊤) :
    (∀ ψs : ℕ → ℝ × ℝ → ℝ,
      (∀ n, ψs n ∈ classB Ω ψb ∧ energyB Ω (ψs n) ≤ M ∧ kernelProj Ω (ψs n) = 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ ∈ classB Ω ψb, energyB Ω ψ ≤ M ∧
          kernelProj Ω ψ = 0 ∧ TendstoW11 Ω (fun n => ψs (φ n)) ψ) ∧
    ((∃ c R, 0 < R ∧ Ω = euclDisk c R) → ∀ ψ ∈ classB Ω ψb, energyB Ω ψ ≤ M →
      ∀ C : ℝ, ∃ χ ∈ classB Ω ψb, energyB Ω χ ≤ M ∧ C < ∫ p in Ω, |χ p|) := by
  sorry

end

/-! ## Section 6.1, radial flow in an annular sector -/

/-- **Proposition 6.1** for either sign of `κ` (lines 2284–2290): for `κ ≠ 0` the radial stream
function `ψ_*` lies in `𝒜` and in `ℬ`, minimizes `J` on `𝒜` and `𝒥` on `ℬ`, and both minima are
`(2|κ|α/π) log(R/ρ)`; for `κ < 0` the flow is inward. -/
theorem sectorStream_isMin_of_ne {ρ R α κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
    (hα' : α < 2 * π) (hκ : κ ≠ 0) :
    sectorStream κ α ∈ classA (annularSector ρ R α) (sectorStream κ α) ∧
    sectorStream κ α ∈ classB (annularSector ρ R α) (sectorStream κ α) ∧
    (∀ χ ∈ classA (annularSector ρ R α) (sectorStream κ α),
      energyA (annularSector ρ R α) (sectorStream κ α) ≤ energyA (annularSector ρ R α) χ) ∧
    (∀ χ ∈ classB (annularSector ρ R α) (sectorStream κ α),
      energyB (annularSector ρ R α) (sectorStream κ α) ≤ energyB (annularSector ρ R α) χ) ∧
    energyA (annularSector ρ R α) (sectorStream κ α) = 2 * |κ| * α / π * log (R / ρ) ∧
    energyB (annularSector ρ R α) (sectorStream κ α) =
      ENNReal.ofReal (2 * |κ| * α / π * log (R / ρ)) := by
  sorry

/-! ## Section 6.4, the saddle flow on a disk -/

/-- Line 2530: along the circle of radius `R`, the tangential derivative (per unit arclength) of
the trace `κxy` is `j = κR cos(2θ)`. -/
theorem hasDerivAt_saddle_trace (κ R θ : ℝ) :
    HasDerivAt (fun θ => κ * (R * cos θ) * (R * sin θ)) (R * (κ * R * cos (2 * θ))) θ := by
  sorry

/-- Line 2551: `TD²ψ_t = (2κ + 2t(R² - 3x² - 3y²), 0)`. -/
theorem TD2_diskFamily (κ R t : ℝ) (p : ℝ × ℝ) :
    TD2 (diskFamily κ R t) p = (2 * κ + 2 * t * (R ^ 2 - 3 * p.1 ^ 2 - 3 * p.2 ^ 2), 0) := by
  sorry

/-- Line 2560: `J[ψ_t] = 4 ∫₀^R |κ + tR² - 3tr²| r dr`. -/
theorem denseEnergy_diskFamily (κ t : ℝ) {R : ℝ} (hR : 0 < R) :
    denseEnergy (disk R) (diskFamily κ R t) =
      4 * ∫ r in (0 : ℝ)..R, |κ + t * R ^ 2 - 3 * t * r ^ 2| * r := by
  sorry

/-- Line 2565: `J[ψ₀] = 2κR²`. -/
theorem denseEnergy_diskFamily_zero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    denseEnergy (disk R) (diskFamily κ R 0) = 2 * κ * R ^ 2 := by
  sorry

/-- Lines 2567–2583: with `t_c = 3κ/(4R²)`, `J[ψ_{t_c}] = (53/36) κR² = (53/72) J[ψ₀]`. -/
theorem denseEnergy_diskFamily_tc {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    denseEnergy (disk R) (diskFamily κ R (3 * κ / (4 * R ^ 2))) = 53 / 36 * κ * R ^ 2 ∧
    denseEnergy (disk R) (diskFamily κ R (3 * κ / (4 * R ^ 2))) =
      53 / 72 * denseEnergy (disk R) (diskFamily κ R 0) := by
  sorry

/-- Lines 2573 and 2590–2594: `𝒞_{t_c} = (κ/2π)|7 - 9r²/R²|`, with supremum `7κ/(2π)` on the disk,
while `𝒞₀ ≡ 2κ/π`. -/
theorem intensity_diskFamily_tc {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    (∀ p ∈ disk R, intensity (diskFamily κ R (3 * κ / (4 * R ^ 2))) p =
      κ / (2 * π) * |7 - 9 * (p.1 ^ 2 + p.2 ^ 2) / R ^ 2|) ∧
    IsLUB (intensity (diskFamily κ R (3 * κ / (4 * R ^ 2))) '' disk R) (7 * κ / (2 * π)) ∧
    ∀ p, intensity (diskFamily κ R 0) p = 2 * κ / π := by
  sorry

/-- Lines 2609–2617: every competitor is orthogonal to the kernel generator,
`∫_Ω ψ_t q₀ = 0`, so `P₀ψ_t = 0`. -/
theorem integral_diskFamily_mul_diskKernel (κ R t : ℝ) :
    ∫ p in disk R, diskFamily κ R t p * diskKernel R p = 0 := by
  sorry

/-- Section 6.4, lines 2544–2547: every `ψ_t` is admissible for the lifting `κxy`, so it has the
prescribed trace, and its energy `J[ψ_t]` in `𝒜` is the integral of the pointwise intensity. -/
theorem diskFamily_mem_classA (κ t : ℝ) {R : ℝ} (hR : 0 < R) :
    diskFamily κ R t ∈ classA (disk R) (fun p => κ * p.1 * p.2) ∧
    energyA (disk R) (diskFamily κ R t) = denseEnergy (disk R) (diskFamily κ R t) := by
  sorry

/-- Section 6.4, lines 2583–2606: the saddle flow `ψ₀ = κxy` minimizes neither `J` on `𝒜` nor
`𝒥` on `ℬ`, since `J[ψ_{t_c}] < J[ψ₀]`, and `min_ℬ 𝒥 = inf_𝒜 J ≤ (53/36) κR²`. -/
theorem diskSaddle_not_minimizer {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    energyA (disk R) (diskFamily κ R (3 * κ / (4 * R ^ 2))) <
      energyA (disk R) (diskFamily κ R 0) ∧
    ¬ (∀ χ ∈ classA (disk R) (fun p => κ * p.1 * p.2),
      energyA (disk R) (diskFamily κ R 0) ≤ energyA (disk R) χ) ∧
    ¬ (∀ χ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
      energyB (disk R) (diskFamily κ R 0) ≤ energyB (disk R) χ) ∧
    ⨅ ψ ∈ classB (disk R) (fun p => κ * p.1 * p.2), energyB (disk R) ψ ≤
      ENNReal.ofReal (53 / 36 * κ * R ^ 2) := by
  sorry

/-- Section 6.4, lines 2598–2605: the disk with the lifting `κxy` satisfies Assumptions A2–A3, so
by Theorem 5.4 the minimum of `𝒥` on `ℬ` is attained, and by the competitor `ψ_{t_c}` it is at
most `(53/36) κR²`. -/
theorem diskSaddle_min_attained {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    DenseAssumptions (disk R) (fun p => κ * p.1 * p.2) ∧
    ∃ ψ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
      (∀ χ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
        energyB (disk R) ψ ≤ energyB (disk R) χ) ∧
      energyB (disk R) ψ ≤ ENNReal.ofReal (53 / 36 * κ * R ^ 2) := by
  sorry

/-- Section 6.4, line 2617: every competitor lies in `ker P₀`, `P₀ψ_t = 0`. -/
theorem kernelProj_diskFamily (κ t : ℝ) {R : ℝ} (hR : 0 < R) :
    kernelProj (disk R) (diskFamily κ R t) = 0 := by
  sorry

end CrowdCollision
