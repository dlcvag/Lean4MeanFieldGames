/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: collision energies of crowd flows (Ashrafyan and Gomes, 2026)

The headline results of the paper, one target each, in the paper's order: Lemma 3.1 and
Proposition 3.2 (the collision intensity), Lemma 4.1, Proposition 4.2 and Proposition 4.4 (the
kernel of `TD²` and coercivity), Theorems 5.4, 5.5 and 5.6 (existence, strict recovery and the
relaxation identity), Propositions 5.7 and 5.8 (duality and optimality), and Proposition 6.1,
Corollary 6.2 and Proposition 6.3 (the examples). Each is proved as the theorem of the same name
under `lean/`, with the same statement (`python3 tools/mfg.py verify-paper AshrafyanGomes2026`),
and each definition is identical to its copy in `Spec/`. The paper's further results are the
challenge `Challenges.Papers.AshrafyanGomes2026.Supplementary`. The assumption A1 of Section 3 is
bundled as `LocalRegularity`, and A2–A3 as `DenseAssumptions`.

The documentation comments cite the paper by its labels and, where they give line numbers, the
authors' file of 29 November 2026. Distributions are tested against `C_c^∞(Ω)`, and
`W^{1,1}_0(Ω)` is the closure of `C_c^∞(Ω)` in `W^{1,1}(Ω)` (owner's ruling, 29 November 2026).
`TD²ψ ∈ 𝓜(Ω; ℝ²)` is read as `|TD²ψ|(Ω) < ∞`, and norms of vectors of `ℝ²` are Euclidean. See
`CONVENTIONS.md` in the package.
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

/-! ## The domains and stream functions of Section 6 -/

/-- The open unit square `(0,1)²` of Section 6.3. -/
def unitSquare : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- The square family `ψ_a(x,y) = xy + a sin(πx) sin(πy)`, equation `eq:psi_a_nonunique`. -/
def squareFamily (a : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * p.2 + a * sin (π * p.1) * sin (π * p.2)

/-- The annular sector `{r e(θ) : ρ < r < R, 0 < θ < α}` of Section 6.1. -/
def annularSector (ρ R α : ℝ) : Set (ℝ × ℝ) :=
  (fun q : ℝ × ℝ => (q.1 * cos q.2, q.1 * sin q.2)) '' (Set.Ioo ρ R ×ˢ Set.Ioo 0 α)

/-- A branch of the polar angle with values in `(α/2 - π, α/2 + π]`. For `0 < α < 2π` it is
smooth on a neighbourhood of the closed sector, as the paper requires (line 2187). -/
def sectorAngle (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  α / 2 + Complex.arg (⟨p.1, p.2⟩ * Complex.exp (-(α / 2 : ℝ) * Complex.I))

/-- The radial stream function `ψ_*(r e(θ)) = κθ` of Proposition 6.1. -/
def sectorStream (κ α : ℝ) (p : ℝ × ℝ) : ℝ := κ * sectorAngle α p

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

/-! ## Section 3: the collision functional -/

section
open Filter Topology NNReal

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
      (𝓝 (m x / π * influxDensity v x)) := by
  sorry

end

section
open Matrix Polynomial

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
        2 * √(-(l₁ * l₂)) - (l₁ + l₂) * arccos ((l₁ + l₂) / (l₁ - l₂))) := by
  sorry

end

/-! ## Section 4: the kernel of `TD²` and coercivity -/

/-- **Lemma 4.1** as revised on 21 December 2026 (`lem:dense_distributional_kernel`, lines
781–792 of the revision): on a connected open `Ω`, a function `u ∈ L¹_loc(Ω)` with `TD²u = 0` in
distributions is a.e. a polynomial `α/2 (x² + y²) + βx + γy + δ`. -/
theorem eq_kernelPoly_of_TD2VanishesOn_loc {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) {u : ℝ × ℝ → ℝ} (hu : LocallyIntegrableOn u Ω)
    (h : TD2VanishesOn Ω u) :
    ∃ α β γ δ : ℝ, u =ᵐ[volume.restrict Ω] kernelPoly α β γ δ := by
  sorry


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
  sorry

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
            C * (1 + (TD2Variation Ω ψ).toReal) := by
  sorry

/-! ## Section 5: the relaxed problem -/

section
open Filter Topology

/-- **Theorem 5.4** (`thm:relaxed_dense_existence`, line 1356). Under A2–A3, `𝒥` attains its
minimum on `ℬ`. -/
theorem relaxed_existence {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb) :
    ∃ ψ ∈ classB Ω ψb, ∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ := by
  sorry


/-- **Theorem 5.5** (`thm:TD_strict_recovery`, line 1398). For every `ψ ∈ ℬ` there are
`ψ_k ∈ 𝒜 ∩ C^∞(Ω)` with `ψ_k - ψ ∈ W^{1,1}_0(Ω)`, `ψ_k → ψ` in `W^{1,1}(Ω)`,
`TD²ψ_k ⇀* TD²ψ` in `𝓜(Ω; ℝ²)`, `|TD²ψ_k|(Ω) → |TD²ψ|(Ω)`
(`eq:TD_strict_recovery_variation`), and so `J[ψ_k] → 𝒥[ψ]`. The proof uses only that `Ω` is
open (line 1647). -/
theorem strict_recovery {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : ψ ∈ classB Ω ψb) :
    ∃ ψs : ℕ → ℝ × ℝ → ℝ,
      (∀ k, ψs k ∈ classA Ω ψb ∧ ContDiffOn ℝ ∞ (ψs k) Ω ∧ MemW110 Ω (fun p => ψs k p - ψ p)) ∧
      TendstoW11 Ω ψs ψ ∧ TD2WeakStar Ω ψs ψ ∧
      Tendsto (fun k => TD2Variation Ω (ψs k)) atTop (𝓝 (TD2Variation Ω ψ)) ∧
      Tendsto (fun k => ENNReal.ofReal (energyA Ω (ψs k))) atTop (𝓝 (energyB Ω ψ)) := by
  sorry


/-- **Theorem 5.6** (`thm:relaxed_dense_relaxation_identity`), the relaxation identity: for every
`ψ ∈ W^{1,1}(Ω)`, `J_rel[ψ] = 𝒥̄[ψ]`, equation `eq:relaxation_identity_pointwise`; consequently
`inf_ℬ 𝒥 = inf_𝒜 J`, equation `eq:relaxed_min_equals_unrelaxed_inf`. That the infimum over `ℬ`
is attained is Theorem 5.4 (`relaxed_existence`). The statement needs only that `Ω` is open. -/
theorem relaxation_identity_min {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
    (∀ ψ, MemW11 Ω ψ → relaxEnergy Ω ψb ψ = extEnergyB Ω ψb ψ) ∧
    ⨅ ψ ∈ classB Ω ψb, energyB Ω ψ = ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) := by
  sorry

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
          ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2) := by
  sorry

/-- **Proposition 5.8** (`prop:dense_smooth_optimality`, line 1942). Under A2–A3, let `Z` be `C²`
on an open neighbourhood `U` of `Ω̄`, with `|Z| ≤ 1` on `Ω̄`, `2∂_{xy}Z₁ + (∂_{xx} - ∂_{yy})Z₂ = 0`
in `Ω` and `2Z₁ν₁ν₂ + Z₂(ν₁² - ν₂²) = 0` at arclength-almost every point of `Γ`, for the outward
unit normal `ν`, equation `eq:classical_EL_boundary`. Then `∫_Ω Z · d(TD²h) = 0` for every
`h ∈ W^{1,1}_0(Ω)` with `TD²h ∈ 𝓜(Ω; ℝ²)`; a `ψ_* ∈ ℬ` with `∫_Ω Z · d(TD²ψ_*) = |TD²ψ_*|(Ω)`
minimizes `𝒥` on `ℬ`; and if moreover `ψ_* ∈ 𝒜`, it minimizes `J` on `𝒜`. Measures are the
vector measures representing `TD²` (`RepresentsTD2`). -/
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


end

/-! ## Section 6: examples -/

/-- **Proposition 6.1** (`prop:radial_sector_minimum`, line 2197), minimality: with the lifting
`ψ_b = κθ`, the radial stream function `ψ_*` lies in `𝒜` and in `ℬ`, it minimizes `J` on `𝒜` and
`𝒥` on `ℬ`, and both minima are `(2κα/π) log(R/ρ)`. -/
theorem sectorStream_isMin {ρ R α κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
    (hα' : α < 2 * π) (hκ : 0 < κ) :
    sectorStream κ α ∈ classA (annularSector ρ R α) (sectorStream κ α) ∧
    sectorStream κ α ∈ classB (annularSector ρ R α) (sectorStream κ α) ∧
    (∀ χ ∈ classA (annularSector ρ R α) (sectorStream κ α),
      energyA (annularSector ρ R α) (sectorStream κ α) ≤ energyA (annularSector ρ R α) χ) ∧
    (∀ χ ∈ classB (annularSector ρ R α) (sectorStream κ α),
      energyB (annularSector ρ R α) (sectorStream κ α) ≤ energyB (annularSector ρ R α) χ) ∧
    energyA (annularSector ρ R α) (sectorStream κ α) = 2 * κ * α / π * log (R / ρ) ∧
    energyB (annularSector ρ R α) (sectorStream κ α) =
      ENNReal.ofReal (2 * κ * α / π * log (R / ρ)) := by
  sorry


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
  sorry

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
      ∃ p ∈ unitSquare, intensity (squareFamily a) p ≠ intensity (squareFamily b) p := by
  sorry

end CrowdCollision
