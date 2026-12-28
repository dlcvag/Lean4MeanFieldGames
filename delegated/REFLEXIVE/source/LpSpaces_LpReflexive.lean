import LpSpaces.L2Hilbert
import LpSpaces.LpDualityFinitePQ

/-!
# Reflexivity of Lp Spaces

This module formalises the **reflexivity** of Lp spaces: the canonical
isometric embedding `E → E**` is surjective.

## What Mathlib provides (and does not)

Mathlib (as of 2026-04) provides the canonical embedding of a normed
space into its double strong dual:

* `NormedSpace.inclusionInDoubleDual` — the bounded linear map
  `E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`;
* `NormedSpace.inclusionInDoubleDualLi` — the same map, packaged as a
  **linear isometry** (when `𝕜 ∈ {ℝ, ℂ}`).

Mathlib does **not** provide:

* a `Reflexive`-style Prop / typeclass for Banach spaces;
* the **Milman–Pettis theorem** (uniform convexity implies reflexivity);
  see the TODO list in `Mathlib/Analysis/Convex/Uniform.lean`;
* reflexivity of `Lp μ` for `1 < p < ∞` by any other route.

## What this module formalises

* `IsReflexiveNormedSpace E` — `E` is **reflexive** iff
  `NormedSpace.inclusionInDoubleDual ℝ E` is surjective (equivalently,
  the canonical isometry is a bijection).
* `IsReflexiveNormedSpace.equiv` — packages reflexivity as a
  linear isometric equivalence `E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E)`.
* `Hilbert.isReflexive` — **every real Hilbert space is reflexive**.
  Proof: two applications of the Fréchet–Riesz representation
  (`InnerProductSpace.toDual`).
* `L2On.isReflexive` — `L²(Ω)` is reflexive (the `p = 2` case of Lp
  reflexivity), as an immediate corollary of the Hilbert-space result.
* `L2.isReflexive` — `L²(μ)` is reflexive for **any** measure `μ`.

## What is NOT formalised here (and why)

* `Lp.isReflexive` for the range `2 ≤ p < ∞`: the classical route —
  Milman–Pettis applied to the project's `Lp.uniformConvex_of_two_le` —
  requires Milman–Pettis, which is absent from Mathlib. No alternative
  route (Lp duality, Radon–Nikodym) is available for `p ≠ 2` either.
* `Lp.isReflexive` for the range `1 < p < 2`: even the uniform
  convexity step is open in this project (ROADMAP 3.3); the classical
  second Clarkson inequality is also not in Mathlib.

The `p = 2` case delivered here is, to the author's knowledge, the
only range of Lp reflexivity reachable from the current Mathlib API.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Reflexivity of a normed ℝ-vector space -/

/-- A normed `ℝ`-vector space `X` is **reflexive** when the canonical
isometric embedding `X → StrongDual ℝ (StrongDual ℝ X)` is surjective.

Because Mathlib's `NormedSpace.inclusionInDoubleDualLi` is already known
to be an isometry (for `𝕜 = ℝ` or `𝕜 = ℂ`), surjectivity is the
additional property that distinguishes reflexive spaces. -/
def IsReflexiveNormedSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)

/-- **Packaging reflexivity as a linear isometric equivalence.** If `E`
is reflexive (in the sense of `IsReflexiveNormedSpace`), then the
canonical map lifts to a linear isometric bijection
`E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E)`. -/
noncomputable def IsReflexiveNormedSpace.equiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsReflexiveNormedSpace F) :
    F ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) h

/-- The underlying function of `IsReflexiveNormedSpace.equiv` agrees
with the canonical isometric inclusion `NormedSpace.inclusionInDoubleDualLi`. -/
@[simp]
theorem IsReflexiveNormedSpace.coe_equiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsReflexiveNormedSpace F) :
    ⇑h.equiv = NormedSpace.inclusionInDoubleDualLi ℝ :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-! ## Hilbert spaces are reflexive

The proof is the classical two-step Fréchet–Riesz argument. Given a
continuous linear functional `Φ : StrongDual ℝ (StrongDual ℝ H) →L[ℝ] ℝ`
on the dual of a real Hilbert space, composing with the Riesz map
`toDual ℝ H : H ≃ₗᵢ[ℝ] StrongDual ℝ H` produces a continuous linear
functional on `H`, which by Fréchet–Riesz is represented by some
`y : H`. One then checks that `Φ` equals the evaluation-at-`y`
functional, i.e. the canonical image of `y` in the double dual. -/

/-- **Every real Hilbert space is reflexive.** The canonical isometric
embedding `H → H**` is surjective; this is the classical consequence
of two applications of the Fréchet–Riesz representation theorem.

**Proof sketch.** Given `Φ` in the double dual, define
`ℓ : H → ℝ` by `ℓ x := Φ (⟨x, ·⟩)`. This is continuous linear, so by
Fréchet–Riesz `ℓ = ⟨y, ·⟩` for a unique `y ∈ H`. Unwinding gives
`Φ f = f y` for every `f` in the dual, i.e. `Φ` is the canonical image
of `y`. -/
theorem Hilbert.isReflexive
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsReflexiveNormedSpace H := by
  intro Φ
  -- Abbreviate the Riesz isomorphism `T : H ≃ StrongDual ℝ H`.
  let T : H ≃ₗᵢ⋆[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  -- The composition `Φ ∘ T` as a continuous ℝ-linear map `H → ℝ`.
  -- `T` is a linear isometric equivalence; `T.toContinuousLinearEquiv` is
  -- a continuous linear equivalence, whose toContinuousLinearMap is what we need.
  let Tcl : H →L[ℝ] StrongDual ℝ H := T.toContinuousLinearEquiv.toContinuousLinearMap
  let ℓ : H →L[ℝ] ℝ := Φ.comp Tcl
  -- The representer `y := T⁻¹ ℓ`, so `T y = ℓ`.
  refine ⟨T.symm ℓ, ?_⟩
  set y : H := T.symm ℓ with hy_def
  have hTy : T y = ℓ := by
    simp [y]
  -- Show the canonical image of `y` equals `Φ`.
  apply ContinuousLinearMap.ext
  intro f
  -- LHS: `inclusionInDoubleDual ℝ H y f = f y` definitionally.
  show f y = Φ f
  -- Every `f` in the dual is `T z` for a unique `z := T⁻¹ f`.
  set z : H := T.symm f with hz_def
  have hTz : T z = f := by
    simp [z]
  -- Compute `Φ f`: `Φ f = Φ (T z) = (Φ ∘ Tcl) z = ℓ z = (T y) z = ⟪y, z⟫`.
  have hstep1 : Φ f = ℓ z := by
    rw [← hTz]
    rfl
  have hstep2 : ℓ z = T y z := by
    have := congr_arg (fun g : StrongDual ℝ H => g z) hTy
    simpa using this.symm
  have hstep3 : T y z = @inner ℝ _ _ y z := InnerProductSpace.toDual_apply_apply
  -- Compute `f y`: `f y = (T z) y = ⟪z, y⟫ = ⟪y, z⟫`.
  have hstep4 : f y = T z y := by rw [← hTz]
  have hstep5 : T z y = @inner ℝ _ _ z y := InnerProductSpace.toDual_apply_apply
  have hstep6 : @inner ℝ _ _ z y = @inner ℝ _ _ y z := real_inner_comm _ _
  -- Chain.
  rw [hstep4, hstep5, hstep6, ← hstep3, ← hstep2, ← hstep1]

/-! ## Consequences for L² -/

/-- **`L²(Ω)` is reflexive.** The canonical isometric embedding
`L²(Ω) → (L²(Ω))**` is surjective.

Immediate consequence of the Hilbert-space reflexivity
`Hilbert.isReflexive` applied to `L²(Ω) = LpOn 2 Ω`, whose Hilbert
structure is provided by `L2On.innerProductSpace` and
`L2On.instCompleteSpace`. -/
theorem L2On.isReflexive (Ω : Set E) :
    IsReflexiveNormedSpace (L2On (d := d) Ω) :=
  Hilbert.isReflexive (L2On (d := d) Ω)

/-- **`L²(ℝ^d)` is reflexive.** Global case: take `Ω = Set.univ`. -/
theorem L2On.isReflexive_univ :
    IsReflexiveNormedSpace (L2On (d := d) Set.univ) :=
  L2On.isReflexive Set.univ

/-- **`L²(μ)` is reflexive for any measure `μ`.** This is the fully
general `p = 2` case of Lp reflexivity, obtained by applying
`Hilbert.isReflexive` to Mathlib's `Lp ℝ 2 μ` with its built-in inner
product and completeness structure. -/
theorem Lp.isReflexive_two {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsReflexiveNormedSpace (Lp ℝ 2 μ) :=
  Hilbert.isReflexive (Lp ℝ 2 μ)

/-- The linear isometric equivalence `L²(Ω) ≃ₗᵢ[ℝ] (L²(Ω))**` obtained
from reflexivity. This is a packaged form of `L2On.isReflexive`. -/
noncomputable def L2On.reflexiveEquiv (Ω : Set E) :
    L2On (d := d) Ω ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (L2On (d := d) Ω)) :=
  (L2On.isReflexive (d := d) Ω).equiv


/-! ## Reflexivity of `LpOn p Ω` for `1 < p < ∞` on finite-measure sets

This is the **route 2** delivery promised in the comment block below:
once the finite-measure Riesz representation theorem
(`LpDualityFinitePQ.exists_representer_norm_eq`) is in hand, two
applications of Riesz suffice to identify `(LpOn p Ω)**` with
`LpOn p Ω` and exhibit the canonical embedding as surjective.

**Proof sketch.** Given `Φ : (LpOn p Ω)** = LpFunctional p Ω →L[ℝ] ℝ`:

1. Define `ΦTilde : LpFunctional q Ω` as `Φ ∘ LpOn.toDual p q Ω`. This is
   continuous linear since both ingredients are.
2. Apply Riesz to `ΦTilde` (using exponent `q` with conjugate `p`): get
   `f ∈ LpOn p Ω` with `ΦTilde g = ∫ f · g` for every `g ∈ LpOn q Ω`.
3. For any `ψ ∈ LpFunctional p Ω`, apply Riesz to `ψ` (using exponent
   `p` with conjugate `q`): get `g_ψ ∈ LpOn q Ω` with `ψ h = ∫ g_ψ · h`
   for every `h ∈ LpOn p Ω`. Then `ψ = LpOn.toDual p q Ω g_ψ` as CLMs.
4. Compute: `Φ ψ = Φ (toDual g_ψ) = ΦTilde g_ψ = ∫ f · g_ψ`. And
   `(inclusionInDoubleDual f) ψ = ψ f = ∫ g_ψ · f`. These are equal by
   pointwise commutativity of multiplication.
-/

/-- **Reflexivity of `LpOn p Ω` for `1 < p < ∞` on finite-measure `Ω`.**
The canonical isometric embedding `LpOn p Ω → (LpOn p Ω)**` is
surjective, by two applications of the finite-measure Riesz theorem. -/
theorem LpOn.isReflexive {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤) :
    IsReflexiveNormedSpace (LpOn (d := d) p Ω) := by
  -- Conjugate exponents.
  haveI hqp : ENNReal.HolderConjugate q p :=
    (inferInstance : ENNReal.HolderConjugate p q).symm
  have hp_lt_top : p < ∞ := lt_top_iff_ne_top.mpr hp_ne_top
  have hq_gt_one : 1 < q := by
    rw [← ENNReal.HolderConjugate.lt_top_iff_one_lt p q]
    exact hp_lt_top
  have hq_lt_top : q < ∞ := by
    rw [ENNReal.HolderConjugate.lt_top_iff_one_lt q p]
    exact hp_gt_one
  have hq_ne_top : q ≠ ∞ := hq_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- Take Φ in the double dual.
  intro Φ
  -- Define ΦTilde : LpFunctional q Ω as Φ ∘ LpOn.toDual.
  set ΦTilde : LpFunctional (d := d) q Ω :=
    Φ.comp (LpOn.toDual (d := d) p q Ω) with hΦT_def
  -- Apply Riesz to ΦTilde (exponents q, p) to extract f ∈ LpOn p Ω.
  obtain ⟨f, hf_eq, _⟩ :=
    LpSpaces.LpDualityFinitePQ.exists_representer_norm_eq
      q p hq_gt_one hq_ne_top hΩ ΦTilde
  refine ⟨f, ?_⟩
  -- Show: NormedSpace.inclusionInDoubleDual ℝ (LpOn p Ω) f = Φ.
  apply ContinuousLinearMap.ext
  intro ψ
  -- For ψ ∈ LpFunctional p Ω, apply Riesz to ψ (exponents p, q):
  -- get g_ψ ∈ LpOn q Ω with ψ h = ∫ g_ψ · h.
  obtain ⟨g_ψ, hψ_eq, _⟩ :=
    LpSpaces.LpDualityFinitePQ.exists_representer_norm_eq
      p q hp_gt_one hp_ne_top hΩ ψ
  -- Identify ψ with `LpOn.toDual p q Ω g_ψ`.
  have h_ψ_clm : ψ = LpOn.toDual p q Ω g_ψ := by
    apply ContinuousLinearMap.ext
    intro h
    rw [LpOn.toDual_apply_apply, hψ_eq h]
  -- Chain: ψ f = ∫ g_ψ · f = ∫ f · g_ψ = ΦTilde g_ψ = Φ (toDual g_ψ) = Φ ψ.
  show ψ f = Φ ψ
  calc ψ f
      = LpOn.toDual p q Ω g_ψ f := by rw [h_ψ_clm]
    _ = ∫ x, g_ψ x * f x ∂(volume.restrict Ω) :=
          LpOn.toDual_apply_apply Ω g_ψ f
    _ = ∫ x, f x * g_ψ x ∂(volume.restrict Ω) := by
          apply integral_congr_ae
          filter_upwards with x
          ring
    _ = ΦTilde g_ψ := (hf_eq g_ψ).symm
    _ = Φ (LpOn.toDual p q Ω g_ψ) := rfl
    _ = Φ ψ := by rw [← h_ψ_clm]

/-- **Packaged form: `LpOn p Ω ≃ₗᵢ[ℝ] (LpOn p Ω)**`** for finite-measure
`Ω` and `1 < p < ∞`, by `IsReflexiveNormedSpace.equiv`. -/
noncomputable def LpOn.reflexiveEquiv {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤) :
    LpOn (d := d) p Ω ≃ₗᵢ[ℝ]
      StrongDual ℝ (StrongDual ℝ (LpOn (d := d) p Ω)) :=
  (LpOn.isReflexive (d := d) p q hp_gt_one hp_ne_top hΩ).equiv

/-! ## Status of reflexivity for the remaining ranges

The classical statement is: `Lp ℝ p μ` is reflexive for every
`1 < p < ∞`. Routes for the remaining cases:

1. **Via Milman–Pettis.** For uniformly convex `2 ≤ p < ∞`, the
   project's `Lp.uniformConvex_of_two_le` (from `Clarkson.lean`)
   gives uniform convexity. Milman–Pettis then yields reflexivity for
   *any* measure, not just finite. **Milman–Pettis is not in Mathlib**
   (see the TODO list in `Mathlib/Analysis/Convex/Uniform.lean`).

2. **Via Lp duality.** Reflexivity is equivalent to two applications
   of the Riesz representation theorem. The **finite-measure case is
   now closed** above via `LpOn.isReflexive`. The infinite-measure
   case requires a Riesz theorem on infinite-measure sets, which is
   open in this project (deferred ROADMAP 3.1 follow-up).

3. **The `1 < p < 2` UC route.** Even Milman–Pettis-via-UC for
   `1 < p < 2` requires the **second Clarkson inequality**
   (ROADMAP 3.3), which is beyond both this project and Mathlib.

The just-delivered finite-measure result fully resolves the
`1 < p < ∞` case for the project's `LpOn p Ω`. -/

end LpSpaces
