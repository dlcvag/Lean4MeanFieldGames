import LpSpaces.Operators

/-!
# Duality for Lp Spaces: the natural injection into `(Lp)*`

This module formalises the **natural injection** provided by the
pairing `(f, g) ↦ ∫ f·g` for Hölder-conjugate exponents
`p q : ℝ≥0∞` with `1/p + 1/q = 1` and `1 ≤ p ≤ ∞`. This is the
`p ≠ 2` analogue of `L2On.toDual`; for `p = 2 = q` the full duality
statement reduces to the Fréchet-Riesz theorem, which the project
already wraps in `LpSpaces/L2Hilbert.lean`.

## What Mathlib provides

Mathlib (as of 2026-04) provides:

* `ENNReal.HolderConjugate p q` / `ENNReal.HolderTriple p q r`;
* `ContinuousLinearMap.holderL` — the continuous bilinear pointwise
  product `Lp × Lq → Lr` for any Hölder triple;
* `ContinuousLinearMap.lpPairing` — the continuous bilinear pairing
  `Lp × Lq → G` induced by a bilinear map `E × F → G`, given by
  `(f, g) ↦ ∫ B(f x) (g x)` when `p q` are Hölder conjugate;
* `MeasureTheory.eLpNorm_smul_le_mul_eLpNorm` — Hölder’s inequality
  for `eLpNorm` on products.

Mathlib does **not** currently provide a general isomorphism
`Lq ≃ₗᵢ[ℝ] (Lp)*` for `p ≠ 2`, except the Fréchet–Riesz case
`p = q = 2` via `InnerProductSpace.toDual`. In particular, the
surjectivity direction of the Riesz representation theorem for Lp
(every continuous linear functional on `Lp` arises from some `g ∈ Lq`)
is not yet formalised in Mathlib for `1 < p < ∞`.

## What this module formalises

1. `LqOn q Ω` — a notational alias for `LpOn q Ω` when used as the
   Hölder-conjugate space.

2. `LpOn.dualPairing p q Ω` — the pairing as a continuous bilinear map
   `LpOn q Ω →L[ℝ] LpOn p Ω →L[ℝ] ℝ` (values `∫ g·f` for `f ∈ Lp`,
   `g ∈ Lq`), obtained by specialising `ContinuousLinearMap.lpPairing`
   to real multiplication `ℝ × ℝ → ℝ`, `(a, b) ↦ a * b`.

3. `LpOn.toDual p q Ω : LpOn q Ω →L[ℝ] LpFunctional p Ω` — the natural
   map sending `g ∈ Lq` to the continuous linear functional
   `f ↦ ∫ g·f` on `Lp`.

4. `LpOn.toDual_apply_apply` — the explicit integral formula for the
   functional.

5. `LpOn.abs_integral_mul_le` — **Hölder’s inequality** for the pairing:
   `|∫ g·f| ≤ ‖g‖ · ‖f‖`, proved directly from Mathlib’s
   `eLpNorm_smul_le_mul_eLpNorm` and `norm_integral_le_integral_norm`.

## What is NOT formalised here

* **Injectivity** of `toDual` (equivalently, the norm lower bound
  `‖g‖ ≤ ‖toDual g‖`). For `1 < p, q < ∞` this follows from testing
  against `f := sign(g) · |g|^{q-1} / ‖g‖_q^{q-1}`, which has
  `Lp`-norm 1 and satisfies `∫ f·g = ‖g‖_q`. The `MemLp` membership
  and norm calculation for this test function are non-trivial; a
  direct formalisation would require real-valued rpow manipulations
  (using `Real.rpow` / `ENNReal.rpow`) that are not packaged in Mathlib.

* **Surjectivity** (the full Riesz representation for Lp). For general
  `p ≠ 2` this requires either the Radon–Nikodym theorem + Hahn
  decomposition or, for reflexive `p`, Clarkson’s inequalities + a
  Hilbert-space approximation argument. Neither path is currently
  formalised in Mathlib for `p ≠ 2`.

The key missing Mathlib lemma that would unlock both remaining halves
is a Hölder *saturator*:
`∃ f ∈ Lp, ‖f‖ ≤ 1 ∧ ∫ f·g = ‖g‖_q`.

The `p = 2 = q` case (full isometric isomorphism) is available as
`L2On.toDual` in `LpSpaces/L2Hilbert.lean` and is **not duplicated
here**.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## The conjugate Lq space -/

/-- `LqOn q Ω` is the Lp space for the (Hölder-conjugate) exponent `q`.
Concretely, whenever `ENNReal.HolderConjugate p q` is available, this is
just `LpOn q Ω`. We keep the conjugate exponent `q` explicit in
statements below; this alias is provided for readability. -/
abbrev LqOn (q : ℝ≥0∞) (Ω : Set E) : Type := LpOn q Ω

/-! ## The duality pairing

For `1 ≤ p ≤ ∞` and its Hölder conjugate `q` (so `1/p + 1/q = 1`), the
pairing is `(g, f) ↦ ∫ x, g(x) * f(x) ∂vol|_Ω`. Mathlib's
`ContinuousLinearMap.lpPairing` packages this as a continuous bilinear
map for any Hölder-conjugate pair; we just specialise to the bilinear
map `ℝ × ℝ → ℝ`, `(a, b) ↦ a * b`. -/

/-- Real multiplication as a continuous ℝ-bilinear map
`ℝ →L[ℝ] ℝ →L[ℝ] ℝ`. -/
abbrev realMulCLM : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ

/-- The **Lp–Lq duality pairing** as a continuous bilinear map.

For Hölder-conjugate exponents `p q`, this is the map
`LpOn q Ω →L[ℝ] LpOn p Ω →L[ℝ] ℝ` sending `(g, f) ↦ ∫ x, g(x) * f(x)`.

This is `ContinuousLinearMap.lpPairing` specialised to real
multiplication and to the measure `volume.restrict Ω`. The bilinear
map takes `g ∈ Lq` first so that the curried form is immediately a
map from `Lq` into the dual of `Lp`. -/
def LpOn.dualPairing (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (Ω : Set E) :
    LpOn (d := d) q Ω →L[ℝ] LpOn (d := d) p Ω →L[ℝ] ℝ :=
  realMulCLM.lpPairing (volume.restrict Ω) q p

/-- The pairing is given by the integral `∫ g · f ∂vol|_Ω`. -/
theorem LpOn.dualPairing_apply_apply {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (Ω : Set E)
    (g : LpOn (d := d) q Ω) (f : LpOn (d := d) p Ω) :
    LpOn.dualPairing p q Ω g f = ∫ x, g x * f x ∂(volume.restrict Ω) := by
  simp [LpOn.dualPairing, realMulCLM, ContinuousLinearMap.lpPairing_eq_integral]

/-! ## The natural map into the dual

The map `g ↦ (f ↦ ∫ g·f)` is a bounded linear operator from `Lq(Ω)` to
`(Lp(Ω))*`. Its operator norm is bounded by `‖g‖` (Hölder). The reverse
inequality — which would make this an isometry — is the Riesz
representation theorem for Lp and is outside of Mathlib for `p ≠ 2`. -/

/-- The **natural embedding** `LpOn q Ω →L[ℝ] (LpOn p Ω →L[ℝ] ℝ)` for
Hölder-conjugate exponents `p q`. Explicitly, `g ↦ (f ↦ ∫ g·f)`.

This is simply `dualPairing` viewed as a map into the continuous dual
(`LpFunctional p Ω = LpOn p Ω →L[ℝ] ℝ`). It is the `p ≠ 2` analogue of
`L2On.toDual`, but — unlike the L² case — it is only known to be a
**norm-bounded injection** here, not a surjection; see the module
docstring for what is missing. -/
def LpOn.toDual (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (Ω : Set E) :
    LpOn (d := d) q Ω →L[ℝ] LpFunctional p Ω :=
  LpOn.dualPairing p q Ω

/-- The functional associated to `g ∈ Lq` via `LpOn.toDual`:
`LpOn.toDual p q Ω g f = ∫ g(x) · f(x) ∂vol|_Ω`. -/
@[simp]
theorem LpOn.toDual_apply_apply {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (Ω : Set E)
    (g : LpOn (d := d) q Ω) (f : LpOn (d := d) p Ω) :
    LpOn.toDual p q Ω g f = ∫ x, g x * f x ∂(volume.restrict Ω) :=
  LpOn.dualPairing_apply_apply Ω g f

/-! ## Hölder (upper) bound

The classical Hölder inequality, repackaged for the pairing. -/

/-- **Hölder’s inequality for the duality pairing.** For each
`g ∈ Lq(Ω)` and `f ∈ Lp(Ω)`, `|∫ g·f| ≤ ‖g‖ · ‖f‖`.

The proof goes through `norm_integral_le_integral_norm` and then
`MeasureTheory.eLpNorm_smul_le_mul_eLpNorm` (Hölder for `eLpNorm`,
which is precisely the `HolderTriple p q 1` specialisation). -/
theorem LpOn.abs_integral_mul_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (Ω : Set E)
    (g : LpOn (d := d) q Ω) (f : LpOn (d := d) p Ω) :
    ‖∫ x, g x * f x ∂(volume.restrict Ω)‖ ≤ ‖g‖ * ‖f‖ := by
  set μ : Measure E := volume.restrict Ω with hμ
  -- Step 1: pointwise, `|g x * f x| = |g x| * |f x|`.
  have hae : AEStronglyMeasurable (fun x => g x * f x) μ :=
    (Lp.aestronglyMeasurable g).mul (Lp.aestronglyMeasurable f)
  have h_norm_eq : (fun x => ‖g x * f x‖) =ᵐ[μ] fun x => ‖g x‖ * ‖f x‖ :=
    Filter.Eventually.of_forall (fun x => by simp [norm_mul])
  -- Step 2: `|∫ g·f| ≤ ∫ |g·f| = ∫ ‖g‖·‖f‖`.
  have h1 : ‖∫ x, g x * f x ∂μ‖ ≤ ∫ x, ‖g x * f x‖ ∂μ :=
    norm_integral_le_integral_norm _
  -- Step 3: the L¹ norm of the pointwise product is bounded by Hölder.
  -- `MemLp.mul' : MemLp f_arg q_arg μ → MemLp φ p_arg μ → [HolderTriple p_arg q_arg r]
  --                → MemLp (fun x ↦ φ x * f_arg x) r μ`.
  -- We instantiate with `φ = g` (in `Lq`) and `f_arg = f` (in `Lp`), needing
  -- `HolderTriple q p 1`. This is provided by `ENNReal.HolderConjugate.symm`.
  have hmemL1 : MemLp (fun x => g x * f x) 1 μ := by
    haveI : ENNReal.HolderTriple q p 1 := inferInstance
    exact MemLp.mul' (Lp.memLp f) (Lp.memLp g)
  have h_int : Integrable (fun x => ‖g x * f x‖) μ :=
    (memLp_one_iff_integrable.mp hmemL1).norm
  -- Step 4: rewrite as Bochner integral of `‖g‖·‖f‖` and bound by eLpNorm.
  have h2 : ∫ x, ‖g x * f x‖ ∂μ = ∫ x, ‖g x‖ * ‖f x‖ ∂μ :=
    integral_congr_ae h_norm_eq
  -- Step 5: `∫ ‖g‖·‖f‖ = (eLpNorm (g * f) 1 μ).toReal`.
  have h_toReal : ∫ x, ‖g x * f x‖ ∂μ = (eLpNorm (fun x => g x * f x) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => norm_nonneg _))
      hae.norm]
    congr 1
    apply lintegral_congr_ae
    filter_upwards with x
    rw [ofReal_norm_eq_enorm]
  -- Step 6: apply Hölder for `eLpNorm` to bound by `‖g‖ * ‖f‖` (as ℝ≥0∞).
  have h_holder : eLpNorm (fun x => g x * f x) 1 μ ≤ eLpNorm g q μ * eLpNorm f p μ := by
    -- `eLpNorm_smul_le_mul_eLpNorm` with HolderTriple q p 1.
    have := MeasureTheory.eLpNorm_smul_le_mul_eLpNorm (μ := μ) (𝕜 := ℝ) (p := q) (q := p) (r := 1)
      (f := (f : E → ℝ)) (φ := (g : E → ℝ))
      (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
    simpa [Pi.smul_apply', smul_eq_mul] using this
  -- Convert the eLpNorm bound to a real bound.
  have hg_top : eLpNorm g q μ ≠ ∞ := (Lp.memLp g).eLpNorm_ne_top
  have hf_top : eLpNorm f p μ ≠ ∞ := (Lp.memLp f).eLpNorm_ne_top
  have h_mul_top : eLpNorm g q μ * eLpNorm f p μ ≠ ∞ :=
    ENNReal.mul_ne_top hg_top hf_top
  have h_holder_toReal :
      (eLpNorm (fun x => g x * f x) 1 μ).toReal ≤
        (eLpNorm g q μ).toReal * (eLpNorm f p μ).toReal := by
    have := ENNReal.toReal_mono h_mul_top h_holder
    simpa [ENNReal.toReal_mul] using this
  -- Recall the Lp norm definition on `LpOn`.
  have hg_def : ‖g‖ = (eLpNorm g q μ).toReal := LpOn.norm_eq g
  have hf_def : ‖f‖ = (eLpNorm f p μ).toReal := LpOn.norm_eq f
  -- Combine.
  calc ‖∫ x, g x * f x ∂μ‖
      ≤ ∫ x, ‖g x * f x‖ ∂μ := h1
    _ = (eLpNorm (fun x => g x * f x) 1 μ).toReal := h_toReal
    _ ≤ (eLpNorm g q μ).toReal * (eLpNorm f p μ).toReal := h_holder_toReal
    _ = ‖g‖ * ‖f‖ := by rw [hg_def, hf_def]

/-- **Operator-norm bound for `toDual`.** The functional associated to
`g ∈ Lq(Ω)` has operator norm at most `‖g‖`. This is the bounded
(Hölder) direction of the duality between `Lp` and `Lq`. -/
theorem LpOn.norm_toDual_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (Ω : Set E)
    (g : LpOn (d := d) q Ω) :
    ‖LpOn.toDual p q Ω g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro f
  have := LpOn.abs_integral_mul_le (d := d) (p := p) (q := q) Ω g f
  simpa [LpOn.toDual_apply_apply, Real.norm_eq_abs] using this

end LpSpaces
