/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.RectangleRegularizer
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet

/-!
# The regularized operator `A_ε`

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*: the shifted derivatives
`F̃_j`, `F̃_m` (`F transformation`, `par. der. F`, lines 1022-1030), the regularized operator
`A_ε` (`reg. operator`, lines 1039-1044) and its three parts (`Split_operator`, lines 1063-1074).

## Setting

`T > 0`; `q : ℝ` with `1 < q` is the Sobolev exponent (the space is
`W = W^{1,q}_0(Ω) = RectW1p0` with exponent `ENNReal.ofReal q`, as for the library's
`RectW1p0.regularizer`); `ε > 0`; `H`, `m₀`, `m_T` are as in the paper, `φ⁰ = phi0 T m₀ mT`.
The definitions need none of the paper's assumptions: they are total, and the assumptions
(Assumptions 1-3 and `l + 1 ≤ q`) are used in `Existence.OperatorBounds`.

## Definitions

* `Ftj`, `Ftm`: `F̃_j(t,x,j,m) = -F_j(x, -j - φ⁰_t, m + φ⁰_x)` and
  `F̃_m(t,x,j,m) = F_m(x, -j - φ⁰_t, m + φ⁰_x)`.
* `projX` is `b ↦ max (b + φ⁰_x) 0 - φ⁰_x`: the density argument, projected onto `{b + φ⁰_x ≥ 0}`.
* `Gj`, `Gm`: the coefficients `F̃_j(t,x,w_t,w_x+ε)` and `F̃_m(t,x,w_t,w_x+ε)` of the paper, with
  `w_x` replaced by `projX w_x`. For `w ∈ M₀⁺` the projection is the identity almost everywhere
  (`OperatorBounds.Gj_ae_eq_Ftj`); for every other `w` it makes the density at least `ε`. This is
  the choice of formalization that makes `A_ε` a total map `W → W'`, as
  `AnalysisBase.Monotone.exists_strong_vi` needs.
* `lpDual`, `lpDualOr`: integration against an `L^{q'}` function, as an element of the dual of
  `L^q`; `lpDualOr` is `0` if the function is not in `L^{q'}`.
* `perspPart`, `rankPart`, `regPart`: the three parts of `Split_operator`, elements of
  `StrongDual ℝ W`; `regOperator = perspPart + rankPart + regPart`.

`lpDualOr` falls back to `0` when the function is not in `L^{q'}`; under the paper's assumptions
this never happens (`OperatorBounds.memLp_Gj` and the following), and
`OperatorBounds.regOperator_apply` is the integral formula of the paper.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev
open scoped ENNReal

namespace RankingMFPChallenge.Existence

/-! ## 1. Integration against an `L^{q'}` function -/

/-- Integration against `g ∈ L^{p'}` as an element of the dual of `L^p` (`p' = conjExponent p`). -/
def lpDual {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (g : α → ℝ)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent p)) μ) :
    StrongDual ℝ (Lp ℝ (ENNReal.ofReal p) μ) := by
  let q := Real.conjExponent p
  have hpq := Real.HolderConjugate.conjExponent hp
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  letI : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal q) (ENNReal.ofReal p)
    (hg.toLp g)

/-- The value of `lpDual`: `f ↦ ∫ g f`. -/
theorem lpDual_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (g : α → ℝ)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent p)) μ)
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    lpDual μ hp g hg f = ∫ x, g x * f x ∂μ := by
  unfold lpDual
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  simp [hx]

open scoped Classical in
/-- `lpDual` of `g` if `g ∈ L^{p'}`, and `0` otherwise. -/
def lpDualOr {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (g : α → ℝ) :
    StrongDual ℝ (Lp ℝ (ENNReal.ofReal p) μ) :=
  if h : MemLp g (ENNReal.ofReal (Real.conjExponent p)) μ then lpDual μ hp g h else 0

theorem lpDualOr_of_memLp {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {g : α → ℝ}
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent p)) μ) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    lpDualOr μ hp g f = ∫ x, g x * f x ∂μ := by
  classical
  simp only [lpDualOr, dif_pos hg]
  exact lpDual_apply μ hp g hg f

/-! ## 2. The shifted derivatives `F̃_j`, `F̃_m` -/

/-- `F̃_j(t, x, j, m) = -F_j(x, -j - φ⁰_t, m + φ⁰_x)` (`par. der. F`, line 1027). -/
def Ftj (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (t x j m : ℝ) : ℝ :=
  -(Fj H x (-j - partialT T (phi0 T m₀ mT) (t, x)) (m + partialX T (phi0 T m₀ mT) (t, x)))

/-- `F̃_m(t, x, j, m) = F_m(x, -j - φ⁰_t, m + φ⁰_x)` (`par. der. F`, line 1029). -/
def Ftm (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (t x j m : ℝ) : ℝ :=
  Fm H x (-j - partialT T (phi0 T m₀ mT) (t, x)) (m + partialX T (phi0 T m₀ mT) (t, x))

/-- The projection `b ↦ max (b + φ⁰_x(z)) 0 - φ⁰_x(z)` of the derivative `w_x` onto
`{b + φ⁰_x ≥ 0}`: the identity where `b + φ⁰_x ≥ 0`. -/
def projX (T : ℝ) (m₀ mT : ℝ → ℝ) (z : SpaceTime) (b : ℝ) : ℝ :=
  max (b + partialX T (phi0 T m₀ mT) z) 0 - partialX T (phi0 T m₀ mT) z

/-- The coefficient `F̃_j(z, a, b + ε)` of `ζ_t`, with `b` projected by `projX`
(`reg. operator`, line 1041; `a = w_t(z)`, `b = w_x(z)`). -/
def Gj (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (ε : ℝ) (z : SpaceTime) (a b : ℝ) : ℝ :=
  Ftj H T m₀ mT z.1 z.2 a (projX T m₀ mT z b + ε)

/-- The coefficient `F̃_m(z, a, b + ε)` of `ζ_x`, with `b` projected by `projX`
(`reg. operator`, line 1041). -/
def Gm (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (ε : ℝ) (z : SpaceTime) (a b : ℝ) : ℝ :=
  Ftm H T m₀ mT z.1 z.2 a (projX T m₀ mT z b + ε)

/-! ## 3. The operator -/

/-- `w`, `w_t`, `w_x` of an element of `W = W^{1,q}_0(Ω)`, as functions on the plane
(representatives of `L^q` classes). -/
abbrev Wv {T : ℝ} (hT : 0 < T) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (w : W hT (ENNReal.ofReal q)) : SpaceTime → ℝ :=
  RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w

/-- `w_t` (see `Wv`). -/
abbrev Wt {T : ℝ} (hT : 0 < T) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (w : W hT (ENNReal.ofReal q)) : SpaceTime → ℝ :=
  RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w

/-- `w_x` (see `Wv`). -/
abbrev Wx {T : ℝ} (hT : 0 < T) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (w : W hT (ENNReal.ofReal q)) : SpaceTime → ℝ :=
  RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w

/-- The perspective part `𝒜_F̃` of `Split_operator` (line 1065):
`⟨𝒜_F̃ w, ζ⟩ = ∫ F̃_j(t,x,w_t,w_x+ε) ζ_t + F̃_m(t,x,w_t,w_x+ε) ζ_x`. -/
def perspPart (H : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) (ε : ℝ) (w : W hT (ENNReal.ofReal q)) :
    StrongDual ℝ (W hT (ENNReal.ofReal q)) :=
  (lpDualOr (rectMeasure 0 T 0 1) hq
      (fun z => Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z))).comp
      (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q)) +
    (lpDualOr (rectMeasure 0 T 0 1) hq
      (fun z => Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z))).comp
      (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q))

/-- The ranking part `𝒜_g` of `Split_operator` (line 1067): `⟨𝒜_g w, ζ⟩ = ∫ (w + φ⁰) ζ_x`. -/
def rankPart {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (w : W hT (ENNReal.ofReal q)) : StrongDual ℝ (W hT (ENNReal.ofReal q)) :=
  (lpDualOr (rectMeasure 0 T 0 1) hq (fun z => Wv hT q w z + phi0 T m₀ mT z)).comp
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q))

/-- The regularizing part `𝒜_reg` of `Split_operator` (lines 1069-1071): `ε` times the library's
`q`-Laplacian regularizer `RectW1p0.regularizer`. -/
def regPart {T : ℝ} (hT : 0 < T) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) (ε : ℝ)
    (w : W hT (ENNReal.ofReal q)) : StrongDual ℝ (W hT (ENNReal.ofReal q)) :=
  ε • RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq w

/-- The regularized operator `A_ε : W → W'` (`reg. operator`, lines 1039-1044), a total map:
`A_ε = 𝒜_F̃ + 𝒜_g + 𝒜_reg`. On `M₀⁺` it is the paper's operator
(`OperatorBounds.regOperator_apply`); outside `M₀⁺` it is the operator of the projected density
`max (w_x + φ⁰_x) 0`. -/
def regOperator (H : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) (ε : ℝ) (w : W hT (ENNReal.ofReal q)) :
    StrongDual ℝ (W hT (ENNReal.ofReal q)) :=
  perspPart H hT m₀ mT hq ε w + rankPart hT m₀ mT hq w + regPart hT hq ε w

theorem regOperator_eq (H : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) (ε : ℝ) (w : W hT (ENNReal.ofReal q)) :
    regOperator H hT m₀ mT hq ε w =
      perspPart H hT m₀ mT hq ε w + rankPart hT m₀ mT hq w + regPart hT hq ε w :=
  rfl

end RankingMFPChallenge.Existence
end
