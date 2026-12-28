/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongAssembly
import Papers.GomesUcer2026.CrossShift
import AnalysisBase.BoundedVariation.CylinderLinearTest

/-!
# The class `AdmissibleBV` is stable under the operations of `weak.is.strong`

This file proves the three facts that the proof of Theorem `weak.is.strong` uses in one sentence
each (`main.tex` 2788-2796, 2823-2836, 2843-2852) and that `StrongAssembly.lean` collected in the
hypothesis `BVAlgebra`:

* `admissible_convex`: `(1-λ)u + λυ` is admissible when `u` and `υ` are, for `λ ∈ [0,1]`;
* `admissible_add_test`: `u + εφ` is admissible, with `ℓ = ℓ_u - εDφ`, for a periodic `C¹` test
  `φ` with `φ(T,·) = 0`;
* `admissible_uT`: the time-independent terminal datum `u_T` is admissible.

The hypotheses are what the paper's sentences use and what is available for the weak solution:
`u` is admissible (`admissible_of_weak`), `m ≥ 0` almost everywhere and `m ∈ L¹`. The statement
`ConvexAdmissible` of `StrongTransport.lean` quantifies over arbitrary `(u, gr, τ, a, bT)` and is
not a statement about arbitrary data; for the weak solution it is `convexAdmissible_of_admissible`.

The shift condition `(mDupsilon-shift-L1)` is packaged as `ShiftBound`, with the stability lemmas
`ShiftBound.of_dom` and `ShiftBound.of_bdd`; the `hjb_upper` condition as `HJBUpper`, with
`HJBUpper.convex`, `HJBUpper.add_test` and `hjbUpper_of_memLp_top`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Shift

variable {d : ℕ} {T α : ℝ}

/-- The condition `(mDupsilon-shift-L1)` for a field `p`: `m |p(· + s, · + y)|^α` has integrals on
`(0,T-s) × 𝕋ᵈ` bounded uniformly in `(s,y)`. -/
def ShiftBound (m : Q d → ℝ) (p : Q d → E d) (α T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ y : UnitAddTorus (Fin d),
    Integrable (fun z : Q d => m z * ‖p (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
    (∫ z, m z * ‖p (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C

/-- A pointwise a.e. property on the cylinder of height `T` holds a.e. at the shifted points. -/
theorem ae_shifted' {s : ℝ} (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) {P : Q d → Prop}
    (h : ∀ᵐ w ∂cylinderMeasure d T, P w) :
    ∀ᵐ z ∂cylinderMeasure d (T - s), P (z.1 + s, z.2 + y) :=
  (measurePreserving_shift hs y).quasiMeasurePreserving.ae (ae_restrict_of_ae h)

theorem ae_nonneg_sub {s : ℝ} (hs : 0 ≤ s) {m : Q d → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ m z :=
  (Measure.absolutelyContinuous_of_le (cylinderMeasure_sub_le hs)).ae_le hm0

/-- The `α`-th power of a combination of norms. -/
theorem rpow_norm_le {α : ℝ} (hα : 1 ≤ α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y z : E d}
    (h : ‖x‖ ≤ a * ‖y‖ + b * ‖z‖) :
    ‖x‖ ^ α ≤ 2 ^ (α - 1) * a ^ α * ‖y‖ ^ α + 2 ^ (α - 1) * b ^ α * ‖z‖ ^ α := by
  have h0 : 0 ≤ α := by linarith
  calc ‖x‖ ^ α ≤ (a * ‖y‖ + b * ‖z‖) ^ α := Real.rpow_le_rpow (norm_nonneg _) h h0
    _ ≤ 2 ^ (α - 1) * ((a * ‖y‖) ^ α + (b * ‖z‖) ^ α) :=
        rpow_add_le_two_pow hα (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))
    _ = _ := by
        rw [Real.mul_rpow ha (norm_nonneg _), Real.mul_rpow hb (norm_nonneg _)]
        ring

/-- **Stability of the shift condition under domination.** If `‖p'‖^α ≤ A ‖p‖^α + B ‖q‖^α`
pointwise and `p`, `q` satisfy the shift condition, so does `p'`. -/
theorem ShiftBound.of_dom {m : Q d → ℝ} {p q p' : Q d → E d}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hp' : AEStronglyMeasurable p' (cylinderMeasure d T)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdom : ∀ w, ‖p' w‖ ^ α ≤ A * ‖p w‖ ^ α + B * ‖q w‖ ^ α)
    (h₁ : ShiftBound m p α T) (h₂ : ShiftBound m q α T) : ShiftBound m p' α T := by
  obtain ⟨C₁, hC₁, k₁⟩ := h₁
  obtain ⟨C₂, hC₂, k₂⟩ := h₂
  refine ⟨A * C₁ + B * C₂, by positivity, fun s hs y => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  obtain ⟨i1, j1⟩ := k₁ s hs y
  obtain ⟨i2, j2⟩ := k₂ s hs y
  have hm0' := ae_nonneg_sub hs0 hm0
  have hmeas : AEStronglyMeasurable
      (fun z : Q d => m z * ‖p' (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) :=
    (aestronglyMeasurable_sub hs0 hmm).mul
      ((aestronglyMeasurable_shifted hs0 y hp').norm.aemeasurable.pow_const α).aestronglyMeasurable
  have hbd : Integrable (fun z : Q d => A * (m z * ‖p (z.1 + s, z.2 + y)‖ ^ α) +
      B * (m z * ‖q (z.1 + s, z.2 + y)‖ ^ α)) (cylinderMeasure d (T - s)) :=
    (i1.const_mul A).add (i2.const_mul B)
  have hle : ∀ᵐ z ∂cylinderMeasure d (T - s), m z * ‖p' (z.1 + s, z.2 + y)‖ ^ α ≤
      A * (m z * ‖p (z.1 + s, z.2 + y)‖ ^ α) + B * (m z * ‖q (z.1 + s, z.2 + y)‖ ^ α) := by
    filter_upwards [hm0'] with z hz
    have := mul_le_mul_of_nonneg_left (hdom (z.1 + s, z.2 + y)) hz
    calc m z * ‖p' (z.1 + s, z.2 + y)‖ ^ α
        ≤ m z * (A * ‖p (z.1 + s, z.2 + y)‖ ^ α + B * ‖q (z.1 + s, z.2 + y)‖ ^ α) := this
      _ = _ := by ring
  have hnn : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ m z * ‖p' (z.1 + s, z.2 + y)‖ ^ α := by
    filter_upwards [hm0'] with z hz
    exact mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨hbd.mono' hmeas ?_, ?_⟩
  · filter_upwards [hle, hnn] with z h1 h2
    rw [Real.norm_of_nonneg h2]
    exact h1
  · calc (∫ z, m z * ‖p' (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s))
        ≤ ∫ z, (A * (m z * ‖p (z.1 + s, z.2 + y)‖ ^ α) +
            B * (m z * ‖q (z.1 + s, z.2 + y)‖ ^ α)) ∂cylinderMeasure d (T - s) :=
          integral_mono_of_nonneg hnn hbd hle
      _ = A * (∫ z, m z * ‖p (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) +
            B * ∫ z, m z * ‖q (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s) := by
          rw [integral_add (i1.const_mul A) (i2.const_mul B), integral_const_mul,
            integral_const_mul]
      _ ≤ A * C₁ + B * C₂ := add_le_add (mul_le_mul_of_nonneg_left j1 hA)
          (mul_le_mul_of_nonneg_left j2 hB)

/-- A field bounded almost everywhere satisfies the shift condition when `m ∈ L¹`, `m ≥ 0`. -/
theorem ShiftBound.of_bdd {m : Q d → ℝ} {q : Q d → E d} (hα : 0 < α)
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hmint : Integrable m (cylinderMeasure d T))
    (hq : AEStronglyMeasurable q (cylinderMeasure d T)) {M : ℝ}
    (hM : ∀ᵐ w ∂cylinderMeasure d T, ‖q w‖ ≤ M) : ShiftBound m q α T := by
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hint0 : 0 ≤ ∫ z, m z ∂cylinderMeasure d T := integral_nonneg_of_ae hm0
  refine ⟨M' ^ α * ∫ z, m z ∂cylinderMeasure d T,
    mul_nonneg (Real.rpow_nonneg hM'0 _) hint0, fun s hs y => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  have hm0' := ae_nonneg_sub hs0 hm0
  have hmeas : AEStronglyMeasurable
      (fun z : Q d => m z * ‖q (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) :=
    (aestronglyMeasurable_sub hs0 hmint.aestronglyMeasurable).mul
      ((aestronglyMeasurable_shifted hs0 y hq).norm.aemeasurable.pow_const α).aestronglyMeasurable
  have hmI : Integrable m (cylinderMeasure d (T - s)) := integrable_sub hs0 hmint
  have hle : ∀ᵐ z ∂cylinderMeasure d (T - s), m z * ‖q (z.1 + s, z.2 + y)‖ ^ α ≤
      M' ^ α * m z := by
    filter_upwards [hm0', ae_shifted' hs0 y hM] with z hz hq'
    have : ‖q (z.1 + s, z.2 + y)‖ ^ α ≤ M' ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) (hq'.trans (le_max_left _ _)) hα.le
    calc m z * ‖q (z.1 + s, z.2 + y)‖ ^ α ≤ m z * M' ^ α :=
          mul_le_mul_of_nonneg_left this hz
      _ = _ := mul_comm _ _
  have hnn : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ m z * ‖q (z.1 + s, z.2 + y)‖ ^ α := by
    filter_upwards [hm0'] with z hz
    exact mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨(hmI.const_mul (M' ^ α)).mono' hmeas ?_, ?_⟩
  · filter_upwards [hle, hnn] with z h1 h2
    rw [Real.norm_of_nonneg h2]
    exact h1
  · calc (∫ z, m z * ‖q (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s))
        ≤ ∫ z, M' ^ α * m z ∂cylinderMeasure d (T - s) :=
          integral_mono_of_nonneg hnn (hmI.const_mul _) hle
      _ = M' ^ α * ∫ z, m z ∂cylinderMeasure d (T - s) := integral_const_mul _ _
      _ ≤ M' ^ α * ∫ z, m z ∂cylinderMeasure d T :=
          mul_le_mul_of_nonneg_left (integral_sub_le hs0 hmint hm0) (Real.rpow_nonneg hM'0 _)

end Shift

section HJB

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The condition `(upsilon-HJB-upper)` for the pair `(υ_t, Dυ)`: there is a slack `ℓ ∈ L^∞` with
`(-υ_t^ac + H(Dυ + ℓ, 0))⁺ ∈ L^{β'}`. -/
def HJBUpper (D : Data d T α β b g) (τυ : SignedMeasure (Q d)) (gυ : Q d → E d) : Prop :=
  ∃ ℓ : Q d → E d, MemLp ℓ ⊤ (cylinderMeasure d T) ∧
    MemLp (fun z => max (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z + ℓ z) 0) 0)
      (ENNReal.ofReal (bp β)) (cylinderMeasure d T)

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
/-- The Radon-Nikodym derivative of a linear combination. -/
theorem rnDeriv_lincomb (τ σ : SignedMeasure (Q d)) (c e : ℝ) :
    ((c • τ + e • σ).rnDeriv (cylinderMeasure d T)) =ᵐ[cylinderMeasure d T]
      fun z => c * τ.rnDeriv (cylinderMeasure d T) z + e * σ.rnDeriv (cylinderMeasure d T) z := by
  have h1 := SignedMeasure.rnDeriv_add (c • τ) (e • σ) (cylinderMeasure d T)
  have h2 := SignedMeasure.rnDeriv_smul τ (cylinderMeasure d T) c
  have h3 := SignedMeasure.rnDeriv_smul σ (cylinderMeasure d T) e
  filter_upwards [h1, h2, h3] with z e1 e2 e3
  rw [e1, Pi.add_apply, e2, e3]
  simp

include D in
theorem aesm_hjb {τυ : SignedMeasure (Q d)} {p : Q d → E d}
    (hp : AEStronglyMeasurable p (cylinderMeasure d T)) :
    AEStronglyMeasurable
      (fun z => max (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (p z) 0) 0)
      (cylinderMeasure d T) :=
  ((((SignedMeasure.measurable_rnDeriv τυ _).neg.aestronglyMeasurable).add
    (aesm_H_comp D hp (aestronglyMeasurable_const (b := (0 : ℝ≥0))))).aemeasurable.max
      aemeasurable_const).aestronglyMeasurable

/-- `(upsilon-HJB-upper)` is stable under convex combinations: the slack `λ ℓ` is admissible for
`(1-λ)u + λυ` (`main.tex` 2789-2796), by the convexity of `H(z,·,0)`. -/
theorem HJBUpper.convex {τ₁ τ₂ : SignedMeasure (Q d)} {g₁ g₂ : Q d → E d}
    (hg₁ : AEStronglyMeasurable g₁ (cylinderMeasure d T))
    (hg₂ : AEStronglyMeasurable g₂ (cylinderMeasure d T))
    (h₁ : HJBUpper D τ₁ g₁) (h₂ : HJBUpper D τ₂ g₂) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    HJBUpper D ((1 - lam) • τ₁ + lam • τ₂) (fun z => (1 - lam) • g₁ z + lam • g₂ z) := by
  obtain ⟨ℓ₁, hℓ₁, hm₁⟩ := h₁
  obtain ⟨ℓ₂, hℓ₂, hm₂⟩ := h₂
  have hl1 : 0 ≤ 1 - lam := sub_nonneg.2 h1
  refine ⟨fun z => (1 - lam) • ℓ₁ z + lam • ℓ₂ z,
    (hℓ₁.const_smul (1 - lam)).add (hℓ₂.const_smul lam), ?_⟩
  have hgm : AEStronglyMeasurable (fun z => ((1 - lam) • g₁ z + lam • g₂ z) +
      ((1 - lam) • ℓ₁ z + lam • ℓ₂ z)) (cylinderMeasure d T) :=
    ((hg₁.const_smul (1 - lam)).add (hg₂.const_smul lam)).add
      (((hℓ₁.const_smul (1 - lam)).add (hℓ₂.const_smul lam)).aestronglyMeasurable)
  refine MemLp.mono' ((hm₁.const_mul (1 - lam)).add (hm₂.const_mul lam)) (aesm_hjb D hgm) ?_
  filter_upwards [rnDeriv_lincomb (T := T) τ₁ τ₂ (1 - lam) lam, H_convexOn D] with z hz hc
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  have hconv := (hc 0).2 (mem_univ (g₁ z + ℓ₁ z)) (mem_univ (g₂ z + ℓ₂ z)) hl1 h0
    (by ring)
  have e : ((1 - lam) • g₁ z + lam • g₂ z) + ((1 - lam) • ℓ₁ z + lam • ℓ₂ z) =
      (1 - lam) • (g₁ z + ℓ₁ z) + lam • (g₂ z + ℓ₂ z) := by module
  rw [e, hz]
  simp only [smul_eq_mul] at hconv
  set A₁ := -(τ₁.rnDeriv (cylinderMeasure d T) z) + D.H z (g₁ z + ℓ₁ z) 0
  set A₂ := -(τ₂.rnDeriv (cylinderMeasure d T) z) + D.H z (g₂ z + ℓ₂ z) 0
  have m1 := mul_le_mul_of_nonneg_left (le_max_left A₁ 0) hl1
  have m2 := mul_le_mul_of_nonneg_left (le_max_left A₂ 0) h0
  have m3 := mul_nonneg hl1 (le_max_right A₁ 0)
  have m4 := mul_nonneg h0 (le_max_right A₂ 0)
  simp only [Pi.add_apply]
  refine max_le ?_ (by linarith)
  have : -((1 - lam) * τ₁.rnDeriv (cylinderMeasure d T) z +
      lam * τ₂.rnDeriv (cylinderMeasure d T) z) +
      D.H z ((1 - lam) • (g₁ z + ℓ₁ z) + lam • (g₂ z + ℓ₂ z)) 0 ≤
      (1 - lam) * A₁ + lam * A₂ := by
    simp only [A₁, A₂]
    nlinarith
  linarith

/-- `(upsilon-HJB-upper)` is stable under adding a `C¹` test: with `ℓ' = ℓ - εq`, the slack
cancels `ε q` and `(υ + εφ)_t^ac = υ_t^ac + εφ_t` (`main.tex` 2829-2833). -/
theorem HJBUpper.add_test {τ : SignedMeasure (Q d)} {g₁ : Q d → E d}
    (hg : AEStronglyMeasurable g₁ (cylinderMeasure d T)) (h : HJBUpper D τ g₁) {f : Q d → ℝ}
    (hf : MemLp f ⊤ (cylinderMeasure d T)) {q : Q d → E d} (hq : MemLp q ⊤ (cylinderMeasure d T))
    (ε : ℝ) :
    HJBUpper D (τ + ε • (cylinderMeasure d T).withDensityᵥ f) (fun z => g₁ z + ε • q z) := by
  obtain ⟨ℓ, hℓ, hm⟩ := h
  refine ⟨fun z => ℓ z - ε • q z, hℓ.sub (hq.const_smul ε), ?_⟩
  have hfi : Integrable f (cylinderMeasure d T) := hf.integrable le_top
  have hf' : MemLp f (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := hf.mono_exponent le_top
  have hgm : AEStronglyMeasurable (fun z => (g₁ z + ε • q z) + (ℓ z - ε • q z))
      (cylinderMeasure d T) :=
    (hg.add (hq.aestronglyMeasurable.const_smul ε)).add
      ((hℓ.aestronglyMeasurable).sub (hq.aestronglyMeasurable.const_smul ε))
  refine MemLp.mono' (hm.add (hf'.norm.const_mul |ε|)) (aesm_hjb D hgm) ?_
  filter_upwards [rnDeriv_add_test τ ε hfi] with z hz
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  have e : (g₁ z + ε • q z) + (ℓ z - ε • q z) = g₁ z + ℓ z := by abel
  rw [e, hz]
  simp only [Pi.add_apply]
  set A := -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (g₁ z + ℓ z) 0
  have habs : -(ε * f z) ≤ |ε| * ‖f z‖ := by
    rw [Real.norm_eq_abs, ← abs_mul]
    exact neg_le_abs _
  have hA := le_max_left A 0
  have hA' := le_max_right A 0
  have hn : 0 ≤ |ε| * ‖f z‖ := by positivity
  refine max_le ?_ (by linarith)
  have : -(τ.rnDeriv (cylinderMeasure d T) z + ε * f z) + D.H z (g₁ z + ℓ z) 0 =
      A + -(ε * f z) := by simp only [A]; ring
  linarith

/-- A field in `L^∞` satisfies `(upsilon-HJB-upper)` with `υ_t = 0` and `ℓ = 0`: `H(z,q,0)⁺` is
bounded by `C (|q|^α + V)` (`main.tex` 2846-2851). -/
theorem hjbUpper_of_memLp_top {q : Q d → E d} (hq : MemLp q ⊤ (cylinderMeasure d T)) :
    HJBUpper D 0 q := by
  refine ⟨fun _ => 0, memLp_const 0, ?_⟩
  obtain ⟨M, hM⟩ := exists_ae_bound_of_memLp_top hq.norm
  obtain ⟨C', hC', hH⟩ := H_abs_le D
  have h0 : (0 : SignedMeasure (Q d)).rnDeriv (cylinderMeasure d T) =ᵐ[cylinderMeasure d T] 0 := by
    have := rnDeriv_withDensityᵥ (μ := cylinderMeasure d T) (f := fun _ : Q d => (0 : ℝ))
      (integrable_zero _ _ _)
    rwa [show (cylinderMeasure d T).withDensityᵥ (fun _ : Q d => (0 : ℝ)) = 0 from
      withDensityᵥ_zero] at this
  have hVm : MemLp (fun z => C' * (max M 0 ^ α + D.V z)) (ENNReal.ofReal (bp β))
      (cylinderMeasure d T) :=
    ((memLp_const (max M 0 ^ α)).add D.potential).const_mul C'
  have hgm : AEStronglyMeasurable (fun z => q z + (0 : E d)) (cylinderMeasure d T) := by
    simpa using hq.aestronglyMeasurable
  refine MemLp.mono' hVm (aesm_hjb D hgm) ?_
  filter_upwards [h0, hH, hM] with z hz1 hz2 hz3
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  have h2 := hz2 (q z + 0) 0
  rw [add_zero, NNReal.coe_zero, Real.zero_rpow (by linarith [D.hβ]), add_zero] at h2
  have h3 : ‖q z‖ ^ α ≤ max M 0 ^ α := by
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith [D.hα])
    have : ‖q z‖ ≤ M := by simpa using hz3
    exact this.trans (le_max_left _ _)
  have h4 : D.H z (q z) 0 ≤ C' * (max M 0 ^ α + D.V z) :=
    (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC'.le))
  simp only [Pi.zero_apply] at hz1
  rw [add_zero, hz1]
  refine max_le (by simpa using h4) ?_
  have := (abs_nonneg (D.H z (q z) 0)).trans h2
  have h5 : 0 ≤ C' * (‖q z‖ ^ α + D.V z) := this
  nlinarith [mul_le_mul_of_nonneg_left h3 hC'.le]

end HJB

section Admissible

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

/-- **Convex combinations of admissible values are admissible** (`main.tex` 2788-2796): if `u` and
`υ` are admissible and `m ≥ 0`, `m ∈ L¹`, then `(1-λ)u + λυ` is admissible for `λ ∈ [0,1]`, with
data combining linearly. The slack is `(1-λ)ℓ_u + λℓ_υ`. -/
theorem admissible_convex {u υ : Q d → ℝ} {gr gυ : Q d → E d} {τ τυ : SignedMeasure (Q d)}
    {a bT aυ bυ : UnitAddTorus (Fin d) → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hmint : Integrable m (cylinderMeasure d T))
    (hu : AdmissibleBV D m u gr τ a bT) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    AdmissibleBV D m (fun z => (1 - lam) * u z + lam * υ z)
      (fun z => (1 - lam) • gr z + lam • gυ z) ((1 - lam) • τ + lam • τυ)
      (fun x => (1 - lam) * a x + lam * aυ x) (fun x => (1 - lam) * bT x + lam * bυ x) := by
  have hl1 : 0 ≤ 1 - lam := sub_nonneg.2 h1
  have hα := D.hα
  have hgr := hu.grad_memLp.aestronglyMeasurable
  have hgυ := hυ.grad_memLp.aestronglyMeasurable
  refine ⟨hu.bv.lincomb _ _ hυ.bv, hu.traces.lincomb _ _ hυ.traces,
    (hu.grad_memLp.const_smul (1 - lam)).add (hυ.grad_memLp.const_smul lam),
    singularPart_lincomb_nonneg (cylinderMeasure d T) τ τυ hl1 h0 hu.sing_nonneg hυ.sing_nonneg,
    ?_, HJBUpper.convex D hgr hgυ hu.hjb_upper hυ.hjb_upper h0 h1, ?_⟩
  · filter_upwards [hu.terminal_le, hυ.terminal_le] with x hx1 hx2
    have e1 := mul_le_mul_of_nonneg_left hx1 hl1
    have e2 := mul_le_mul_of_nonneg_left hx2 h0
    have : (1 - lam) * terminalValue D x + lam * terminalValue D x = terminalValue D x := by ring
    linarith
  · change ShiftBound m (fun z => (1 - lam) • gr z + lam • gυ z) α T
    refine ShiftBound.of_dom (p := gr) (q := gυ) hm0 hmint.aestronglyMeasurable
      ((hgr.const_smul (1 - lam)).add (hgυ.const_smul lam))
      (A := 2 ^ (α - 1) * (1 - lam) ^ α) (B := 2 ^ (α - 1) * lam ^ α)
      (by positivity) (by positivity) (fun w => ?_) hu.shift hυ.shift
    refine rpow_norm_le hα.le hl1 h0 ?_
    calc ‖(1 - lam) • gr w + lam • gυ w‖ ≤ ‖(1 - lam) • gr w‖ + ‖lam • gυ w‖ := norm_add_le _ _
      _ = (1 - lam) * ‖gr w‖ + lam * ‖gυ w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hl1, Real.norm_of_nonneg h0]

/-- **`u + εφ` is admissible** (`main.tex` 2823-2836): for a periodic `C¹` test `φ` with
`φ(T,·) = 0` and any `ε`, if `u` is admissible and `m ≥ 0`, `m ∈ L¹`. The time measure is
`u_t + εφ_t dz`, the slack is `ℓ_u - εDφ`, the traces are `a + εφ(0,·)` and `bT`. -/
theorem admissible_add_test {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hmint : Integrable m (cylinderMeasure d T))
    (hu : AdmissibleBV D m u gr τ a bT) (φ : C1PeriodicTest d)
    (hφ : ∀ x, φ.toCylinder (T, x) = 0) (ε : ℝ) :
    AdmissibleBV D m (fun z => u z + ε * φ.toCylinder z) (fun z => gr z + ε • testGradient φ z)
      (τ + ε • (cylinderMeasure d T).withDensityᵥ φ.timeDeriv)
      (fun x => a x + ε * φ.toCylinder (0, x)) bT := by
  have hα := D.hα
  have hgr := hu.grad_memLp.aestronglyMeasurable
  have hDφ : MemLp (testGradient φ) ⊤ (cylinderMeasure d T) := memLp_top_testGradient φ
  have hbv := hu.bv.lincomb 1 ε (hasAnisotropicBV_c1 D.hT φ)
  have htr := hu.traces.lincomb 1 ε (hasTimeTraces_c1 D.hT φ)
  have hbv' : HasAnisotropicBV T (fun z => u z + ε * φ.toCylinder z)
      (fun z => gr z + ε • testGradient φ z)
      (τ + ε • (cylinderMeasure d T).withDensityᵥ φ.timeDeriv) := by
    simpa [testGradient] using hbv
  have htr' : HasTimeTraces T (fun z => u z + ε * φ.toCylinder z)
      (fun x => a x + ε * φ.toCylinder (0, x)) bT := by
    have e : (fun x => 1 * bT x + ε * φ.toCylinder (T, x)) = bT := by
      funext x; rw [hφ x]; ring
    rw [e] at htr
    simpa using htr
  refine ⟨hbv', htr', hu.grad_memLp.add (hDφ.mono_exponent le_top |>.const_smul ε), ?_,
    hu.terminal_le, HJBUpper.add_test D hgr hu.hjb_upper (φ.timeDeriv_memLp_top T) hDφ ε, ?_⟩
  · intro A hA
    rw [singularPart_add_withDensityᵥ]
    exact hu.sing_nonneg A hA
  · obtain ⟨M, hM⟩ := exists_ae_bound_of_memLp_top hDφ.norm
    change ShiftBound m (fun z => gr z + ε • testGradient φ z) α T
    refine ShiftBound.of_dom (p := gr) (q := testGradient φ) hm0 hmint.aestronglyMeasurable
      (hgr.add (hDφ.aestronglyMeasurable.const_smul ε))
      (A := 2 ^ (α - 1) * 1 ^ α) (B := 2 ^ (α - 1) * |ε| ^ α)
      (by positivity) (by positivity) (fun w => ?_) hu.shift
      (ShiftBound.of_bdd (by linarith) hm0 hmint hDφ.aestronglyMeasurable (M := M)
        (by simpa using hM))
    refine rpow_norm_le hα.le zero_le_one (abs_nonneg ε) ?_
    calc ‖gr w + ε • testGradient φ w‖ ≤ ‖gr w‖ + ‖ε • testGradient φ w‖ := norm_add_le _ _
      _ = 1 * ‖gr w‖ + |ε| * ‖testGradient φ w‖ := by
        rw [norm_smul, Real.norm_eq_abs, one_mul]

/-- **The terminal datum is admissible** (`main.tex` 2843-2852): `u_T`, being time independent and
`C¹`, has `Dυ = Du_T ∈ L^∞`, `υ_t = 0`, traces `u_T`, and `(H(z,Du_T,0))⁺ ∈ L^{β'}`. -/
theorem admissible_uT (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmint : Integrable m (cylinderMeasure d T)) :
    AdmissibleBV D m D.uT.toCylinder (testGradient D.uT) 0
      (fun x => D.uT.toCylinder (0, x)) (terminalValue D) := by
  have hα := D.hα
  have hDφ : MemLp (testGradient D.uT) ⊤ (cylinderMeasure d T) := memLp_top_testGradient D.uT
  have hbv := hasAnisotropicBV_c1 D.hT D.uT
  rw [timeDeriv_eq_zero_of_timeIndependent D.uT_timeIndependent] at hbv
  have h0 : (cylinderMeasure d T).withDensityᵥ (0 : Q d → ℝ) = 0 := withDensityᵥ_zero
  rw [h0] at hbv
  refine ⟨hbv, hasTimeTraces_c1 D.hT D.uT, hDφ.mono_exponent le_top, ?_,
    Eventually.of_forall fun x => le_rfl, hjbUpper_of_memLp_top D hDφ, ?_⟩
  · intro A hA
    rw [SignedMeasure.singularPart_zero]
    simp
  · obtain ⟨M, hM⟩ := exists_ae_bound_of_memLp_top hDφ.norm
    exact ShiftBound.of_bdd (by linarith) hm0 hmint hDφ.aestronglyMeasurable (M := M)
      (by simpa using hM)

/-- `ConvexAdmissible` for the weak solution: it is a consequence of the admissibility of `u`. -/
theorem convexAdmissible_of_admissible {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hmint : Integrable m (cylinderMeasure d T))
    (hu : AdmissibleBV D m u gr τ a bT) : ConvexAdmissible D m u gr τ a bT :=
  fun _ _ _ _ _ hυ _ h0 h1 => admissible_convex D hm0 hmint hu hυ h0.le h1

/-- `BVAlgebra` for the weak solution: its three facts follow from the admissibility of `u`. -/
theorem bvAlgebra_of_admissible {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hmint : Integrable m (cylinderMeasure d T))
    (hu : AdmissibleBV D m u gr τ a bT) : BVAlgebra D m u gr τ a bT where
  conv := convexAdmissible_of_admissible D hm0 hmint hu
  add_test := fun φ hφ ε _ => admissible_add_test D hm0 hmint hu φ hφ ε
  uT := admissible_uT D hm0 hmint

end Admissible

end

end Papers.GomesUcer2026
