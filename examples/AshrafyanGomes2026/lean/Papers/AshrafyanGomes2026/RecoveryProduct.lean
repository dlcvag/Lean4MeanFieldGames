/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness

/-!
# Theorem 5.5, part (a): the product rule for `TD²`

For `φ ∈ C_c^∞(Ω)` and `q ∈ W^{1,1}(Ω)` with weak gradient `(q₁, q₂)`, the paper's
`TD²(φ q) = φ TD²q + ℛ_φ[q]` (equation `eq:dense_recovery_product`, line 1437) reads, tested
against `Φ ∈ C_c^∞(Ω; ℝ²)`,
`⟨TD²(φ q), Φ⟩ = ⟨TD²q, φ Φ⟩ + ∫_Ω ℛ_φ[q] · Φ`,
with `ℛ_φ[q] = (2φ_x q₂ + 2φ_y q₁ + 2φ_{xy} q, 2φ_x q₁ - 2φ_y q₂ + (φ_{xx} - φ_{yy}) q)`.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

variable {Ω : Set (ℝ × ℝ)}

/-! ### Commuting mixed partials and the Leibniz rule -/

theorem fderiv_fderiv_apply' {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ f q w) p v = fderiv ℝ (fderiv ℝ f) p v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)) p
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem dx_dy_comm' {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    dx (dy f) p = dy (dx f) p := by
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [fderiv_fderiv_apply' hf, fderiv_fderiv_apply' hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem dx_mul {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    dx (fun q => a q * b q) = fun p => dx a p * b p + a p * dx b p := by
  funext p
  have := fderiv_fun_mul (ha p) (hb p)
  simp only [dx, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem dy_mul {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    dy (fun q => a q * b q) = fun p => dy a p * b p + a p * dy b p := by
  funext p
  have := fderiv_fun_mul (ha p) (hb p)
  simp only [dy, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem isTestFn_mul {a b : ℝ × ℝ → ℝ} (ha : IsTestFn Ω a) (hb : IsTestFn Ω b) :
    IsTestFn Ω (fun p => a p * b p) :=
  ⟨ha.1.mul hb.1, ha.2.1.mul_right, tsupport_mul_subset_left.trans ha.2.2⟩

theorem dd_mul {φ f : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) (hf : IsTestFn Ω f) (p : ℝ × ℝ) :
    dx (dy fun q => φ q * f q) p =
        dx (dy φ) p * f p + dy φ p * dx f p + dx φ p * dy f p + φ p * dx (dy f) p ∧
    dx (dx fun q => φ q * f q) p =
        dx (dx φ) p * f p + 2 * (dx φ p * dx f p) + φ p * dx (dx f) p ∧
    dy (dy fun q => φ q * f q) p =
        dy (dy φ) p * f p + 2 * (dy φ p * dy f p) + φ p * dy (dy f) p := by
  have dφ := tf_differentiable hφ
  have df := tf_differentiable hf
  have dφx := tf_differentiable (isTestFn_dx hφ)
  have dφy := tf_differentiable (isTestFn_dy hφ)
  have dfx := tf_differentiable (isTestFn_dx hf)
  have dfy := tf_differentiable (isTestFn_dy hf)
  have m1 : Differentiable ℝ (fun q => dy φ q * f q) := dφy.mul df
  have m2 : Differentiable ℝ (fun q => φ q * dy f q) := dφ.mul dfy
  have m3 : Differentiable ℝ (fun q => dx φ q * f q) := dφx.mul df
  have m4 : Differentiable ℝ (fun q => φ q * dx f q) := dφ.mul dfx
  refine ⟨?_, ?_, ?_⟩
  · rw [dy_mul dφ df, dx_add m1 m2, dx_mul dφy df, dx_mul dφ dfy]
    ring
  · rw [dx_mul dφ df, dx_add m3 m4, dx_mul dφx df, dx_mul dφ dfx]
    ring
  · rw [dy_mul dφ df, dy_add m1 m2, dy_mul dφy df, dy_mul dφ dfy]
    ring

/-! ### The remainder -/

/-- The remainder `ℛ_φ[q]` of the product rule, first component, for `q` with gradient `(q₁, q₂)`.
-/
def remR₁ (φ q q₁ q₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * dx φ p * q₂ p + 2 * dy φ p * q₁ p + 2 * dx (dy φ) p * q p

/-- The remainder `ℛ_φ[q]`, second component. -/
def remR₂ (φ q q₁ q₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * dx φ p * q₁ p - 2 * dy φ p * q₂ p + (dx (dx φ) p - dy (dy φ) p) * q p

/-- The auxiliary test functions `U_a`, `U_b`, `T_c` of the product rule. -/
def prodUa (φ Φ₁ Φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (dx φ p * Φ₁ p) - 2 * (dy φ p * Φ₂ p)

/-- The auxiliary test function `U_b`. -/
def prodUb (φ Φ₁ Φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (dy φ p * Φ₁ p) + 2 * (dx φ p * Φ₂ p)

/-- The auxiliary test function `T_c`. -/
def prodTc (φ Φ₁ Φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (dx (dy φ) p * Φ₁ p) + (dx (dx φ) p - dy (dy φ) p) * Φ₂ p

theorem isTestFn_prodUa {φ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) (h1 : IsTestFn Ω Φ₁)
    (h2 : IsTestFn Ω Φ₂) : IsTestFn Ω (prodUa φ Φ₁ Φ₂) :=
  isTestFn_sub (isTestFn_const_mul (isTestFn_mul (isTestFn_dx hφ) h1) 2)
    (isTestFn_const_mul (isTestFn_mul (isTestFn_dy hφ) h2) 2)

theorem isTestFn_prodUb {φ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) (h1 : IsTestFn Ω Φ₁)
    (h2 : IsTestFn Ω Φ₂) : IsTestFn Ω (prodUb φ Φ₁ Φ₂) :=
  isTestFn_add (isTestFn_const_mul (isTestFn_mul (isTestFn_dy hφ) h1) 2)
    (isTestFn_const_mul (isTestFn_mul (isTestFn_dx hφ) h2) 2)

theorem isTestFn_prodTc {φ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) (h1 : IsTestFn Ω Φ₁)
    (h2 : IsTestFn Ω Φ₂) : IsTestFn Ω (prodTc φ Φ₁ Φ₂) :=
  isTestFn_add (isTestFn_const_mul (isTestFn_mul (isTestFn_dx (isTestFn_dy hφ)) h1) 2)
    (isTestFn_mul (isTestFn_sub (isTestFn_dx (isTestFn_dx hφ))
      (isTestFn_dy (isTestFn_dy hφ))) h2)

theorem remR_dot (φ q q₁ q₂ Φ₁ Φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    remR₁ φ q q₁ q₂ p * Φ₁ p + remR₂ φ q q₁ q₂ p * Φ₂ p =
      q₂ p * prodUa φ Φ₁ Φ₂ p + q₁ p * prodUb φ Φ₁ Φ₂ p + q p * prodTc φ Φ₁ Φ₂ p := by
  simp only [remR₁, remR₂, prodUa, prodUb, prodTc]
  ring

/-- The pointwise product rule for the kernel of the pairing:
`K(φΦ) = φ K(Φ) + ∂_y U_a + ∂_x U_b - T_c`. -/
theorem kern_mul {φ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) (h1 : IsTestFn Ω Φ₁)
    (h2 : IsTestFn Ω Φ₂) (p : ℝ × ℝ) :
    kern (fun q => φ q * Φ₁ q) (fun q => φ q * Φ₂ q) p =
      φ p * kern Φ₁ Φ₂ p + (dy (prodUa φ Φ₁ Φ₂) p + dx (prodUb φ Φ₁ Φ₂) p - prodTc φ Φ₁ Φ₂ p) := by
  have dφ := tf_differentiable hφ
  have d1 := tf_differentiable h1
  have d2 := tf_differentiable h2
  have dφx := tf_differentiable (isTestFn_dx hφ)
  have dφy := tf_differentiable (isTestFn_dy hφ)
  have m1 : Differentiable ℝ (fun q => dx φ q * Φ₁ q) := dφx.mul d1
  have m2 : Differentiable ℝ (fun q => dy φ q * Φ₂ q) := dφy.mul d2
  have m3 : Differentiable ℝ (fun q => dy φ q * Φ₁ q) := dφy.mul d1
  have m4 : Differentiable ℝ (fun q => dx φ q * Φ₂ q) := dφx.mul d2
  have c1 : Differentiable ℝ (fun q => 2 * (dx φ q * Φ₁ q)) := m1.const_mul 2
  have c2 : Differentiable ℝ (fun q => 2 * (dy φ q * Φ₂ q)) := m2.const_mul 2
  have c3 : Differentiable ℝ (fun q => 2 * (dy φ q * Φ₁ q)) := m3.const_mul 2
  have c4 : Differentiable ℝ (fun q => 2 * (dx φ q * Φ₂ q)) := m4.const_mul 2
  have eUa : dy (prodUa φ Φ₁ Φ₂) p =
      2 * (dy (dx φ) p * Φ₁ p + dx φ p * dy Φ₁ p) -
        2 * (dy (dy φ) p * Φ₂ p + dy φ p * dy Φ₂ p) := by
    unfold prodUa
    rw [dy_sub c1 c2, dy_cmul m1, dy_cmul m2, dy_mul dφx d1, dy_mul dφy d2]
  have eUb : dx (prodUb φ Φ₁ Φ₂) p =
      2 * (dx (dy φ) p * Φ₁ p + dy φ p * dx Φ₁ p) +
        2 * (dx (dx φ) p * Φ₂ p + dx φ p * dx Φ₂ p) := by
    unfold prodUb
    rw [dx_add c3 c4, dx_cmul m3, dx_cmul m4, dx_mul dφy d1, dx_mul dφx d2]
  obtain ⟨e1, -, -⟩ := dd_mul hφ h1 p
  obtain ⟨-, e2, e3⟩ := dd_mul hφ h2 p
  rw [← dx_dy_comm' hφ.1 p] at eUa
  simp only [kern, prodTc]
  rw [e1, e2, e3, eUa, eUb]
  ring

/-! ### The product rule -/

/-- **The product rule** (`eq:dense_recovery_product`, line 1437), in weak form: for
`q ∈ W^{1,1}(Ω)` with weak gradient `(q₁, q₂)`, `φ ∈ C_c^∞(Ω)` and a test field `Φ`,
`⟨TD²(φ q), Φ⟩ = ⟨TD²q, φ Φ⟩ + ∫_Ω ℛ_φ[q] · Φ`. -/
theorem product_rule {q q₁ q₂ φ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hq : IntegrableOn q Ω)
    (hq₁ : IntegrableOn q₁ Ω) (hq₂ : IntegrableOn q₂ Ω) (hg : HasWeakGrad Ω q q₁ q₂)
    (hφ : IsTestFn Ω φ) (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    TD2Pairing Ω (fun p => φ p * q p) Φ₁ Φ₂ =
      TD2Pairing Ω q (fun p => φ p * Φ₁ p) (fun p => φ p * Φ₂ p) +
        ∫ p in Ω, (remR₁ φ q q₁ q₂ p * Φ₁ p + remR₂ φ q q₁ q₂ p * Φ₂ p) := by
  have tUa := isTestFn_prodUa hφ h1 h2
  have tUb := isTestFn_prodUb hφ h1 h2
  have tTc := isTestFn_prodTc hφ h1 h2
  have tK := isTestFn_kern h1 h2
  have tφΦ₁ := isTestFn_mul hφ h1
  have tφΦ₂ := isTestFn_mul hφ h2
  have tKφ := isTestFn_kern tφΦ₁ tφΦ₂
  have tφK := isTestFn_mul hφ tK
  -- integrals of `q`, `q₁`, `q₂` against test functions
  have iq : ∀ {T : ℝ × ℝ → ℝ}, IsTestFn Ω T → IntegrableOn (fun p => q p * T p) Ω :=
    fun hT => tf_integrableOn_mul hT hq
  have iq₁ : ∀ {T : ℝ × ℝ → ℝ}, IsTestFn Ω T → IntegrableOn (fun p => q₁ p * T p) Ω :=
    fun hT => tf_integrableOn_mul hT hq₁
  have iq₂ : ∀ {T : ℝ × ℝ → ℝ}, IsTestFn Ω T → IntegrableOn (fun p => q₂ p * T p) Ω :=
    fun hT => tf_integrableOn_mul hT hq₂
  have w1 := (hg _ tUa).2
  have w2 := (hg _ tUb).1
  -- `∫ q K(φΦ) = ∫ φ q K(Φ) + ∫ q B`
  have hB : ∫ p in Ω, q p * kern (fun r => φ r * Φ₁ r) (fun r => φ r * Φ₂ r) p =
      (∫ p in Ω, φ p * q p * kern Φ₁ Φ₂ p) +
        ∫ p in Ω, q p * (dy (prodUa φ Φ₁ Φ₂) p + dx (prodUb φ Φ₁ Φ₂) p - prodTc φ Φ₁ Φ₂ p) := by
    have iB : IntegrableOn (fun p => q p * (dy (prodUa φ Φ₁ Φ₂) p + dx (prodUb φ Φ₁ Φ₂) p -
        prodTc φ Φ₁ Φ₂ p)) Ω :=
      iq (isTestFn_sub (isTestFn_add (isTestFn_dy tUa) (isTestFn_dx tUb)) tTc)
    have iφ : IntegrableOn (fun p => φ p * q p * kern Φ₁ Φ₂ p) Ω :=
      (iq tφK).congr (ae_of_all _ fun p => by simp only; ring)
    rw [← integral_add iφ iB]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [kern_mul hφ h1 h2 p]
    ring
  -- `∫ q B = -∫ ℛ·Φ`
  have hR : ∫ p in Ω, (remR₁ φ q q₁ q₂ p * Φ₁ p + remR₂ φ q q₁ q₂ p * Φ₂ p) =
      ∫ p in Ω, (q₂ p * prodUa φ Φ₁ Φ₂ p + q₁ p * prodUb φ Φ₁ Φ₂ p + q p * prodTc φ Φ₁ Φ₂ p) :=
    integral_congr_ae (ae_of_all _ fun p => remR_dot φ q q₁ q₂ Φ₁ Φ₂ p)
  have hsum : ∫ p in Ω, q p * (dy (prodUa φ Φ₁ Φ₂) p + dx (prodUb φ Φ₁ Φ₂) p -
      prodTc φ Φ₁ Φ₂ p) =
      -∫ p in Ω, (q₂ p * prodUa φ Φ₁ Φ₂ p + q₁ p * prodUb φ Φ₁ Φ₂ p +
        q p * prodTc φ Φ₁ Φ₂ p) := by
    have a1 := iq (isTestFn_dy tUa)
    have a2 := iq (isTestFn_dx tUb)
    have a3 := iq tTc
    have b1 := iq₂ tUa
    have b2 := iq₁ tUb
    have s12 : IntegrableOn (fun p => q p * dy (prodUa φ Φ₁ Φ₂) p +
        q p * dx (prodUb φ Φ₁ Φ₂) p) Ω := a1.add a2
    have s45 : IntegrableOn (fun p => q₂ p * prodUa φ Φ₁ Φ₂ p +
        q₁ p * prodUb φ Φ₁ Φ₂ p) Ω := b1.add b2
    have e : ∫ p in Ω, q p * (dy (prodUa φ Φ₁ Φ₂) p + dx (prodUb φ Φ₁ Φ₂) p -
        prodTc φ Φ₁ Φ₂ p) =
        (∫ p in Ω, q p * dy (prodUa φ Φ₁ Φ₂) p) + (∫ p in Ω, q p * dx (prodUb φ Φ₁ Φ₂) p) -
          ∫ p in Ω, q p * prodTc φ Φ₁ Φ₂ p := by
      rw [← integral_add a1 a2, ← integral_sub s12 a3]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      ring
    have e' : ∫ p in Ω, (q₂ p * prodUa φ Φ₁ Φ₂ p + q₁ p * prodUb φ Φ₁ Φ₂ p +
        q p * prodTc φ Φ₁ Φ₂ p) = (∫ p in Ω, q₂ p * prodUa φ Φ₁ Φ₂ p) +
          (∫ p in Ω, q₁ p * prodUb φ Φ₁ Φ₂ p) + ∫ p in Ω, q p * prodTc φ Φ₁ Φ₂ p := by
      rw [← integral_add b1 b2, ← integral_add s45 a3]
    rw [e, e']
    linarith
  have hP : TD2Pairing Ω q (fun p => φ p * Φ₁ p) (fun p => φ p * Φ₂ p) =
      ∫ p in Ω, q p * kern (fun r => φ r * Φ₁ r) (fun r => φ r * Φ₂ r) p := by
    rw [TD2Pairing_eq_kern]
  have hL : TD2Pairing Ω (fun p => φ p * q p) Φ₁ Φ₂ = ∫ p in Ω, φ p * q p * kern Φ₁ Φ₂ p :=
    TD2Pairing_eq_kern _ _ _
  rw [hL, hP, hB, hR, hsum]
  ring

end Relaxed

end CrowdCollision
