/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Linear

/-!
# Maximal monotone linear operators, resolvents, and Yosida approximations in Hilbert space

This module formalizes Section 7.1 of H. Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011), printed pp. 181–183, for unbounded linear operators
`A : H →ₗ.[ℝ] H` (`LinearPMap`) on a real Hilbert space `H`:

* `AnalysisBase.Monotone.IsMonotoneLinear`: monotonicity `0 ≤ ⟪A v, v⟫` on `D(A)` (p. 181).
* `AnalysisBase.Monotone.IsMaximalMonotoneLinear`: monotonicity together with surjectivity of
  `I + A` from `D(A)` onto `H` (p. 181).
* `AnalysisBase.Monotone.monotoneResolvent`: the resolvent `J_λ = (I + λ A)⁻¹ : H →L[ℝ] H`
  (p. 182), taking the junk value `0` outside its domain of definition (`0 < λ` and invertibility
  of `I + λ A`).
* `AnalysisBase.Monotone.yosidaApprox`: the Yosida approximation
  `A_λ = λ⁻¹ • (I - J_λ) : H →L[ℝ] H` (p. 182).
* `AnalysisBase.Monotone.IsMaximalMonotoneLinear.dense_isClosed_and_resolvent`: **Proposition 7.1**
  (p. 181) — `D(A)` is dense in `H`, `A` is closed, and for every `λ > 0`, `I + λ A` is bijective
  from `D(A)` onto `H` with bounded inverse `J_λ` of operator norm at most `1`.
* `AnalysisBase.Monotone.IsMaximalMonotoneLinear.yosidaApprox_properties`: **Proposition 7.2**
  (pp. 182–183) — the seven properties `(a₁)`, `(a₂)`, `(b)`, `(c)`, `(d)`, `(e)`, and `(f)` of
  `J_λ` and `A_λ`, with right-hand limits as `λ → 0⁺` expressed along `𝓝[>] (0 : ℝ)`.
-/

open Filter Set Topology
open scoped RealInnerProductSpace NNReal

namespace AnalysisBase.Monotone

section Helpers

private theorem norm_le_norm_add_smul_of_isMonotoneLinear
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ.[ℝ] H} (hmono : IsMonotoneLinear A) {lam : ℝ} (hlam : 0 ≤ lam) (u : A.domain) :
    ‖(u : H)‖ ≤ ‖(u : H) + lam • A u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (u : H)) with hzero | hpos
  · rw [← hzero]
    exact norm_nonneg _
  · have hmul : ‖(u : H)‖ * ‖(u : H)‖ ≤ ‖(u : H) + lam • A u‖ * ‖(u : H)‖ := by
      calc
        ‖(u : H)‖ * ‖(u : H)‖ = ⟪(u : H), (u : H)⟫ := (real_inner_self_eq_norm_mul_norm _).symm
        _ ≤ ⟪(u : H), (u : H)⟫ + lam * ⟪A u, (u : H)⟫ :=
          le_add_of_nonneg_right (mul_nonneg hlam (hmono u))
        _ = ⟪(u : H) + lam • A u, (u : H)⟫ := by rw [inner_add_left, real_inner_smul_left]
        _ ≤ ‖(u : H) + lam • A u‖ * ‖(u : H)‖ := real_inner_le_norm _ _
    exact le_of_mul_le_mul_right hmul hpos

private theorem bijective_and_exists_resolvent_of_surjective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ.[ℝ] H} (hmono : IsMonotoneLinear A) {lam : ℝ} (hlam : 0 ≤ lam)
    (hsurj : Function.Surjective (fun u : A.domain => (u : H) + lam • A u)) :
    Function.Bijective (fun u : A.domain => (u : H) + lam • A u) ∧
      ∃ J : H →L[ℝ] H,
        (∀ u : A.domain, J ((u : H) + lam • A u) = (u : H)) ∧
        (∀ f : H, ∃ u : A.domain, J f = (u : H) ∧ (u : H) + lam • A u = f) ∧
        ‖J‖ ≤ 1 := by
  let L : A.domain →ₗ[ℝ] H := A.domain.subtype + lam • A.toFun
  have hL_apply : ∀ u : A.domain, L u = (u : H) + lam • A u := fun _ => rfl
  have hinj : Function.Injective L := by
    intro u₁ u₂ huv
    have hsub : L (u₁ - u₂) = 0 := by rw [map_sub, huv, sub_self]
    have hle := norm_le_norm_add_smul_of_isMonotoneLinear hmono hlam (u₁ - u₂)
    rw [← hL_apply, hsub, norm_zero] at hle
    have hval : ((u₁ - u₂ : A.domain) : H) = 0 := norm_le_zero_iff.mp hle
    exact Subtype.ext (sub_eq_zero.mp hval)
  have hbij : Function.Bijective L := ⟨hinj, hsurj⟩
  let e : A.domain ≃ₗ[ℝ] H := LinearEquiv.ofBijective L hbij
  let Jlin : H →ₗ[ℝ] H := A.domain.subtype.comp e.symm.toLinearMap
  have hJlin_bound : ∀ f : H, ‖Jlin f‖ ≤ 1 * ‖f‖ := by
    intro f
    have he : (e.symm f : H) + lam • A (e.symm f) = f := e.apply_symm_apply f
    calc
      ‖Jlin f‖ = ‖(e.symm f : H)‖ := rfl
      _ ≤ ‖(e.symm f : H) + lam • A (e.symm f)‖ :=
        norm_le_norm_add_smul_of_isMonotoneLinear hmono hlam (e.symm f)
      _ = 1 * ‖f‖ := by rw [he, one_mul]
  let J : H →L[ℝ] H := Jlin.mkContinuous 1 hJlin_bound
  refine ⟨hbij, J, ?_, ?_, Jlin.mkContinuous_norm_le zero_le_one hJlin_bound⟩
  · intro u
    change (e.symm (e u) : H) = (u : H)
    rw [e.symm_apply_apply]
  · intro f
    exact ⟨e.symm f, rfl, e.apply_symm_apply f⟩

private theorem surjective_add_smul_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hmono : IsMonotoneLinear A) {lam₀ lam : ℝ}
    (hlam₀ : 0 < lam₀) (hlam_half : lam₀ / 2 < lam)
    (hsurj₀ : Function.Surjective (fun u : A.domain => (u : H) + lam₀ • A u)) :
    Function.Surjective (fun u : A.domain => (u : H) + lam • A u) := by
  intro f
  have hlam : 0 < lam := by linarith
  obtain ⟨-, J₀, -, hJ₀_right, hJ₀_norm⟩ :=
    bijective_and_exists_resolvent_of_surjective hmono hlam₀.le hsurj₀
  let r : ℝ := 1 - lam₀ / lam
  have hr_abs : |r| < 1 := by
    rw [abs_lt]
    constructor
    · have hdiv_lt : lam₀ / lam < 2 := (div_lt_iff₀ hlam).mpr (by linarith)
      dsimp [r]
      linarith
    · have hdiv_pos : 0 < lam₀ / lam := div_pos hlam₀ hlam
      dsimp [r]
      linarith
  let k : ℝ≥0 := ⟨|r|, abs_nonneg r⟩
  have hk_lt_one : k < 1 := hr_abs
  let T : H → H := fun u => J₀ ((lam₀ / lam) • f + r • u)
  have hT_contract : ContractingWith k T := by
    refine ⟨hk_lt_one, lipschitzWith_iff_dist_le_mul.mpr fun u₁ u₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff :
        ((lam₀ / lam) • f + r • u₁) - ((lam₀ / lam) • f + r • u₂) = r • (u₁ - u₂) := by
      module
    calc
      ‖T u₁ - T u₂‖ =
          ‖J₀ (((lam₀ / lam) • f + r • u₁) - ((lam₀ / lam) • f + r • u₂))‖ := by
        rw [← map_sub]
      _ = ‖J₀ (r • (u₁ - u₂))‖ := by rw [hdiff]
      _ ≤ ‖J₀‖ * ‖r • (u₁ - u₂)‖ := J₀.le_opNorm _
      _ ≤ 1 * ‖r • (u₁ - u₂)‖ :=
        mul_le_mul_of_nonneg_right hJ₀_norm (norm_nonneg _)
      _ = (k : ℝ) * ‖u₁ - u₂‖ := by
        rw [one_mul, norm_smul, Real.norm_eq_abs]
        rfl
  let ustar : H := hT_contract.fixedPoint T
  have hustar : T ustar = ustar := hT_contract.fixedPoint_isFixedPt
  obtain ⟨u, hu_val, hu_eq⟩ := hJ₀_right ((lam₀ / lam) • f + r • ustar)
  have hu_ustar : (u : H) = ustar := hu_val.symm.trans hustar
  rw [hu_ustar] at hu_eq
  refine ⟨u, ?_⟩
  have h_rearr : lam₀ • A u = (lam₀ / lam) • (f - (u : H)) := by
    have h1 : (u : H) + lam₀ • A u = (lam₀ / lam) • f + (1 - lam₀ / lam) • (u : H) := by
      simpa [r, hu_ustar] using hu_eq
    calc
      lam₀ • A u = ((u : H) + lam₀ • A u) - (u : H) := by abel
      _ = ((lam₀ / lam) • f + (1 - lam₀ / lam) • (u : H)) - (u : H) := by rw [h1]
      _ = (lam₀ / lam) • (f - (u : H)) := by module
  have h_scale := congrArg ((lam / lam₀) • ·) h_rearr
  have h_lhs : (lam / lam₀) • (lam₀ • A u) = lam • A u := by
    rw [smul_smul, div_mul_cancel₀ _ hlam₀.ne']
  have h_rhs : (lam / lam₀) • ((lam₀ / lam) • (f - (u : H))) = f - (u : H) := by
    have hmul : (lam / lam₀) * (lam₀ / lam) = 1 := by
      field_simp [hlam₀.ne', hlam.ne']
    rw [smul_smul, hmul, one_smul]
  rw [h_lhs, h_rhs] at h_scale
  calc
    (u : H) + lam • A u = (u : H) + (f - (u : H)) := by rw [h_scale]
    _ = f := add_sub_cancel (u : H) f

private theorem surjective_add_smul_of_isMaximalMonotoneLinear
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective (fun u : A.domain => (u : H) + lam • A u) := by
  have hpow : ∀ n : ℕ,
      Function.Surjective (fun u : A.domain => (u : H) + ((2 / 3 : ℝ) ^ n) • A u) := by
    intro n
    induction n with
    | zero =>
      intro f
      obtain ⟨u, hu⟩ := hA.2 f
      refine ⟨u, ?_⟩
      simpa using hu
    | succ n ih =>
      have hpos : 0 < (2 / 3 : ℝ) ^ n := by positivity
      have hlt : ((2 / 3 : ℝ) ^ n) / 2 < (2 / 3 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        linarith
      exact surjective_add_smul_step hA.1 hpos hlt ih
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < 2 * lam) (by norm_num : (2 / 3 : ℝ) < 1)
  have hpos : 0 < (2 / 3 : ℝ) ^ n := by positivity
  have hlt : ((2 / 3 : ℝ) ^ n) / 2 < lam := by linarith
  exact surjective_add_smul_step hA.1 hpos hlt (hpow n)

private theorem monotoneResolvent_spec
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (fun u : A.domain => (u : H) + lam • A u) ∧
      (∀ u : A.domain, monotoneResolvent A lam ((u : H) + lam • A u) = (u : H)) ∧
      (∀ f : H, ∃ u : A.domain,
        monotoneResolvent A lam f = (u : H) ∧ (u : H) + lam • A u = f) ∧
      ‖monotoneResolvent A lam‖ ≤ 1 := by
  obtain ⟨hbij, J₀, hJ₀_left, hJ₀_right, hJ₀_norm⟩ :=
    bijective_and_exists_resolvent_of_surjective hA.1 hlam.le
      (surjective_add_smul_of_isMaximalMonotoneLinear hA hlam)
  have hex : 0 < lam ∧ ∃ J : H →L[ℝ] H,
      (∀ u : A.domain, J ((u : H) + lam • A u) = (u : H)) ∧
      (∀ f : H, ∃ u : A.domain, J f = (u : H) ∧ (u : H) + lam • A u = f) :=
    ⟨hlam, J₀, hJ₀_left, hJ₀_right⟩
  have hdef : monotoneResolvent A lam = hex.2.choose := by
    unfold monotoneResolvent
    split_ifs
    rfl
  obtain ⟨h_left, h_right⟩ := hex.2.choose_spec
  rw [← hdef] at h_left h_right
  have heq : monotoneResolvent A lam = J₀ := by
    ext f
    obtain ⟨u, hu_val, hu_eq⟩ := hJ₀_right f
    calc
      monotoneResolvent A lam f = monotoneResolvent A lam ((u : H) + lam • A u) := by rw [hu_eq]
      _ = (u : H) := h_left u
      _ = J₀ f := hu_val.symm
  refine ⟨hbij, h_left, h_right, ?_⟩
  rwa [heq]

end Helpers

/-- **Brezis Proposition 7.1 (p. 181).** Let `A : H →ₗ.[ℝ] H` be a maximal monotone unbounded
linear operator on a real Hilbert space `H`. Then:
* `(a)` `D(A)` is dense in `H`;
* `(b)` `A` is a closed operator (`A.graph` is closed in `H × H`);
* `(c)` for every `λ > 0`, `I + λ A` is bijective from `D(A)` onto `H`, its two-sided inverse is
  the continuous linear operator `monotoneResolvent A λ : H →L[ℝ] H`, and
  `‖monotoneResolvent A λ‖ ≤ 1`. -/
theorem IsMaximalMonotoneLinear.dense_isClosed_and_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) :
    Dense (A.domain : Set H) ∧
      A.IsClosed ∧
      ∀ ⦃lam : ℝ⦄, 0 < lam →
        Function.Bijective (fun u : A.domain => (u : H) + lam • A u) ∧
          (∀ u : A.domain, monotoneResolvent A lam ((u : H) + lam • A u) = (u : H)) ∧
          (∀ f : H, ∃ u : A.domain,
            monotoneResolvent A lam f = (u : H) ∧ (u : H) + lam • A u = f) ∧
          ‖monotoneResolvent A lam‖ ≤ 1 := by
  have hdense : Dense (A.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro f hf
    obtain ⟨v₀, hv₀⟩ := hA.2 f
    have horth : ⟪(v₀ : H), f⟫ = 0 := hf (v₀ : H) v₀.2
    have h0 : ‖(v₀ : H)‖ ^ 2 ≤ 0 := by
      calc
        ‖(v₀ : H)‖ ^ 2 = ⟪(v₀ : H), (v₀ : H)⟫ := (real_inner_self_eq_norm_sq _).symm
        _ ≤ ⟪(v₀ : H), (v₀ : H)⟫ + ⟪A v₀, (v₀ : H)⟫ := le_add_of_nonneg_right (hA.1 v₀)
        _ = ⟪(v₀ : H) + A v₀, (v₀ : H)⟫ := (inner_add_left _ _ _).symm
        _ = ⟪f, (v₀ : H)⟫ := by rw [hv₀]
        _ = ⟪(v₀ : H), f⟫ := real_inner_comm _ _
        _ = 0 := horth
    have hv₀_zero : (v₀ : H) = 0 := by
      have hsq : ‖(v₀ : H)‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hv₀_sub : v₀ = 0 := Subtype.ext hv₀_zero
    rw [← hv₀, hv₀_sub, ZeroMemClass.coe_zero, LinearPMap.map_zero, add_zero]
  have hclosed : A.IsClosed := by
    obtain ⟨-, hJ₁_left, hJ₁_right, -⟩ := monotoneResolvent_spec hA zero_lt_one
    rw [LinearPMap.IsClosed]
    have hgraph :
        (A.graph : Set (H × H)) =
          {p : H × H | monotoneResolvent A 1 (p.1 + p.2) = p.1} := by
      ext ⟨u, f⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨v, rfl, rfl⟩
        simpa [one_smul] using hJ₁_left v
      · intro hfp
        obtain ⟨v, hv_val, hv_eq⟩ := hJ₁_right (u + f)
        have huv : u = (v : H) := hfp.symm.trans hv_val
        refine ⟨v, huv.symm, ?_⟩
        rw [one_smul, ← huv] at hv_eq
        exact add_left_cancel hv_eq
    rw [hgraph]
    exact isClosed_eq
      ((monotoneResolvent A 1).continuous.comp (continuous_fst.add continuous_snd))
      continuous_fst
  exact ⟨hdense, hclosed, fun _ hlam => monotoneResolvent_spec hA hlam⟩

/-- **Brezis Proposition 7.2 (pp. 182–183).** Let `A : H →ₗ.[ℝ] H` be a maximal monotone unbounded
linear operator on a real Hilbert space `H`, with resolvent `J_λ = monotoneResolvent A λ` and
Yosida approximation `A_λ = yosidaApprox A λ`. Then:
* `(a₁)` for all `v ∈ H` and `λ > 0`, `J_λ v ∈ D(A)` and `A_λ v = A (J_λ v)`;
* `(a₂)` for all `v ∈ D(A)` and `λ > 0`, `A_λ v = J_λ (A v)`;
* `(b)` for all `v ∈ D(A)` and `λ > 0`, `‖A_λ v‖ ≤ ‖A v‖`;
* `(c)` for all `v ∈ H`, `J_λ v → v` as `λ → 0⁺` (`𝓝[>] 0`);
* `(d)` for all `v ∈ D(A)`, `A_λ v → A v` as `λ → 0⁺` (`𝓝[>] 0`);
* `(e)` for all `v ∈ H` and `λ > 0`, `0 ≤ ⟪A_λ v, v⟫`;
* `(f)` for all `v ∈ H` and `λ > 0`, `‖A_λ v‖ ≤ (1 / λ) * ‖v‖`.

Because `J_λ` and `A_λ` are defined in Brezis only for `λ > 0` (printed p. 182), the limits in
`(c)` and `(d)` are right-hand limits along `𝓝[>] (0 : ℝ)`. -/
theorem IsMaximalMonotoneLinear.yosidaApprox_properties
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) :
    (∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      ∃ hv : monotoneResolvent A lam v ∈ A.domain,
        yosidaApprox A lam v = A ⟨monotoneResolvent A lam v, hv⟩) ∧
    (∀ (v : A.domain) ⦃lam : ℝ⦄, 0 < lam →
      yosidaApprox A lam (v : H) = monotoneResolvent A lam (A v)) ∧
    (∀ (v : A.domain) ⦃lam : ℝ⦄, 0 < lam →
      ‖yosidaApprox A lam (v : H)‖ ≤ ‖A v‖) ∧
    (∀ v : H,
      Tendsto (fun lam : ℝ => monotoneResolvent A lam v) (𝓝[>] 0) (𝓝 v)) ∧
    (∀ v : A.domain,
      Tendsto (fun lam : ℝ => yosidaApprox A lam (v : H)) (𝓝[>] 0) (𝓝 (A v))) ∧
    (∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      0 ≤ ⟪yosidaApprox A lam v, v⟫) ∧
    (∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      ‖yosidaApprox A lam v‖ ≤ (1 / lam) * ‖v‖) := by
  obtain ⟨hdense, -, hres⟩ := hA.dense_isClosed_and_resolvent
  have ha1 : ∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      ∃ hv : monotoneResolvent A lam v ∈ A.domain,
        yosidaApprox A lam v = A ⟨monotoneResolvent A lam v, hv⟩ := by
    intro v lam hlam
    obtain ⟨-, -, hright, -⟩ := hres hlam
    obtain ⟨u, hu_val, hu_eq⟩ := hright v
    have hv : monotoneResolvent A lam v ∈ A.domain := hu_val.symm ▸ u.2
    refine ⟨hv, ?_⟩
    have hsub_u : (⟨monotoneResolvent A lam v, hv⟩ : A.domain) = u := Subtype.ext hu_val
    rw [hsub_u]
    have hdiff : v - monotoneResolvent A lam v = lam • A u := by
      rw [hu_val]
      nth_rw 1 [← hu_eq]
      abel
    calc
      yosidaApprox A lam v = lam⁻¹ • (v - monotoneResolvent A lam v) := rfl
      _ = lam⁻¹ • (lam • A u) := by rw [hdiff]
      _ = A u := inv_smul_smul₀ hlam.ne' (A u)
  have ha2 : ∀ (v : A.domain) ⦃lam : ℝ⦄, 0 < lam →
      yosidaApprox A lam (v : H) = monotoneResolvent A lam (A v) := by
    intro v lam hlam
    obtain ⟨-, hleft, hright, -⟩ := hres hlam
    obtain ⟨u, hu_val, _⟩ := hright (v : H)
    have hdiff_val : ((v - u : A.domain) : H) = (v : H) - monotoneResolvent A lam (v : H) := by
      simp [hu_val]
    let w : A.domain := lam⁻¹ • (v - u)
    have hw_val : (w : H) = yosidaApprox A lam (v : H) := by
      change lam⁻¹ • ((v - u : A.domain) : H) = lam⁻¹ • ((v : H) - monotoneResolvent A lam (v : H))
      rw [hdiff_val]
    have hAu_eq : yosidaApprox A lam (v : H) = A u := by
      obtain ⟨hv, h_apply⟩ := ha1 (v : H) hlam
      have hsub_u : (⟨monotoneResolvent A lam (v : H), hv⟩ : A.domain) = u := Subtype.ext hu_val
      rwa [hsub_u] at h_apply
    have hw_eq : (w : H) + lam • A w = A v := by
      calc
        (w : H) + lam • A w = A u + lam • A (lam⁻¹ • (v - u)) := by rw [hw_val, hAu_eq]
        _ = A u + (lam * lam⁻¹) • A (v - u) := by rw [LinearPMap.map_smul, smul_smul]
        _ = A u + (A v - A u) := by
          rw [mul_inv_cancel₀ hlam.ne', one_smul, LinearPMap.map_sub]
        _ = A v := add_sub_cancel (A u) (A v)
    calc
      yosidaApprox A lam (v : H) = (w : H) := hw_val.symm
      _ = monotoneResolvent A lam ((w : H) + lam • A w) := (hleft w).symm
      _ = monotoneResolvent A lam (A v) := by rw [hw_eq]
  have hb : ∀ (v : A.domain) ⦃lam : ℝ⦄, 0 < lam →
      ‖yosidaApprox A lam (v : H)‖ ≤ ‖A v‖ := by
    intro v lam hlam
    obtain ⟨-, -, -, hnorm⟩ := hres hlam
    rw [ha2 v hlam]
    calc
      ‖monotoneResolvent A lam (A v)‖ ≤ ‖monotoneResolvent A lam‖ * ‖A v‖ :=
        (monotoneResolvent A lam).le_opNorm (A v)
      _ ≤ 1 * ‖A v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖A v‖ := one_mul _
  have hc : ∀ v : H,
      Tendsto (fun lam : ℝ => monotoneResolvent A lam v) (𝓝[>] 0) (𝓝 v) := by
    intro v
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨w, hw_ball, hw_mem⟩ := Metric.dense_iff.mp hdense v (ε / 3) (by positivity)
    let v₁ : A.domain := ⟨w, hw_mem⟩
    have hv₁_rev : ‖(v₁ : H) - v‖ < ε / 3 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
    have hv₁_norm : ‖v - (v₁ : H)‖ < ε / 3 := by rwa [norm_sub_rev]
    let δ : ℝ := (ε / 3) / (‖A v₁‖ + 1)
    have hdenom : 0 < ‖A v₁‖ + 1 := by positivity
    have hδ : 0 < δ := div_pos (by positivity) hdenom
    filter_upwards [Ioo_mem_nhdsGT hδ] with lam hlam
    obtain ⟨hlam_pos, hlam_lt⟩ := hlam
    obtain ⟨-, -, -, hnorm⟩ := hres hlam_pos
    have hdiff_v₁ : (v₁ : H) - monotoneResolvent A lam (v₁ : H) =
        lam • yosidaApprox A lam (v₁ : H) :=
      (smul_inv_smul₀ hlam_pos.ne' ((v₁ : H) - monotoneResolvent A lam (v₁ : H))).symm
    have hmid : ‖monotoneResolvent A lam (v₁ : H) - (v₁ : H)‖ < ε / 3 := by
      calc
        ‖monotoneResolvent A lam (v₁ : H) - (v₁ : H)‖
          = ‖(v₁ : H) - monotoneResolvent A lam (v₁ : H)‖ := norm_sub_rev _ _
        _ = ‖lam • yosidaApprox A lam (v₁ : H)‖ := by rw [hdiff_v₁]
        _ = lam * ‖yosidaApprox A lam (v₁ : H)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
        _ ≤ lam * ‖A v₁‖ := mul_le_mul_of_nonneg_left (hb v₁ hlam_pos) hlam_pos.le
        _ ≤ lam * (‖A v₁‖ + 1) := by gcongr; linarith
        _ < δ * (‖A v₁‖ + 1) := mul_lt_mul_of_pos_right hlam_lt hdenom
        _ = ε / 3 := div_mul_cancel₀ _ hdenom.ne'
    have hleft_diff : ‖monotoneResolvent A lam v - monotoneResolvent A lam (v₁ : H)‖ < ε / 3 := by
      calc
        ‖monotoneResolvent A lam v - monotoneResolvent A lam (v₁ : H)‖
          = ‖monotoneResolvent A lam (v - (v₁ : H))‖ := by rw [← map_sub]
        _ ≤ ‖monotoneResolvent A lam‖ * ‖v - (v₁ : H)‖ :=
          (monotoneResolvent A lam).le_opNorm _
        _ ≤ 1 * ‖v - (v₁ : H)‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ < ε / 3 := by simpa only [one_mul] using hv₁_norm
    rw [dist_eq_norm]
    calc
      ‖monotoneResolvent A lam v - v‖
        = ‖(monotoneResolvent A lam v - monotoneResolvent A lam (v₁ : H)) +
            (monotoneResolvent A lam (v₁ : H) - (v₁ : H)) + ((v₁ : H) - v)‖ := by abel_nf
      _ ≤ ‖monotoneResolvent A lam v - monotoneResolvent A lam (v₁ : H)‖ +
            ‖monotoneResolvent A lam (v₁ : H) - (v₁ : H)‖ + ‖(v₁ : H) - v‖ :=
        norm_add₃_le
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hd : ∀ v : A.domain,
      Tendsto (fun lam : ℝ => yosidaApprox A lam (v : H)) (𝓝[>] 0) (𝓝 (A v)) := by
    intro v
    refine (hc (A v)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (ha2 v hlam).symm
  have heq3 : ∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      lam * ‖yosidaApprox A lam v‖ ^ 2 ≤ ⟪yosidaApprox A lam v, v⟫ := by
    intro v lam hlam
    obtain ⟨hv, h_apply⟩ := ha1 v hlam
    have hv_decomp : v = lam • yosidaApprox A lam v + monotoneResolvent A lam v := by
      have hdiff : v - monotoneResolvent A lam v = lam • yosidaApprox A lam v :=
        (smul_inv_smul₀ hlam.ne' (v - monotoneResolvent A lam v)).symm
      calc
        v = (v - monotoneResolvent A lam v) + monotoneResolvent A lam v := (sub_add_cancel _ _).symm
        _ = lam • yosidaApprox A lam v + monotoneResolvent A lam v := by rw [hdiff]
    calc
      lam * ‖yosidaApprox A lam v‖ ^ 2
        ≤ lam * ‖yosidaApprox A lam v‖ ^ 2 +
            ⟪A ⟨monotoneResolvent A lam v, hv⟩, monotoneResolvent A lam v⟫ :=
        le_add_of_nonneg_right (hA.1 ⟨monotoneResolvent A lam v, hv⟩)
      _ = ⟪yosidaApprox A lam v, lam • yosidaApprox A lam v⟫ +
            ⟪yosidaApprox A lam v, monotoneResolvent A lam v⟫ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, h_apply]
      _ = ⟪yosidaApprox A lam v, lam • yosidaApprox A lam v + monotoneResolvent A lam v⟫ :=
        (inner_add_right _ _ _).symm
      _ = ⟪yosidaApprox A lam v, v⟫ := by rw [← hv_decomp]
  have he : ∀ (v : H) ⦃lam : ℝ⦄, 0 < lam → 0 ≤ ⟪yosidaApprox A lam v, v⟫ := by
    intro v lam hlam
    exact (mul_nonneg hlam.le (sq_nonneg _)).trans (heq3 v hlam)
  have hf : ∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      ‖yosidaApprox A lam v‖ ≤ (1 / lam) * ‖v‖ := by
    intro v lam hlam
    rcases eq_or_lt_of_le (norm_nonneg (yosidaApprox A lam v)) with hzero | hpos
    · rw [← hzero]
      positivity
    · have hmul : (lam * ‖yosidaApprox A lam v‖) * ‖yosidaApprox A lam v‖ ≤
          ‖v‖ * ‖yosidaApprox A lam v‖ := by
        calc
          (lam * ‖yosidaApprox A lam v‖) * ‖yosidaApprox A lam v‖
            = lam * ‖yosidaApprox A lam v‖ ^ 2 := by ring
          _ ≤ ⟪yosidaApprox A lam v, v⟫ := heq3 v hlam
          _ ≤ ‖yosidaApprox A lam v‖ * ‖v‖ := real_inner_le_norm _ _
          _ = ‖v‖ * ‖yosidaApprox A lam v‖ := mul_comm _ _
      have hle : lam * ‖yosidaApprox A lam v‖ ≤ ‖v‖ := le_of_mul_le_mul_right hmul hpos
      rw [one_div]
      exact (le_inv_mul_iff₀ hlam).mpr hle
  exact ⟨ha1, ha2, hb, hc, hd, he, hf⟩

end AnalysisBase.Monotone
