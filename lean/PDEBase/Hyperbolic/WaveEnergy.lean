/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.Wave

/-!
# Energy uniqueness and finite propagation for the one-dimensional wave equation

Evans2010, §2.4.3, Theorems 5 and 6, printed pp. 82–84. The source treats `n` spatial
dimensions; this file specializes to one. Spatial and temporal derivatives are evaluated
within the closed space-time domain, so regularity at its boundary is explicit.

Uniqueness on a bounded interval is proved by conservation of the integral of
`u_t² + u_x²` for the difference of two solutions. The factor `1/2` in the usual
energy is omitted, which leaves both conservation and its zero set unchanged.
Finite propagation is proved using the two characteristic quantities `u_t + u_x`
and `u_t - u_x`, with the closed cone recovered from the open-ball initial data.
-/
open Set MeasureTheory
open scoped Interval Topology
namespace PDEBase.Hyperbolic

private theorem contDiffOn_waveDx {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 2 u s) (hs : UniqueDiffOn ℝ s) :
    ContDiffOn ℝ 1 (waveDx u s) s :=
  (hu.fderivWithin hs (m := 1) (by norm_num)).clm_apply contDiffOn_const

private theorem contDiffOn_waveDt {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 2 u s) (hs : UniqueDiffOn ℝ s) :
    ContDiffOn ℝ 1 (waveDt u s) s :=
  (hu.fderivWithin hs (m := 1) (by norm_num)).clm_apply contDiffOn_const

private theorem continuousOn_waveDx {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 2 u s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (waveDx u s) s :=
  (contDiffOn_waveDx hu hs).continuousOn

private theorem continuousOn_waveDt {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 2 u s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (waveDt u s) s :=
  (contDiffOn_waveDt hu hs).continuousOn

private theorem differentiableOn_waveDx {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 2 u s) (hs : UniqueDiffOn ℝ s) :
    DifferentiableOn ℝ (waveDx u s) s :=
  (contDiffOn_waveDx hu hs).differentiableOn (by norm_num)

private theorem differentiableOn_waveDt {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 2 u s) (hs : UniqueDiffOn ℝ s) :
    DifferentiableOn ℝ (waveDt u s) s :=
  (contDiffOn_waveDt hu hs).differentiableOn (by norm_num)

private theorem waveDx_waveDt {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hu : ContDiffOn ℝ 2 u s) (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hp' : p ∈ closure (interior s)) :
    waveDx (waveDt u s) s p = waveDt (waveDx u s) s p := by
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ u s) s p :=
    ((hu.fderivWithin hs (m := 1) (by norm_num)).differentiableOn (by norm_num)) p hp
  unfold waveDx waveDt
  rw [fderivWithin_clm_apply (hs p hp) hd (differentiableWithinAt_const _),
    fderivWithin_clm_apply (hs p hp) hd (differentiableWithinAt_const _)]
  simpa using ((hu p hp).isSymmSndFDerivWithinAt (by simp) hs hp' hp).eq
    (1, 0) (0, 1)

private theorem hasDerivWithinAt_wave_comp {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ} {i : Set ℝ} {r : ℝ}
    (hu : DifferentiableOn ℝ u s) (hc : HasDerivWithinAt c c' i r)
    (hcs : MapsTo c i s) (hr : c r ∈ s) :
    HasDerivWithinAt (fun t => u (c t))
      (c'.1 * waveDx u s (c r) + c'.2 * waveDt u s (c r)) i r := by
  have h := (hu (c r) hr).hasFDerivWithinAt.comp_hasDerivWithinAt r hc hcs
  have e : c' = c'.1 • ((1, 0) : ℝ × ℝ) + c'.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have he : (fderivWithin ℝ u s (c r)) c' =
      c'.1 * waveDx u s (c r) + c'.2 * waveDt u s (c r) := by
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul, waveDx, waveDt]
  rw [he] at h
  exact h

private theorem hasDerivWithinAt_wave_x {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    {i : Set ℝ} {x t : ℝ} (hu : DifferentiableOn ℝ u s)
    (hcs : ∀ y ∈ i, (y, t) ∈ s) (hp : (x, t) ∈ s) :
    HasDerivWithinAt (fun y => u (y, t)) (waveDx u s (x, t)) i x := by
  simpa using hasDerivWithinAt_wave_comp hu
    ((hasDerivWithinAt_id x i).prodMk (hasDerivWithinAt_const x i t)) hcs hp

private theorem hasDerivWithinAt_wave_t {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    {i : Set ℝ} {x t : ℝ} (hu : DifferentiableOn ℝ u s)
    (hcs : ∀ r ∈ i, (x, r) ∈ s) (hp : (x, t) ∈ s) :
    HasDerivWithinAt (fun r => u (x, r)) (waveDt u s (x, t)) i t := by
  simpa using hasDerivWithinAt_wave_comp hu
    ((hasDerivWithinAt_const t i x).prodMk (hasDerivWithinAt_id t i)) hcs hp

private theorem continuousOn_waveDx_one {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 1 u s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (waveDx u s) s :=
  (hu.continuousOn_fderivWithin hs le_rfl).clm_apply continuousOn_const

private theorem continuousOn_waveDt_one {u : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ 1 u s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (waveDt u s) s :=
  (hu.continuousOn_fderivWithin hs le_rfl).clm_apply continuousOn_const

private theorem waveDx_sub {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hu : DifferentiableOn ℝ u s) (hv : DifferentiableOn ℝ v s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    waveDx (fun q => u q - v q) s p = waveDx u s p - waveDx v s p := by
  unfold waveDx
  rw [fderivWithin_fun_sub (hs p hp) (hu p hp) (hv p hp)]
  rfl

private theorem waveDt_sub {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hu : DifferentiableOn ℝ u s) (hv : DifferentiableOn ℝ v s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    waveDt (fun q => u q - v q) s p = waveDt u s p - waveDt v s p := by
  unfold waveDt
  rw [fderivWithin_fun_sub (hs p hp) (hu p hp) (hv p hp)]
  rfl

private theorem waveDx_congr {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (huv : EqOn u v s) (hp : p ∈ s) : waveDx u s p = waveDx v s p := by
  unfold waveDx
  rw [fderivWithin_congr' huv hp]

private theorem waveDt_congr {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (huv : EqOn u v s) (hp : p ∈ s) : waveDt u s p = waveDt v s p := by
  unfold waveDt
  rw [fderivWithin_congr' huv hp]

private theorem waveDx_waveDx_sub {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 2 v s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    waveDx (waveDx (fun q => u q - v q) s) s p =
      waveDx (waveDx u s) s p - waveDx (waveDx v s) s p := by
  calc
    _ = waveDx (fun q => waveDx u s q - waveDx v s q) s p :=
      waveDx_congr (fun q hq => waveDx_sub
        (hu.differentiableOn (by norm_num)) (hv.differentiableOn (by norm_num)) hs hq) hp
    _ = _ := waveDx_sub (differentiableOn_waveDx hu hs)
      (differentiableOn_waveDx hv hs) hs hp

private theorem waveDt_waveDt_sub {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 2 v s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    waveDt (waveDt (fun q => u q - v q) s) s p =
      waveDt (waveDt u s) s p - waveDt (waveDt v s) s p := by
  calc
    _ = waveDt (fun q => waveDt u s q - waveDt v s q) s p :=
      waveDt_congr (fun q hq => waveDt_sub
        (hu.differentiableOn (by norm_num)) (hv.differentiableOn (by norm_num)) hs hq) hp
    _ = _ := waveDt_sub (differentiableOn_waveDt hu hs)
      (differentiableOn_waveDt hv hs) hs hp

private theorem continuous_slice_x {f : ℝ × ℝ → ℝ} {a b c d t : ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (ht : t ∈ Icc c d) :
    ContinuousOn (fun x => f (x, t)) (Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, ht⟩)

private theorem continuous_slice_t {f : ℝ × ℝ → ℝ} {a b c d x : ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (hx : x ∈ Icc a b) :
    ContinuousOn (fun t => f (x, t)) (Icc c d) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx, ht⟩)

private theorem eq_zero_of_integral_sq_add_sq_eq_zero {p q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (h : (∫ x in a..b, p x ^ 2 + q x ^ 2) = 0) :
    ∀ x ∈ Icc a b, p x = 0 ∧ q x = 0 := by
  intro x hx
  have he : p x ^ 2 + q x ^ 2 = 0 := by
    by_contra hn
    have hpos : 0 < p x ^ 2 + q x ^ 2 := lt_of_le_of_ne
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hn)
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab continuousOn_const ((hp.pow 2).add (hq.pow 2))
      (fun y _ => add_nonneg (sq_nonneg (p y)) (sq_nonneg (q y))) ⟨x, hx, hpos⟩
    simp [h] at hlt
  constructor <;> nlinarith [sq_nonneg (p x), sq_nonneg (q x)]

private theorem eq_zero_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) (ha : f a = 0) : f b = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b)
  simpa [ha] using h.symm

private theorem rectangle_conservation {e q r : ℝ × ℝ → ℝ} {a b T : ℝ}
    (hab : a < b) (hT : 0 < T)
    (he : ContinuousOn e (Icc a b ×ˢ Icc 0 T))
    (hq : ContinuousOn q (Icc a b ×ˢ Icc 0 T))
    (hr : ContinuousOn r (Icc a b ×ˢ Icc 0 T))
    (het : ∀ x ∈ Icc a b, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun t => e (x, t)) (r (x, t)) t)
    (hqx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo a b,
      HasDerivAt (fun x => q (x, t)) (r (x, t)) x)
    (hbd : ∀ t ∈ Icc 0 T, q (a, t) = 0 ∧ q (b, t) = 0) :
    ∀ t ∈ Icc 0 T, (∫ x in a..b, e (x, t)) = ∫ x in a..b, e (x, 0) := by
  intro t ht
  have hsT : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have he_t : ContinuousOn (fun x => e (x, t)) (Icc a b) :=
    he.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, ht⟩)
  have he_0 : ContinuousOn (fun x => e (x, 0)) (Icc a b) :=
    he.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, ⟨le_rfl, hT.le⟩⟩)
  have he_s (x : ℝ) (hx : x ∈ Icc a b) :
      ContinuousOn (fun s => e (x, s)) (Icc 0 t) :=
    he.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hx, hsT hs⟩)
  have hr_s (x : ℝ) (hx : x ∈ Icc a b) :
      ContinuousOn (fun s => r (x, s)) (Icc 0 t) :=
    hr.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hx, hsT hs⟩)
  have hq_x (s : ℝ) (hs : s ∈ Icc 0 t) :
      ContinuousOn (fun x => q (x, s)) (Icc a b) :=
    hq.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, hsT hs⟩)
  have hr_x (s : ℝ) (hs : s ∈ Icc 0 t) :
      ContinuousOn (fun x => r (x, s)) (Icc a b) :=
    hr.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, hsT hs⟩)
  have ht_ftc (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ s in 0..t, r (x, s)) = e (x, t) - e (x, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (he_s x hx)
      (fun s hs => het x hx s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((hr_s x hx).intervalIntegrable_of_Icc ht.1)
  have hx_ftc (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ x in a..b, r (x, s)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hq_x s hs)
      (fun x hx => hqx s (hsT hs) x hx)
      ((hr_x s hs).intervalIntegrable_of_Icc hab.le)]
    rw [(hbd s (hsT hs)).1, (hbd s (hsT hs)).2, sub_self]
  have hr_int : Integrable r
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict]
    exact (hr.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Ioc_subset_Icc_self.trans hsT))
  have hswap : (∫ x in a..b, ∫ s in 0..t, r (x, s)) =
      ∫ s in 0..t, ∫ x in a..b, r (x, s) := by
    simp_rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le ht.1]
    exact integral_integral_swap hr_int
  have he_diff : (∫ x in a..b, e (x, t) - e (x, 0)) = 0 := by
    calc
      _ = ∫ x in a..b, ∫ s in 0..t, r (x, s) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact (ht_ftc x (by simpa [uIcc_of_le hab.le] using hx)).symm
      _ = ∫ s in 0..t, ∫ x in a..b, r (x, s) := hswap
      _ = ∫ s in 0..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact hx_ftc s (by simpa [uIcc_of_le ht.1] using hs)
      _ = 0 := by simp
  rw [intervalIntegral.integral_sub (he_t.intervalIntegrable_of_Icc hab.le)
    (he_0.intervalIntegrable_of_Icc hab.le)] at he_diff
  exact sub_eq_zero.mp he_diff

private theorem wave_energy_zero {u p q A R : ℝ × ℝ → ℝ} {a b T : ℝ}
    (hab : a < b) (hT : 0 < T)
    (hu : ContinuousOn u (Icc a b ×ˢ Icc 0 T))
    (hp : ContinuousOn p (Icc a b ×ˢ Icc 0 T))
    (hq : ContinuousOn q (Icc a b ×ˢ Icc 0 T))
    (hA : ContinuousOn A (Icc a b ×ˢ Icc 0 T))
    (hR : ContinuousOn R (Icc a b ×ˢ Icc 0 T))
    (hut : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => u (x, t)) (p (x, t)) (Icc 0 T) t)
    (hpt : ∀ x ∈ Icc a b, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun t => p (x, t)) (A (x, t)) t)
    (hqt : ∀ x ∈ Icc a b, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun t => q (x, t)) (R (x, t)) t)
    (hpx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo a b,
      HasDerivAt (fun x => p (x, t)) (R (x, t)) x)
    (hqx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo a b,
      HasDerivAt (fun x => q (x, t)) (A (x, t)) x)
    (hbd : ∀ t ∈ Icc 0 T, p (a, t) = 0 ∧ p (b, t) = 0)
    (hinit : ∀ x ∈ Icc a b, p (x, 0) = 0 ∧ q (x, 0) = 0 ∧ u (x, 0) = 0) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, u (x, t) = 0 := by
  have hc := rectangle_conservation (e := fun z => p z ^ 2 + q z ^ 2)
    (q := fun z => 2 * (p z * q z))
    (r := fun z => 2 * p z * A z + 2 * q z * R z) hab hT
    ((hp.pow 2).add (hq.pow 2)) ((hp.mul hq).const_mul 2)
    (((hp.const_mul 2).mul hA).add ((hq.const_mul 2).mul hR))
    (by
      intro x hx t ht
      convert ((hpt x hx t ht).pow 2).add ((hqt x hx t ht).pow 2) using 1
      ring)
    (by
      intro t ht x hx
      convert ((hpx t ht x hx).mul (hqx t ht x hx)).const_mul 2 using 1
      ring)
    (by
      intro t ht
      simp [(hbd t ht).1, (hbd t ht).2])
  have henergy (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ x in a..b, p (x, t) ^ 2 + q (x, t) ^ 2) = 0 := by
    rw [hc t ht]
    calc
      _ = ∫ x in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab.le] using hx
        simp [(hinit x hx').1, (hinit x hx').2.1]
      _ = 0 := by simp
  have hpzero (x : ℝ) (hx : x ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 T) :
      p (x, t) = 0 :=
    (eq_zero_of_integral_sq_add_sq_eq_zero hab (continuous_slice_x hp ht)
      (continuous_slice_x hq ht) (henergy t ht) x hx).1
  intro x hx t ht
  apply eq_zero_of_deriv_zero ht.1
    ((continuous_slice_t hu hx).mono (Icc_subset_Icc le_rfl ht.2))
  · intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    simpa [hpzero x hx s hsT] using
      (hut x hx s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  · exact (hinit x hx).2.2

private theorem deriv_zero_of_eq_zero {f : ℝ → ℝ} {a b x f' : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b)
    (hd : HasDerivWithinAt f f' (Icc a b) x) (hz : ∀ x ∈ Icc a b, f x = 0) : f' = 0 := by
  have hc : HasDerivWithinAt f 0 (Icc a b) x :=
    (hasDerivWithinAt_const x (Icc a b) (0 : ℝ)).congr (fun y hy => hz y hy)
      (hz x hx)
  exact (hd.derivWithin (uniqueDiffOn_Icc hab x hx)).symm.trans
    (hc.derivWithin (uniqueDiffOn_Icc hab x hx))
private theorem rectangle_closure_interior {a b T : ℝ} (hab : a < b) (hT : 0 < T) :
    closure (interior (Icc a b ×ˢ Icc (0 : ℝ) T)) = Icc a b ×ˢ Icc 0 T := by
  rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
    closure_Ioo hab.ne, closure_Ioo hT.ne]

private theorem rectangle_extend_eq {f g : ℝ × ℝ → ℝ} {a b T : ℝ}
    (hab : a < b) (hT : 0 < T)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 T))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (heq : EqOn f g (Ioo a b ×ˢ Ioo 0 T)) :
    EqOn f g (Icc a b ×ˢ Icc 0 T) := by
  apply heq.of_subset_closure hf hg (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  simp [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hT.ne]

private theorem wave_zero_on_rectangle {u : ℝ × ℝ → ℝ} {a b T : ℝ}
    (hab : a < b) (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      waveDt (waveDt u (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t) =
      waveDx (waveDx u (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t))
    (hbd : ∀ t ∈ Icc 0 T, u (a, t) = 0 ∧ u (b, t) = 0)
    (hinit : ∀ x ∈ Icc a b, u (x, 0) = 0 ∧
      waveDt u (Icc a b ×ˢ Icc 0 T) (x, 0) = 0) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, u (x, t) = 0 := by
  let S := Icc a b ×ˢ Icc (0 : ℝ) T
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hud : DifferentiableOn ℝ u S := hu.differentiableOn (by norm_num)
  have hxd := differentiableOn_waveDx hu hs
  have htd := differentiableOn_waveDt hu hs
  have hxx : ContinuousOn (waveDx (waveDx u S) S) S :=
    continuousOn_waveDx_one (contDiffOn_waveDx hu hs) hs
  have htt : ContinuousOn (waveDt (waveDt u S) S) S :=
    continuousOn_waveDt_one (contDiffOn_waveDt hu hs) hs
  have hxt : ContinuousOn (waveDt (waveDx u S) S) S :=
    continuousOn_waveDt_one (contDiffOn_waveDx hu hs) hs
  have hpde' : EqOn (waveDt (waveDt u S) S) (waveDx (waveDx u S) S) S :=
    rectangle_extend_eq hab hT htt hxx (fun z hz => hpde z.1 hz.1 z.2 hz.2)
  have hmix (z : ℝ × ℝ) (hz : z ∈ S) :
      waveDx (waveDt u S) S z = waveDt (waveDx u S) S z :=
    waveDx_waveDt hu hs hz (by rw [rectangle_closure_interior hab hT]; exact hz)
  have hut (x : ℝ) (hx : x ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun t => u (x, t)) (waveDt u S (x, t)) (Icc 0 T) t :=
    hasDerivWithinAt_wave_t hud (fun _ ht => ⟨hx, ht⟩) ⟨hx, ht⟩
  refine wave_energy_zero (p := waveDt u S) (q := waveDx u S)
    (A := waveDx (waveDx u S) S) (R := waveDt (waveDx u S) S) hab hT
    hu.continuousOn (continuousOn_waveDt hu hs) (continuousOn_waveDx hu hs) hxx hxt hut
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx t ht
    rw [← hpde' ⟨hx, ht.1.le, ht.2.le⟩]
    exact (hasDerivWithinAt_wave_t htd (fun _ ht => ⟨hx, ht⟩)
      ⟨hx, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro x hx t ht
    exact (hasDerivWithinAt_wave_t hxd (fun _ ht => ⟨hx, ht⟩)
      ⟨hx, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht x hx
    rw [← hmix (x, t) ⟨⟨hx.1.le, hx.2.le⟩, ht⟩]
    exact (hasDerivWithinAt_wave_x htd (fun _ hx => ⟨hx, ht⟩)
      ⟨⟨hx.1.le, hx.2.le⟩, ht⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · intro t ht x hx
    exact (hasDerivWithinAt_wave_x hxd (fun _ hx => ⟨hx, ht⟩)
      ⟨⟨hx.1.le, hx.2.le⟩, ht⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · intro t ht
    exact ⟨deriv_zero_of_eq_zero hT ht (hut a ⟨le_rfl, hab.le⟩ t ht)
      (fun r hr => (hbd r hr).1),
      deriv_zero_of_eq_zero hT ht (hut b ⟨hab.le, le_rfl⟩ t ht)
      (fun r hr => (hbd r hr).2)⟩
  · intro x hx
    refine ⟨(hinit x hx).2, ?_, (hinit x hx).1⟩
    exact deriv_zero_of_eq_zero hab hx
      (hasDerivWithinAt_wave_x hud (fun _ hx => ⟨hx, le_rfl, hT.le⟩)
        ⟨hx, le_rfl, hT.le⟩) (fun y hy => (hinit y hy).1)
/-- **Evans §2.4.3, Theorem 5, p. 82 (proof p. 83)**, in one space dimension.
The book treats bounded smooth domains in `n` dimensions; here the domain is `(a,b)`.
Two `C²` functions on the closed cylinder with equal wave operators, boundary values,
initial displacements and initial velocities agree on the cylinder. Equality of the wave
operators expresses a common, arbitrary forcing term. `ContDiffOn` and derivatives within
the closed cylinder express regularity up to the boundary without assumptions outside it.
The proof applies the integral energy method to their difference. -/
theorem wave_unique_interval {u v : ℝ × ℝ → ℝ} {a b T : ℝ}
    (hab : a < b) (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ 2 v (Icc a b ×ˢ Icc 0 T))
    (hforcing : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc 0 T,
      waveDt (waveDt u (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t) -
        waveDx (waveDx u (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t) =
      waveDt (waveDt v (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t) -
        waveDx (waveDx v (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) (x, t))
    (hboundary : ∀ t ∈ Icc 0 T, u (a, t) = v (a, t) ∧ u (b, t) = v (b, t))
    (hinitial : ∀ x ∈ Icc a b, u (x, 0) = v (x, 0))
    (hvelocity : ∀ x ∈ Ioo a b,
      waveDt u (Icc a b ×ˢ Icc 0 T) (x, 0) =
        waveDt v (Icc a b ×ˢ Icc 0 T) (x, 0)) :
    EqOn u v (Icc a b ×ˢ Icc 0 T) := by
  let S := Icc a b ×ˢ Icc (0 : ℝ) T
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hu' : DifferentiableOn ℝ u S := hu.differentiableOn (by norm_num)
  have hv' : DifferentiableOn ℝ v S := hv.differentiableOn (by norm_num)
  have hvelocity' : ∀ x ∈ Icc a b, waveDt u S (x, 0) = waveDt v S (x, 0) := by
    apply Set.EqOn.of_subset_closure hvelocity
      (continuous_slice_x (continuousOn_waveDt hu hs) ⟨le_rfl, hT.le⟩)
      (continuous_slice_x (continuousOn_waveDt hv hs) ⟨le_rfl, hT.le⟩)
      Ioo_subset_Icc_self
    rw [closure_Ioo hab.ne]
  have hz := wave_zero_on_rectangle (u := fun p => u p - v p) hab hT (hu.sub hv)
    (by
      intro x hx t ht
      have hp : (x, t) ∈ S := ⟨⟨hx.1.le, hx.2.le⟩, ht.1.le, ht.2.le⟩
      rw [waveDt_waveDt_sub hu hv hs hp, waveDx_waveDx_sub hu hv hs hp]
      have h := hforcing x hx t ⟨ht.1, ht.2.le⟩
      linarith)
    (by intro t ht; simp [(hboundary t ht).1, (hboundary t ht).2])
    (by
      intro x hx
      refine ⟨sub_eq_zero.mpr (hinitial x hx), ?_⟩
      rw [waveDt_sub hu' hv' hs ⟨hx, le_rfl, hT.le⟩]
      exact sub_eq_zero.mpr (hvelocity' x hx))
  intro p hp
  exact sub_eq_zero.mp (hz p.1 hp.1 p.2 hp.2)

private theorem uniqueDiffOn_wave_halfspace :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private theorem closure_interior_wave_halfspace :
    closure (interior ((univ : Set ℝ) ×ˢ Ici (0 : ℝ))) =
      (univ : Set ℝ) ×ˢ Ici (0 : ℝ) := by
  simp [interior_prod_eq, closure_prod_eq]

private theorem wave_zero_on_closed_interval {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hz : ∀ x ∈ Ioo a b, f x = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  exact Set.EqOn.of_subset_closure hz hf continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])

private theorem wave_initial_spatial_derivative_zero {u : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 2 u ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)))
    (hz : ∀ x ∈ Ioo a b, u (x, 0) = 0) :
    ∀ x ∈ Icc a b, u (x, 0) = 0 ∧
      waveDx u ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) (x, 0) = 0 := by
  have hc : ContinuousOn (fun x => u (x, 0)) (Icc a b) :=
    hu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => (by simp))
  have hz' := wave_zero_on_closed_interval hab hc hz
  intro x hx
  refine ⟨hz' x hx, ?_⟩
  exact deriv_zero_of_eq_zero hab hx
    (hasDerivWithinAt_wave_x (hu.differentiableOn (by norm_num))
      (fun _ _ => (by simp)) (by simp)) hz'

private theorem waveDx_add {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hu : DifferentiableOn ℝ u s) (hv : DifferentiableOn ℝ v s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    waveDx (fun q => u q + v q) s p = waveDx u s p + waveDx v s p := by
  unfold waveDx
  rw [fderivWithin_fun_add (hs p hp) (hu p hp) (hv p hp)]
  rfl

private theorem waveDt_add {u v : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hu : DifferentiableOn ℝ u s) (hv : DifferentiableOn ℝ v s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    waveDt (fun q => u q + v q) s p = waveDt u s p + waveDt v s p := by
  unfold waveDt
  rw [fderivWithin_fun_add (hs p hp) (hu p hp) (hv p hp)]
  rfl

private theorem transport_zero {f : ℝ × ℝ → ℝ} {c x t : ℝ}
    (hf : DifferentiableOn ℝ f ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)))
    (htransport : ∀ p ∈ (univ : Set ℝ) ×ˢ Ici (0 : ℝ), 0 < p.2 →
      c * waveDx f ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) p +
        waveDt f ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) p = 0)
    (ht : 0 ≤ t) (hinit : f (x - c * t, 0) = 0) : f (x, t) = 0 := by
  let path : ℝ → ℝ × ℝ := fun s => (x + c * (s - t), s)
  have hmaps : MapsTo path (Icc 0 t) ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) :=
    fun s hs => ⟨mem_univ _, hs.1⟩
  have hpath (s : ℝ) : HasDerivWithinAt path (c, 1) (Icc 0 t) s := by
    simpa [path] using
      ((((hasDerivWithinAt_id s (Icc 0 t)).sub_const t).const_mul c).const_add x).prodMk
        (hasDerivWithinAt_id s (Icc 0 t))
  have hc : ContinuousOn (fun s => f (path s)) (Icc 0 t) :=
    hf.continuousOn.comp (fun s hs => (hpath s).continuousWithinAt) hmaps
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun s => f (path s)) 0 s := by
    have hs' : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have h := hasDerivWithinAt_wave_comp hf (hpath s) hmaps (hmaps hs')
    have hz := htransport (path s) (hmaps hs') hs.1
    simpa only [Prod.fst, Prod.snd, one_mul, hz] using
      h.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hzero : f (path 0) = 0 := by
    simpa [path, sub_eq_add_neg] using hinit
  have h := eq_zero_of_deriv_zero ht hc hd hzero
  simpa [path] using h

/-- **Evans §2.4.3, Theorem 6, p. 84** (cone defined on p. 83), in one space dimension.
The book states this in `n` dimensions. A `C²` solution of `u_tt = u_xx` on the
nonnegative-time half-space, whose initial displacement and velocity vanish on the open
ball `(x₀-t₀,x₀+t₀)`, vanishes on the entire closed backwards cone, including its apex.
`ContDiffOn` expresses regularity up to initial time; no regularity at negative times is
assumed. In one dimension we prove the same domain-of-dependence conclusion by the two
characteristic quantities `u_t + u_x` and `u_t - u_x`. -/
theorem wave_finite_propagation {u : ℝ × ℝ → ℝ} {x₀ t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hu : ContDiffOn ℝ 2 u ((univ : Set ℝ) ×ˢ Ici 0))
    (hpde : ∀ x t : ℝ, 0 < t →
      waveDt (waveDt u ((univ : Set ℝ) ×ˢ Ici 0)) ((univ : Set ℝ) ×ˢ Ici 0) (x, t) =
      waveDx (waveDx u ((univ : Set ℝ) ×ˢ Ici 0)) ((univ : Set ℝ) ×ˢ Ici 0) (x, t))
    (hinitial : ∀ x ∈ Ioo (x₀ - t₀) (x₀ + t₀), u (x, 0) = 0)
    (hvelocity : ∀ x ∈ Ioo (x₀ - t₀) (x₀ + t₀),
      waveDt u ((univ : Set ℝ) ×ˢ Ici 0) (x, 0) = 0) :
    ∀ x t : ℝ, t ∈ Icc 0 t₀ → |x - x₀| ≤ t₀ - t → u (x, t) = 0 := by
  let S := (univ : Set ℝ) ×ˢ Ici (0 : ℝ)
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_wave_halfspace
  have hud : DifferentiableOn ℝ u S := hu.differentiableOn (by norm_num)
  have hxd := differentiableOn_waveDx hu hs
  have htd := differentiableOn_waveDt hu hs
  have hmix (p : ℝ × ℝ) (hp : p ∈ S) :
      waveDx (waveDt u S) S p = waveDt (waveDx u S) S p :=
    waveDx_waveDt hu hs hp (by rw [closure_interior_wave_halfspace]; exact hp)
  have hab : x₀ - t₀ < x₀ + t₀ := by linarith
  have hbase := wave_initial_spatial_derivative_zero hab hu hinitial
  have hvel : ∀ x ∈ Icc (x₀ - t₀) (x₀ + t₀), waveDt u S (x, 0) = 0 := by
    apply wave_zero_on_closed_interval hab _ hvelocity
    exact (continuousOn_waveDt hu hs).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => by simp)
  have hplus (p : ℝ × ℝ) (hp : p ∈ S) (ht : 0 < p.2) :
      (-1) * waveDx (fun q => waveDt u S q + waveDx u S q) S p +
        waveDt (fun q => waveDt u S q + waveDx u S q) S p = 0 := by
    rw [waveDx_add htd hxd hs hp, waveDt_add htd hxd hs hp]
    have h := hpde p.1 p.2 ht
    have hm := hmix p hp
    change waveDt (waveDt u S) S p = waveDx (waveDx u S) S p at h
    linarith
  have hminus (p : ℝ × ℝ) (hp : p ∈ S) (ht : 0 < p.2) :
      (1 : ℝ) * waveDx (fun q => waveDt u S q - waveDx u S q) S p +
        waveDt (fun q => waveDt u S q - waveDx u S q) S p = 0 := by
    rw [waveDx_sub htd hxd hs hp, waveDt_sub htd hxd hs hp]
    have h := hpde p.1 p.2 ht
    have hm := hmix p hp
    change waveDt (waveDt u S) S p = waveDx (waveDx u S) S p at h
    linarith
  have hdt (x t : ℝ) (ht : t ∈ Icc 0 t₀) (hc : |x - x₀| ≤ t₀ - t) :
      waveDt u S (x, t) = 0 := by
    have hlr := abs_le.mp hc
    have hleft : x - t ∈ Icc (x₀ - t₀) (x₀ + t₀) := by
      constructor <;> linarith [ht.1]
    have hright : x + t ∈ Icc (x₀ - t₀) (x₀ + t₀) := by
      constructor <;> linarith [ht.1]
    have hp : waveDt u S (x, t) + waveDx u S (x, t) = 0 :=
      transport_zero (htd.add hxd) hplus ht.1 (by
        simp only [neg_mul, one_mul, sub_neg_eq_add, Pi.add_apply]
        rw [hvel (x + t) hright, (hbase (x + t) hright).2, add_zero])
    have hm : waveDt u S (x, t) - waveDx u S (x, t) = 0 :=
      transport_zero (htd.sub hxd) hminus ht.1 (by
        simp only [one_mul, Pi.sub_apply]
        rw [hvel (x - t) hleft, (hbase (x - t) hleft).2, sub_self])
    linarith
  intro x t ht hc
  apply eq_zero_of_deriv_zero ht.1
  · exact hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨mem_univ _, hs.1⟩)
  · intro s hs'
    have hs₀ : s ∈ Icc 0 t₀ := ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
    have hcs : |x - x₀| ≤ t₀ - s := by linarith [hs'.2]
    have hd := hasDerivWithinAt_wave_t hud
      (i := Icc 0 t) (x := x) (t := s)
      (fun r hr => ⟨mem_univ _, hr.1⟩) ⟨mem_univ _, hs'.1.le⟩
    simpa [hdt x s hs₀ hcs] using hd.hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  · apply (hbase x _).1
    have hlr := abs_le.mp hc
    constructor <;> linarith [ht.1]

end PDEBase.Hyperbolic
