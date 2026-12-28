/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.TorusVectorCalculus
import AnalysisBase.Domains.TorusCellCalculus
import AnalysisBase.Sobolev.CylinderGreen

/-!
# Vector calculus on the periodic cell

Classical calculus for time-dependent functions and vector fields on `EuclideanSpace ℝ (Fin d)`
that are integer-periodic in space, stated with the library's `partialDeriv`, `IsPeriodic` and
`euclideanCell` (`AnalysisBase.Spec.Domains.Torus`).

* `dtVec f t x`, the time derivative `∂ₜ f`; `divVec F`, the divergence; `jac v t x`, the Jacobian
  matrix `(∂ⱼ vᵢ)ᵢⱼ`; `matDeriv f v`, the material derivative `∂ₜ f + v · Df`, and `matDerivVec`.
* Time and space derivatives of a `C^n` map on `I × ℝᵈ` are `C^{n-1}`, and mixed second
  derivatives commute (`dtVec_partialDeriv_comm`, `partialDeriv_comm`).
* Product, sum and scalar chain rules for `dtVec`, `partialDeriv` and `matDeriv`.
* The first Eulerian transport rule on the cell:
  `d/dt ∫ f = ∫ (∂ₜ f + v · Df + f div v)` (`deriv_integral_cell_eq_matDeriv_add_div`), and the
  commutator `D_t (div v) = div (D_t v) - tr ((Dv)²)` (`matDeriv_divVec`).
* The Piola identity: each row of the cofactor matrix of the Jacobian of a `C²` map is divergence
  free (`piola_identity`).

Differentiation under the cell integral uses Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`
with a bound from compactness of the closed cell. Integration by parts is the library's
`integral_partialDeriv_eq_zero_c1` (`AnalysisBase.Sobolev.CylinderGreen`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix BigOperators

namespace AnalysisBase.Domains

noncomputable section

section Calculus

variable {d : ℕ}

theorem matDerivVec_apply (v w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matDerivVec v w t x i = matDeriv (fun τ y => w τ y i) v t x := rfl

/-! ### Coordinates and slices -/

theorem contDiff_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}
    {g : X → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ n g) (i : Fin d) : ContDiff ℝ n
        (fun x => g x i) :=
  (contDiff_piLp 2).mp hg i

theorem contDiffOn_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}
    {g : X → EuclideanSpace ℝ (Fin d)} {s : Set X} (hg : ContDiffOn ℝ n g s) (i : Fin d) :
    ContDiffOn ℝ n (fun x => g x i) s :=
  (contDiffOn_piLp 2).mp hg i

/-- A spatial slice of a map that is `C^n` on `I × ℝᵈ` is `C^n`. -/
theorem contDiff_slice_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → EuclideanSpace ℝ (Fin d) → E} {I : Set ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (f t) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ => ⟨ht, mem_univ y⟩)

/-- A time slice of a map that is `C^n` on `I × ℝᵈ`, with `I` open, is `C^n` near `t`. -/
theorem contDiffAt_timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → EuclideanSpace ℝ (Fin d) → E} {I : Set ℝ} (hI : IsOpen I) {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
        (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ n (fun τ => f τ x) t :=
  ((hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hτ => ⟨hτ, mem_univ x⟩)).contDiffAt
    (hI.mem_nhds ht))

theorem differentiableAt_timeSlice {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
        (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun τ => f τ x) t :=
  (contDiffAt_timeSlice hI hf ht x).differentiableAt one_ne_zero

theorem dtVec_eq_fderiv {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
        (x : EuclideanSpace ℝ (Fin d)) :
    dtVec f t x = fderiv ℝ (Function.uncurry f) (t, x) (1, 0) := by
  have hcd : ContDiffAt ℝ 1 (Function.uncurry f) (t, x) :=
    hf.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (t, x) := hcd.differentiableAt one_ne_zero
  have hline : HasDerivAt (fun τ : ℝ => (τ, x)) (1, (0 : (EuclideanSpace ℝ (Fin d)))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv

theorem partialDeriv_eq_fderiv_uncurry {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    partialDeriv i (f t) x =
      fderiv ℝ (Function.uncurry f) (t, x) (0, EuclideanSpace.single i 1) := by
  have hcd : ContDiffAt ℝ 1 (Function.uncurry f) (t, x) :=
    hf.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (t, x) := hcd.differentiableAt one_ne_zero
  have hline : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin d)) => (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const (t : ℝ) x).prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (f t)
      ((fderiv ℝ (Function.uncurry f) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hdiff.hasFDerivAt.comp x hline
  simp [partialDeriv, hcomp.fderiv]

/-- The time derivative of a `C^n` map on `I × ℝᵈ` is `C^m` for `m + 1 ≤ n`. -/
theorem dtVec_contDiffOn {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {m n : ℕ∞ω} (hmn : m + 1 ≤ n) (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (dtVec f)) (I ×ˢ univ) := by
  have hopen : IsOpen (I ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) := hI.prod isOpen_univ
  have h1 := (hf.fderivWithin hopen.uniqueDiffOn hmn).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : (EuclideanSpace ℝ (Fin d))))))
  have hfd : ContDiffOn ℝ m
      (fun p : ℝ × (EuclideanSpace ℝ (Fin d)) => fderiv ℝ (Function.uncurry f) p (1, 0)) (I ×ˢ univ)
          :=
    h1.congr (fun p hp => by rw [fderivWithin_of_isOpen hopen hp])
  exact hfd.congr (fun p hp => dtVec_eq_fderiv hI (hf.of_le (le_trans (by simp) hmn)) hp.1 p.2)

/-- A space derivative of a `C^n` map on `I × ℝᵈ` is `C^m` for `m + 1 ≤ n`. -/
theorem partialDeriv_contDiffOn {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {m n : ℕ∞ω} (hmn : m + 1 ≤ n) (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ univ))
    (i : Fin d) :
    ContDiffOn ℝ m (Function.uncurry (fun t x => partialDeriv i (f t) x)) (I ×ˢ univ) := by
  have hopen : IsOpen (I ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) := hI.prod isOpen_univ
  have h1 := (hf.fderivWithin hopen.uniqueDiffOn hmn).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (EuclideanSpace.single i 1 : (EuclideanSpace ℝ (Fin d))))))
  have hfd : ContDiffOn ℝ m
      (fun p : ℝ × (EuclideanSpace ℝ (Fin d))
          => fderiv ℝ (Function.uncurry f) p (0, EuclideanSpace.single i 1))
      (I ×ˢ univ) :=
    h1.congr (fun p hp => by rw [fderivWithin_of_isOpen hopen hp])
  exact hfd.congr (fun p hp =>
    partialDeriv_eq_fderiv_uncurry hI (hf.of_le (le_trans (by simp) hmn)) hp.1 p.2 i)

theorem contDiff_partialDeriv_of_contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ (n + 1) f)
    (i : Fin d) : ContDiff ℝ n (partialDeriv i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hf.fderiv_right le_rfl)

/-- Mixed second derivatives of a `C²` function on `ℝᵈ` commute. -/
theorem partialDeriv_comm {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    partialDeriv j (partialDeriv i f) x = partialDeriv i (partialDeriv j f) x := by
  have hf_at : ContDiffAt ℝ 2 f x := hf.contDiffAt
  have h_symm := hf_at.isSymmSndFDerivAt (by simp)
  have heq : ∀ v w : (EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
    intro v w
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun y => fderiv ℝ f y v) x w =
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) w := by
      rw [← h1]; rfl
    rw [h2]; rfl
  change fderiv ℝ (fun y => partialDeriv i f y) x (EuclideanSpace.single j 1) =
    fderiv ℝ (fun y => partialDeriv j f y) x (EuclideanSpace.single i 1)
  dsimp only [partialDeriv]
  rw [heq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1),
    heq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  exact h_symm.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Time and space derivatives commute for a `C²` map on `I × ℝᵈ`. -/
theorem dtVec_partialDeriv_comm {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dtVec (fun τ y => partialDeriv i (f τ) y) t x = partialDeriv i (dtVec f t) x := by
  have hopen : IsOpen (I ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) := hI.prod isOpen_univ
  have hf_at : ContDiffAt ℝ 2 (Function.uncurry f) (t, x) :=
    hf.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hsymm := (hf_at.isSymmSndFDerivAt (by simp)).eq
  have h_eval : ∀ v w : ℝ × (EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (fun p => fderiv ℝ (Function.uncurry f) p v) (t, x) w =
        fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) w v := by
    intro v w
    have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (t, x) :=
      ((hf_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (t, x) hdf.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun p => fderiv ℝ (Function.uncurry f) p v) (t, x) w =
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x))) w := by
      rw [← h1]; rfl
    rw [h2]; rfl
  have h1 : ContDiffOn ℝ 1 (Function.uncurry (fun τ y => partialDeriv i (f τ) y)) (I ×ˢ univ) :=
    partialDeriv_contDiffOn hI (by norm_num) hf i
  have h2 : ContDiffOn ℝ 1 (Function.uncurry (dtVec f)) (I ×ˢ univ) :=
    dtVec_contDiffOn hI (by norm_num) hf
  rw [dtVec_eq_fderiv hI h1 ht x, partialDeriv_eq_fderiv_uncurry hI h2 ht x i]
  have hev1 : Function.uncurry (fun τ y => partialDeriv i (f τ) y) =ᶠ[𝓝 (t, x)]
      fun p : ℝ × (EuclideanSpace ℝ (Fin d)) =>
        fderiv ℝ (Function.uncurry f) p (0, EuclideanSpace.single i 1) := by
    filter_upwards [hopen.mem_nhds ⟨ht, mem_univ x⟩] with p hp
    exact partialDeriv_eq_fderiv_uncurry hI (hf.of_le (by norm_num)) hp.1 p.2 i
  have hev2 : Function.uncurry (dtVec f) =ᶠ[𝓝 (t, x)]
      fun p : ℝ × (EuclideanSpace ℝ (Fin d)) => fderiv ℝ (Function.uncurry f) p (1, 0) := by
    filter_upwards [hopen.mem_nhds ⟨ht, mem_univ x⟩] with p hp
    exact dtVec_eq_fderiv hI (hf.of_le (by norm_num)) hp.1 p.2
  rw [hev1.fderiv_eq, hev2.fderiv_eq, h_eval, h_eval]
  exact hsymm (1, 0) (0, EuclideanSpace.single i 1)

/-! ### Periodicity -/

theorem isPeriodic_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPeriodic f) (hg : IsPeriodic g)
    :
    IsPeriodic (fun x => f x * g x) := fun k x => by
  simp only [hf k x, hg k x]

theorem isPeriodic_dtVec {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hp : ∀ t ∈ I, IsPeriodic (f t)) {t : ℝ} (ht : t ∈ I) :
    IsPeriodic (dtVec f t) := fun k x => by
  have hev : (fun τ => f τ (x + WithLp.toLp 2 (fun i => (k i : ℝ)))) =ᶠ[𝓝 t]
      (fun τ => f τ x) :=
    Filter.eventually_of_mem (hI.mem_nhds ht) (fun τ hτ => hp τ hτ k x)
  exact hev.deriv_eq

theorem isPeriodic_partialDeriv_vec {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodic v) (i j : Fin d) :
    IsPeriodic (partialDeriv j (fun y => v y i)) :=
  IsPeriodic.partialDeriv (f := fun y => v y i) (fun k x => by simp [hv k x]) j

theorem isPeriodic_divVec {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodic v) : IsPeriodic (divVec v) :=
  fun k x => Finset.sum_congr rfl (fun i _ => isPeriodic_partialDeriv_vec hv i i k x)


/-! ### Sum, product and chain rules -/

theorem partialDeriv_const (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun _ => c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : (EuclideanSpace ℝ (Fin d))}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

theorem partialDeriv_const_mul (i : Fin d) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : (EuclideanSpace ℝ (Fin d))}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  simp [partialDeriv, fderiv_const_mul hf]

theorem partialDeriv_mul (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : (EuclideanSpace ℝ (Fin d))}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    fderiv_fun_mul hf hg
  simp [partialDeriv, h]
  ring

theorem partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ k ∈ s, ContDiff ℝ 1 (f k)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    partialDeriv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  have hdiff : ∀ k ∈ s, DifferentiableAt ℝ (f k) x := fun k hk =>
    (hf k hk).differentiable one_ne_zero x
  simp only [partialDeriv, fderiv_fun_sum hdiff, sum_apply]

theorem partialDeriv_comp_scalar {P : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hP : ContDiffOn ℝ 1 P S) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {x : (EuclideanSpace ℝ (Fin d))} (hx : f x ∈ S) (i : Fin d) :
    partialDeriv i (fun y => P (f y)) x = deriv P (f x) * partialDeriv i f x := by
  have hP_at : DifferentiableAt ℝ P (f x) :=
    (hP.contDiffAt (hS.mem_nhds hx)).differentiableAt one_ne_zero
  have hf_at : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have hc := hP_at.hasDerivAt.comp_hasFDerivAt x hf_at.hasFDerivAt
  rw [partialDeriv, show (fun y => P (f y)) = P ∘ f from rfl, hc.fderiv]
  simp [partialDeriv]

theorem dtVec_add {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
        (x : EuclideanSpace ℝ (Fin d)) :
    dtVec (fun τ y => f τ y + g τ y) t x = dtVec f t x + dtVec g t x :=
  deriv_fun_add (differentiableAt_timeSlice hI hf ht x) (differentiableAt_timeSlice hI hg ht x)

theorem dtVec_mul {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
        (x : EuclideanSpace ℝ (Fin d)) :
    dtVec (fun τ y => f τ y * g τ y) t x = dtVec f t x * g t x + f t x * dtVec g t x :=
  deriv_fun_mul (differentiableAt_timeSlice hI hf ht x) (differentiableAt_timeSlice hI hg ht x)

theorem dtVec_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    (hI : IsOpen I)
    (hf : ∀ k ∈ s, ContDiffOn ℝ 1 (Function.uncurry (f k)) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (x : EuclideanSpace ℝ (Fin d)) :
    dtVec (fun τ y => ∑ k ∈ s, f k τ y) t x = ∑ k ∈ s, dtVec (f k) t x := by
  have hdiff : ∀ k ∈ s, DifferentiableAt ℝ (fun τ => f k τ x) t := fun k hk =>
    differentiableAt_timeSlice hI (hf k hk) ht x
  simp only [dtVec, deriv_fun_sum hdiff]

theorem dtVec_comp_scalar {P : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hP : ContDiffOn ℝ 1 P S) {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    {x : (EuclideanSpace ℝ (Fin d))} (hx : f t x ∈ S) :
    dtVec (fun τ y => P (f τ y)) t x = deriv P (f t x) * dtVec f t x := by
  have hP_at : DifferentiableAt ℝ P (f t x) :=
    (hP.contDiffAt (hS.mem_nhds hx)).differentiableAt one_ne_zero
  exact (hP_at.hasDerivAt.comp t (differentiableAt_timeSlice hI hf ht x).hasDerivAt).deriv

/-- Chain rule for the material derivative with a scalar function `P`. -/
theorem matDeriv_comp_scalar {P : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hP : ContDiffOn ℝ 1 P S) {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
        {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) {x : (EuclideanSpace ℝ (Fin d))} (hx : f t x ∈ S) :
    matDeriv (fun τ y => P (f τ y)) v t x = deriv P (f t x) * matDeriv f v t x := by
  have hf_slice : ContDiff ℝ 1 (f t) := contDiff_slice_of_contDiffOn hf ht
  simp only [matDeriv, dtVec_comp_scalar hS hP hI hf ht hx]
  have hsum : ∑ i : Fin d, v t x i * partialDeriv i (fun y => P (f t y)) x =
      deriv P (f t x) * ∑ i : Fin d, v t x i * partialDeriv i (f t) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [partialDeriv_comp_scalar hS hP hf_slice hx i]
    ring
  rw [hsum]
  ring

/-- Product rule for the material derivative. -/
theorem matDeriv_mul {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
        (x : EuclideanSpace ℝ (Fin d)) :
    matDeriv (fun τ y => f τ y * g τ y) v t x =
      matDeriv f v t x * g t x + f t x * matDeriv g v t x := by
  simp only [matDeriv, dtVec_mul hI hf hg ht x]
  have hf1 : DifferentiableAt ℝ (f t) x :=
    (contDiff_slice_of_contDiffOn hf ht).differentiable one_ne_zero x
  have hg1 : DifferentiableAt ℝ (g t) x :=
    (contDiff_slice_of_contDiffOn hg ht).differentiable one_ne_zero x
  have h1 : ∀ i, partialDeriv i (fun y => f t y * g t y) x =
      partialDeriv i (f t) x * g t x + f t x * partialDeriv i (g t) x :=
    fun i => partialDeriv_mul i hf1 hg1
  simp_rw [h1]
  have hs : ∑ i : Fin d, v t x i *
        (partialDeriv i (f t) x * g t x + f t x * partialDeriv i (g t) x) =
      (∑ i : Fin d, v t x i * partialDeriv i (f t) x) * g t x +
        f t x * (∑ i : Fin d, v t x i * partialDeriv i (g t) x) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs]
  ring

/-- The divergence of a scalar multiple of a vector field. -/
theorem divVec_smul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f)
    (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin d)) :
    divVec (fun y => f y • F y) x =
      (∑ i : Fin d, F x i * partialDeriv i f x) + f x * divVec F x := by
  simp only [divVec]
  have hterm : ∀ i : Fin d, partialDeriv i (fun y => (f y • F y) i) x =
      F x i * partialDeriv i f x + f x * partialDeriv i (fun y => F y i) x := by
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [partialDeriv_mul i (hf.differentiable one_ne_zero x)
      ((contDiff_coord hF i).differentiable one_ne_zero x)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Smoothness and periodicity of the derived quantities -/

theorem divVec_contDiffOn {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hI : IsOpen I)
    {m n : ℕ∞ω} (hmn : m + 1 ≤ n) (hv : ContDiffOn ℝ n (Function.uncurry v) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (fun t x => divVec (v t) x)) (I ×ˢ univ) := by
  have hv_i : ∀ i : Fin d,
      ContDiffOn ℝ n (Function.uncurry (fun t x => v t x i)) (I ×ˢ univ) :=
    fun i => contDiffOn_coord hv i
  change ContDiffOn ℝ m
    (fun p : ℝ × (EuclideanSpace ℝ (Fin d)) => ∑ i : Fin d, partialDeriv i (fun y => v p.1 y i) p.2)
        (I ×ˢ univ)
  exact ContDiffOn.sum (fun i _ => partialDeriv_contDiffOn hI hmn (hv_i i) i)

theorem matDeriv_contDiffOn {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hI : IsOpen I)
    {m n : ℕ∞ω} (hmn : m + 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ univ))
    (hv : ContDiffOn ℝ n (Function.uncurry v) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (matDeriv f v)) (I ×ˢ univ) := by
  have hm_le_n : m ≤ n := le_trans le_self_add hmn
  have hdt : ContDiffOn ℝ m (Function.uncurry (dtVec f)) (I ×ˢ univ) :=
    dtVec_contDiffOn hI hmn hf
  have hsum : ContDiffOn ℝ m
      (fun p : ℝ × (EuclideanSpace ℝ (Fin d))
          => ∑ i : Fin d, v p.1 p.2 i * partialDeriv i (f p.1) p.2)
      (I ×ˢ univ) :=
    ContDiffOn.sum (fun i _ =>
      ((contDiffOn_coord hv i).of_le hm_le_n).mul (partialDeriv_contDiffOn hI hmn hf i))
  exact hdt.add hsum

theorem matDerivVec_contDiffOn {v w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} (hI : IsOpen I)
    {m n : ℕ∞ω} (hmn : m + 1 ≤ n)
    (hv : ContDiffOn ℝ n (Function.uncurry v) (I ×ˢ univ))
    (hw : ContDiffOn ℝ n (Function.uncurry w) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (matDerivVec v w)) (I ×ˢ univ) := by
  rw [contDiffOn_piLp 2]
  intro i
  exact matDeriv_contDiffOn hI hmn (contDiffOn_coord hw i) hv

theorem isPeriodic_matDeriv {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hI : IsOpen I)
    (hf_per : ∀ t ∈ I, IsPeriodic (f t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    {t : ℝ} (ht : t ∈ I) : IsPeriodic (matDeriv f v t) := fun k x => by
  simp only [matDeriv]
  rw [isPeriodic_dtVec hI hf_per ht k x]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 : v t (x + WithLp.toLp 2 (fun i => (k i : ℝ))) j = v t x j := by
    rw [hv_per t ht k x]
  rw [h1, IsPeriodic.partialDeriv (hf_per t ht) j k x]

theorem isPeriodic_matDerivVec {v w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} (hI : IsOpen I)
    (hw_per : ∀ t ∈ I, IsPeriodic (w t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    {t : ℝ} (ht : t ∈ I) : IsPeriodic (matDerivVec v w t) := fun k x => by
  ext i
  rw [matDerivVec_apply, matDerivVec_apply]
  exact isPeriodic_matDeriv hI (fun τ hτ k y => by simp only [hw_per τ hτ k y]) hv_per ht k x

end Calculus

section Integral

variable {d : ℕ}

theorem continuous_divVec {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) : Continuous (divVec F) := by
  unfold divVec
  exact continuous_finsetSum _ fun i _ =>
    ((contDiff_coord hF i).continuous_fderiv (by decide)).clm_apply continuous_const

/-- The divergence theorem on the periodic cell: a `C¹` periodic vector field has divergence
with zero integral. -/
theorem integral_divVec_eq_zero {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hp : IsPeriodic F) :
    ∫ x in euclideanCell d, divVec F x = 0 := by
  have hterm : ∀ i : Fin d,
      IntegrableOn (fun x => partialDeriv i (fun y => F y i) x) (euclideanCell d) := by
    intro i
    exact integrableOn_euclideanCell
      (((contDiff_coord hF i).continuous_fderiv (by decide)).clm_apply continuous_const)
  unfold divVec
  rw [integral_finsetSum _ (fun i _ => hterm i)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1 (contDiff_coord hF i)
    (fun k x => by simp only [hp k x]) i

/-- Differentiation under the integral over the periodic cell, for a `C¹` integrand on
`I × ℝᵈ`. -/
theorem hasDerivAt_integral_cell {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ => ∫ x in euclideanCell d, f τ x)
      (∫ x in euclideanCell d, dtVec f t x) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI t ht
  have hδ : 0 < ε / 2 := by positivity
  let Kt : Set ℝ := Icc (t - ε / 2) (t + ε / 2)
  let Kx : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
  have hK : IsCompact (Kt ×ˢ Kx) :=
    isCompact_Icc.prod (CellCalculus.isCompact_closedCell d)
  have hKt : ∀ s ∈ Kt, s ∈ I := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hKsub : Kt ×ˢ Kx ⊆ I ×ˢ univ := fun p hp => ⟨hKt p.1 hp.1, mem_univ _⟩
  have hF' : ContinuousOn (Function.uncurry (dtVec f)) (I ×ˢ univ) :=
    (dtVec_contDiffOn hI (m := 0) (n := 1) (by simp) hf).continuousOn
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hF'.mono hKsub).norm
  have hdt_cont : ∀ s ∈ I, Continuous (dtVec f s) := fun s hs =>
    continuousOn_univ.mp
      (hF'.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨hs, mem_univ x⟩))
  have hs_ball : Metric.ball t (ε / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hball_I : ∀ s ∈ Metric.ball t (ε / 2), s ∈ I := fun s hs => hKt s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t (ε / 2)) (μ := volume.restrict (euclideanCell d))
    (F := f) (F' := dtVec f) (bound := fun _ => M) hs_ball
    (by
      filter_upwards [hs_ball] with s hs
      exact (contDiff_slice_of_contDiffOn hf (hball_I s hs)).continuous.aestronglyMeasurable)
    (integrableOn_euclideanCell (contDiff_slice_of_contDiffOn hf ht).continuous)
    (hdt_cont t ht).aestronglyMeasurable
    ((ae_restrict_mem (CellCalculus.measurableSet_euclideanCell d)).mono fun x hx s hs => by
      have hs' : s ∈ Kt := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hM ⟨(s, x), ⟨hs', fun i => ⟨(hx i).1.le, (hx i).2⟩⟩, rfl⟩)
    (integrableOn_euclideanCell continuous_const)
    (Filter.Eventually.of_forall fun x s hs =>
      (differentiableAt_timeSlice hI hf (hball_I s hs) x).hasDerivAt)).2

/-- First Eulerian transport rule on the cell:
`d/dt ∫ f = ∫ (D_t f + f div v)` for `C¹` periodic `f` and `v`. -/
theorem deriv_integral_cell_eq_matDeriv_add_div {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hf_per : ∀ t ∈ I, IsPeriodic (f t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ => ∫ x in euclideanCell d, f τ x) t =
      ∫ x in euclideanCell d, (matDeriv f v t x + f t x * divVec (v t) x) := by
  rw [(hasDerivAt_integral_cell hI hf ht).deriv]
  have hf1 : ContDiff ℝ 1 (f t) := contDiff_slice_of_contDiffOn hf ht
  have hv1 : ContDiff ℝ 1 (v t) := contDiff_slice_of_contDiffOn hv ht
  have hfv : ContDiff ℝ 1 (fun x => f t x • v t x) := hf1.smul hv1
  have hfv_per : IsPeriodic (fun x => f t x • v t x) := fun k x => by
    simp only [hf_per t ht k x, hv_per t ht k x]
  have hzero := integral_divVec_eq_zero hfv hfv_per
  have hdt_int : IntegrableOn (dtVec f t) (euclideanCell d) := by
    have hF' : ContinuousOn (Function.uncurry (dtVec f)) (I ×ˢ univ) :=
      (dtVec_contDiffOn hI (m := 0) (n := 1) (by simp) hf).continuousOn
    exact integrableOn_euclideanCell (continuousOn_univ.mp
      (hF'.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ x⟩)))
  have hdiv_int : IntegrableOn (divVec (fun y => f t y • v t y)) (euclideanCell d) :=
    integrableOn_euclideanCell (continuous_divVec hfv)
  have hsum_eq : (fun x => matDeriv f v t x + f t x * divVec (v t) x) =
      fun x => dtVec f t x + divVec (fun y => f t y • v t y) x := by
    ext x
    rw [divVec_smul hf1 hv1 x]
    simp only [matDeriv]
    ring
  rw [hsum_eq, integral_add hdt_int hdiv_int, hzero, add_zero]

/-- On a solution of the continuity equation `∂ₜ m + div (m v) = 0`, the material derivative of the
density is `D_t m = - m div v`. -/
theorem matDeriv_eq_neg_mul_divVec {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hm : ContDiff ℝ 1 (m t)) (hv : ContDiff ℝ 1 (v t)) (x : EuclideanSpace ℝ (Fin d))
    (hCE : dtVec m t x + divVec (fun y => m t y • v t y) x = 0) :
    matDeriv m v t x = - m t x * divVec (v t) x := by
  rw [divVec_smul hm hv x] at hCE
  simp only [matDeriv]
  linarith

/-- Second Eulerian transport rule on the cell: along the continuity equation,
`d/dt ∫ m f = ∫ m D_t f`. -/
theorem deriv_integral_cell_mul_matDeriv {m f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hI : IsOpen I)
    (hm : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ))
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hf_per : ∀ t ∈ I, IsPeriodic (f t))
    (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ => ∫ x in euclideanCell d, m τ x * f τ x) t =
      ∫ x in euclideanCell d, m t x * matDeriv f v t x := by
  rw [deriv_integral_cell_eq_matDeriv_add_div hI (hm.mul hf) hv
    (fun τ hτ => isPeriodic_mul (hm_per τ hτ) (hf_per τ hτ)) hv_per ht]
  refine setIntegral_congr_fun (CellCalculus.measurableSet_euclideanCell d) (fun x _ => ?_)
  rw [matDeriv_mul hI hm hf ht x,
    matDeriv_eq_neg_mul_divVec (contDiff_slice_of_contDiffOn hm ht)
      (contDiff_slice_of_contDiffOn hv ht) x (hCE t ht x)]
  ring

/-! ### The divergence commutator -/

/-- Divergence commutator: for `C²` `v`,
`D_t (div v) = div (D_t v) - tr ((Dv)²)`. -/
theorem matDeriv_divVec {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hI : IsOpen I)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ (Fin d)) :
    matDeriv (fun τ y => divVec (v τ) y) v t x =
      divVec (matDerivVec v v t) x - (jac v t x * jac v t x).trace := by
  have hv_i : ∀ i : Fin d, ContDiffOn ℝ 2 (Function.uncurry (fun τ y => v τ y i)) (I ×ˢ univ) :=
    fun i => contDiffOn_coord hv i
  have hv_slice : ContDiff ℝ 2 (v t) := contDiff_slice_of_contDiffOn hv ht
  have hv_i_slice : ∀ i : Fin d, ContDiff ℝ 2 (fun y => v t y i) :=
    fun i => contDiff_coord hv_slice i
  have hdt_div : dtVec (fun τ y => divVec (v τ) y) t x =
      ∑ i : Fin d, partialDeriv i (dtVec (fun τ y => v τ y i) t) x := by
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ContDiffOn ℝ 1 (Function.uncurry (fun τ y => partialDeriv i (fun z => v τ z i) y))
          (I ×ˢ univ) :=
      fun i _ => partialDeriv_contDiffOn hI (by norm_num) (hv_i i) i
    change dtVec (fun τ y => ∑ i : Fin d, partialDeriv i (fun z => v τ z i) y) t x = _
    rw [dtVec_sum Finset.univ hI hcd ht x]
    exact Finset.sum_congr rfl (fun i _ => dtVec_partialDeriv_comm hI (hv_i i) ht x i)
  have hgrad_div : ∀ j : Fin d,
      partialDeriv j (fun y => divVec (v t) y) x =
        ∑ i : Fin d, partialDeriv j (partialDeriv i (fun y => v t y i)) x := by
    intro j
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ContDiff ℝ 1 (partialDeriv i (fun y => v t y i)) := fun i _ =>
      contDiff_slice_of_contDiffOn
        (partialDeriv_contDiffOn hI (m := 1) (n := 2) (by norm_num) (hv_i i) i) ht
    change partialDeriv j (fun y => ∑ i : Fin d, partialDeriv i (fun z => v t z i) y) x = _
    exact partialDeriv_sum Finset.univ hcd x j
  have hdiv_a : divVec (matDerivVec v v t) x =
      ∑ i : Fin d, partialDeriv i (dtVec (fun τ y => v τ y i) t) x +
      ∑ i : Fin d, ∑ j : Fin d,
        (partialDeriv i (fun y => v t y j) x * partialDeriv j (fun y => v t y i) x +
         v t x j * partialDeriv i (partialDeriv j (fun y => v t y i)) x) := by
    simp only [divVec, matDerivVec_apply, matDeriv]
    have hterm : ∀ i : Fin d,
        partialDeriv i (fun y => dtVec (fun τ z => v τ z i) t y +
          ∑ j : Fin d, v t y j * partialDeriv j (fun z => v t z i) y) x =
        partialDeriv i (dtVec (fun τ z => v τ z i) t) x +
          ∑ j : Fin d,
            (partialDeriv i (fun y => v t y j) x * partialDeriv j (fun y => v t y i) x +
             v t x j * partialDeriv i (partialDeriv j (fun y => v t y i)) x) := by
      intro i
      have h1 : ContDiff ℝ 1 (dtVec (fun τ z => v τ z i) t) :=
        contDiff_slice_of_contDiffOn
          (dtVec_contDiffOn hI (m := 1) (n := 2) (by norm_num) (hv_i i)) ht
      have h2_terms : ∀ j : Fin d,
          ContDiff ℝ 1 (fun y => v t y j * partialDeriv j (fun z => v t z i) y) := fun j =>
        ((hv_i_slice j).of_le (by simp)).mul
          (contDiff_slice_of_contDiffOn
            (partialDeriv_contDiffOn hI (m := 1) (n := 2) (by norm_num) (hv_i i) j) ht)
      have h2 : ContDiff ℝ 1
          (fun y => ∑ j : Fin d, v t y j * partialDeriv j (fun z => v t z i) y) :=
        ContDiff.sum (fun j _ => h2_terms j)
      rw [partialDeriv_add i (h1.differentiable one_ne_zero x) (h2.differentiable one_ne_zero x)]
      congr 1
      rw [partialDeriv_sum Finset.univ (fun j _ => h2_terms j) x i]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hvj : DifferentiableAt ℝ (fun y => v t y j) x :=
        ((hv_i_slice j).of_le (by simp)).differentiable one_ne_zero x
      have hdv : DifferentiableAt ℝ (partialDeriv j (fun z => v t z i)) x :=
        (contDiff_slice_of_contDiffOn
          (partialDeriv_contDiffOn hI (m := 1) (n := 2) (by norm_num) (hv_i i) j)
          ht).differentiable one_ne_zero x
      exact partialDeriv_mul i hvj hdv
    simp_rw [hterm, Finset.sum_add_distrib]
  have htr : (jac v t x * jac v t x).trace =
      ∑ i : Fin d, ∑ j : Fin d,
        partialDeriv i (fun y => v t y j) x * partialDeriv j (fun y => v t y i) x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, jac, Matrix.of_apply]
    rw [Finset.sum_comm]
  simp only [matDeriv, hdt_div]
  simp_rw [hgrad_div, Finset.mul_sum]
  rw [hdiv_a, htr]
  have hcomm_sum :
      (∑ j : Fin d, ∑ i : Fin d,
        v t x j * partialDeriv j (partialDeriv i (fun y => v t y i)) x) =
      ∑ i : Fin d, ∑ j : Fin d,
        v t x j * partialDeriv i (partialDeriv j (fun y => v t y i)) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [partialDeriv_comm (hv_i_slice i) x j i]
  rw [hcomm_sum]
  simp_rw [Finset.sum_add_distrib]
  ring

end Integral

section Piola

variable {d : ℕ}

private theorem det_perm_eq (A : Matrix (Fin d) (Fin d) ℝ) : A.det =
    ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin d, A r (σ r) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']; rfl

private theorem adjugate_eq_perm_sum (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    A.adjugate j i = ∑ σ : Equiv.Perm (Fin d), if σ i = j then
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r ∈ Finset.univ.erase i, A r (σ r) else 0 := by
  rw [Matrix.adjugate_apply, det_perm_eq]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show ∏ r : Fin d, (A.updateRow i (Pi.single j 1)) r (σ r) = (if σ i = j then 1 else 0) *
      ∏ r ∈ Finset.univ.erase i, A r (σ r) by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Matrix.updateRow_self, Pi.single_apply, eq_comm]
    exact congrArg _ (Finset.prod_congr rfl fun r hr => by
      simp [Matrix.updateRow_apply, (Finset.mem_erase.mp hr).1])]; split_ifs <;> simp

private theorem partialDeriv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ r ∈ s, ContDiff ℝ 1 (f r)) (k : Fin d)
        (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (fun a => ∏ r ∈ s, f r a) x =
      ∑ r ∈ s, partialDeriv k (f r) x * ∏ l ∈ s.erase r, f l x := by
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv_const]
  | @insert a s ha ih =>
    rw [show (fun y => ∏ r ∈ insert a s, f r y) = fun y => f a y * ∏ r ∈ s, f r y from
        funext fun _ => Finset.prod_insert ha,
      partialDeriv_mul k ((hf a (Finset.mem_insert_self a s)).differentiable (by simp) x)
        ((contDiff_prod fun r hr => hf r (Finset.mem_insert_of_mem hr)).differentiable
          (by simp) x),
      ih (fun r hr => hf r (Finset.mem_insert_of_mem hr)), Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun r hr => ?_)
    have hne : r ≠ a := fun h => ha (h ▸ hr)
    rw [show (insert a s).erase r = insert a (s.erase r) by
      ext z; by_cases hza : z = a <;> by_cases hzr : z = r <;> simp [hza, hzr, hne, hne.symm],
      Finset.prod_insert (by simp [ha]), mul_left_comm]

/-- The Piola identity: for a `C²` map `Y : ℝᵈ → ℝᵈ` with Jacobian matrix
`J(a)_{r, c} = ∂_c Y_r(a)`, the rows of the cofactor matrix are divergence free:
`∑ⱼ ∂_j ((J a).adjugate j i) = 0` for every `i` and every point. -/
theorem piola_identity {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY : ContDiff ℝ 2 Y) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun a => Matrix.of (fun r c => partialDeriv c (fun y => Y y r) a)
    ∑ j : Fin d, partialDeriv j (fun a => (J a).adjugate j i) x = 0 := by
  intro J
  have hY_r := fun r => contDiff_coord hY r
  have hJ_s : ∀ r c, ContDiff ℝ 1 (fun a => J a r c) :=
    fun r c => ((hY_r r).fderiv_right (by norm_num)).clm_apply contDiff_const
  let sgn : Equiv.Perm (Fin d) → ℝ := fun σ => (Equiv.Perm.sign σ : ℤ)
  let P : Equiv.Perm (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun σ a => ∏ r ∈ Finset.univ.erase i, J a r (σ r)
  rw [show (∑ j, partialDeriv j (fun a => (J a).adjugate j i) x) = ∑ j, ∑ σ : Equiv.Perm (Fin d),
      partialDeriv j (fun a => if σ i = j then sgn σ * P σ a else 0) x from
    Finset.sum_congr rfl fun j _ => by
      rw [show (fun a => (J a).adjugate j i) = fun a => ∑ σ : Equiv.Perm (Fin d), if σ i = j
          then sgn σ * P σ a else 0 from funext fun a => adjugate_eq_perm_sum (J a) i j]
      exact partialDeriv_sum Finset.univ (fun σ _ => by
        split_ifs
        · exact contDiff_const.mul (contDiff_prod fun r _ => hJ_s r (σ r))
        · exact contDiff_const) x j, Finset.sum_comm]
  simp_rw [fun σ : Equiv.Perm (Fin d) => show ∑ j, partialDeriv j (fun a =>
      if σ i = j then sgn σ * P σ a else 0) x = sgn σ * partialDeriv (σ i) (P σ) x by
    rw [Finset.sum_eq_single (σ i) (fun j _ hj => by
      rw [show (fun a => if σ i = j then sgn σ * P σ a else 0) = fun _ => 0 from
        funext fun _ => ite_eq_right_iff.mpr fun h => absurd h.symm hj, partialDeriv_const])
      (fun h => absurd (Finset.mem_univ (σ i)) h)]
    simp only [ite_true]
    exact partialDeriv_const_mul (σ i) (sgn σ)
      ((contDiff_prod fun r _ => hJ_s r (σ r)).differentiable (by simp) x)]
  rw [Finset.sum_congr rfl fun σ _ => by
    rw [partialDeriv_finset_prod (Finset.univ.erase i) (fun r a => J a r (σ r))
      (fun r _ => hJ_s r (σ r)) (σ i) x, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hri : r ≠ i := (Finset.mem_erase.mp hr).1
  let F : Equiv.Perm (Fin d) → ℝ := fun σ => sgn σ *
    partialDeriv (σ i) (fun a => J a r (σ r)) x *
      ∏ k ∈ (Finset.univ.erase i).erase r, J x k (σ k)
  let inv : Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin d) := Equiv.mulRight (Equiv.swap i r)
  have h_opp : ∀ σ, F (inv σ) = -F σ := fun σ => by
    dsimp only [F, sgn, inv]
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hri.symm, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one]
    rw [show partialDeriv (σ r) (fun a => J a r (σ i)) x =
        partialDeriv (σ i) (fun a => J a r (σ r)) x by
      dsimp only [J, Matrix.of_apply]; exact (partialDeriv_comm (hY_r r) x (σ r) (σ i)).symm,
      Finset.prod_congr rfl fun k hk => by
        rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          (Finset.mem_erase.mp hk).1]]
    ring
  linarith [inv.sum_comp F,
    show ∑ σ, F (inv σ) = -∑ σ, F σ by simp_rw [h_opp, Finset.sum_neg_distrib],
    show (∑ σ, sgn σ * (partialDeriv (σ i) (fun a => J a r (σ r)) x *
        ∏ k ∈ (Finset.univ.erase i).erase r, J x k (σ k))) = ∑ σ, F σ from
      Finset.sum_congr rfl fun _ _ => by dsimp [F]; ring]

end Piola

end

end AnalysisBase.Domains
