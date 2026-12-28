/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.SemiconcaveSupergradients
import PDEBase.Control.OptimalTrajectoryUniqueness

/-!
# Separation of optimal trajectories in one space dimension

Let `u (t, ·)` be the value function of a Tonelli problem whose Lagrangian is the Legendre
transform of a `C²` Hamiltonian `H`, in dimension one (`E = EuclideanSpace ℝ (Fin 1)`), and assume
that `u (t, ·)` is semiconcave with a constant `Cu` independent of `t` (this follows from
second-difference bounds on `L`, `c` and `g`: `PDEBase.Control.value_semiconcave`). Two optimal
trajectories `γy`, `γz` from points `y, z` with `‖y‖, ‖z‖ ≤ R₀` satisfy
`exp (-Cstar t) ‖y - z‖ ≤ ‖γy t - γz t‖` on `[0, T]`, with `Cstar` independent of `y`, `z` and of
the trajectories (Cannarsa–Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and
Optimal Control*, Chapter 6 and 7; Cardaliaguet, *Notes on Mean Field Games*, Section 4).

The proof: with the momenta `py`, `pz` (`PDEBase.Control.optimal_pair`), `X = γy - γz` satisfies
`X' = -(∂ₚH (γy, py) - ∂ₚH (γz, pz))`, and `⟪py - pz, X⟫ ≤ Cu ‖X‖²` because `py`, `pz` are
supergradients of a semiconcave function. Since `∂ₚH (x, ·)` is monotone and Lipschitz on a
compact box, and `E` is one-dimensional, `⟪X, ∂ₚH (γy, py) - ∂ₚH (γy, pz)⟫ ≤ Lip * Cu ‖X‖²`; the
position dependence adds `Lip ‖X‖²`. Hence `exp (2 Cstar t) ‖X t‖²` has a nonnegative right
derivative.

## Main declarations

* `PDEBase.Control.optimal_pair`: the optimal path with its momentum, as a solution of the
  canonical system, a supergradient of the value function, inside a compact box (no
  differentiability of the value function is assumed).
* `PDEBase.Control.trajectory_separation`: the separation estimate.

## Implementation notes

Dimension one is used only through `PDEBase.Control.inner_le_of_euc_one`: two vectors of
`EuclideanSpace ℝ (Fin 1)` are parallel. The estimate is not claimed in higher dimension (the matrix
`∫ ∂ₚₚH` does not combine with the scalar one-sided inequality on `⟪py - pz, X⟫`).
The constant is `Cstar = Lip * Cu + Lip`, where `Lip` is a Lipschitz constant of `∂ₚH` on the box
`{‖x‖ ≤ R₀ + Mv T} × {‖p‖ ≤ C₀}`; it is the quantity `Ĉ_H Cu + B_H` of the textbook statement with
`Ĉ_H` and `B_H` replaced by one Lipschitz constant.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-! ### The optimal pair -/

section Pair

variable {r T : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal} {y : Euc d} {H : Euc d → Euc d → ℝ}
  {q C : ℝ}

/-- **The optimal pair.** An optimal velocity `ω` from `(0, y)` has a momentum `p`, continuous on
`[0, T]`, such that `(γ, p)` solves the canonical system (right derivatives on `[0, T)`),
`p u` is a supergradient of `value u` at `γ u`, and `(γ u, p u)` stays in the box
`‖γ u - y‖ ≤ Mv T`, `‖p u‖ ≤ K + T (A + Ac)`. -/
theorem optimal_pair (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (hH : IsHamiltonian H L q C) (hg : LipschitzWith K g) (hT : 0 < T)
    (hω : Admissible r T 0 ω)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T 0 ω' →
      action L c g T 0 y ω ≤ action L c g T 0 y ω') :
    ∃ p : ℝ → Euc d, ContinuousOn p (Icc 0 T) ∧
      (∀ u ∈ Ico 0 T, HasDerivWithinAt (path y 0 ω) (-DvL H (path y 0 ω u) (p u)) (Ici u) u) ∧
      (∀ u ∈ Ico 0 T, HasDerivWithinAt p
        (DxL H (path y 0 ω u) (p u) + Dxc c (path y 0 ω u) u) (Ici u) u) ∧
      (∀ u ∈ Ico 0 T, AnalysisBase.Convex.IsSupergradient (value r L c g T u)
        (path y 0 ω u) (p u)) ∧
      (∀ u ∈ Ico 0 T, ‖path y 0 ω u - y‖ ≤ speedConst r a b B (K + T * (A + Ac)) * T) ∧
      (∀ u ∈ Ico 0 T, ‖p u‖ ≤ K + T * (A + Ac)) := by
  obtain ⟨p, hpb, hDv⟩ := momentum_exists hL hc hAc hs hT hω hopt
  obtain ⟨hpc, hγd, hpd⟩ := canonical_system hL hc hAc hs hH hT hω hpb hDv
  have hspd := speed_bound hL hc hAc hs hg hT.le le_rfl hT.le hω hopt
  have hMv : 0 ≤ speedConst r a b B (K + T * (A + Ac)) :=
    le_trans zero_le_one (one_le_speedConst _ _ _ _ _)
  have hA0 := hL.A_nonneg
  refine ⟨p, hpc, hγd, hpd, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · intro ε hε
    exact (superdifferential hL hc hAc hs hg hu.1 hu.2 hω hopt hpb hDv).1 ε hε
  · have := norm_path_sub_le_speed (x := y) hu.1 hu.2.le hspd
    nlinarith [hu.2]
  · have := (superdifferential hL hc hAc hs hg hu.1 hu.2 hω hopt hpb hDv).2
    have h2 : (T - u) * (A + Ac) ≤ T * (A + Ac) :=
      mul_le_mul_of_nonneg_right (by linarith [hu.1]) (by linarith)
    linarith

end Pair

/-! ### Elementary lemmas -/

section Elementary

variable {H : Euc d → Euc d → ℝ}

/-- `∂ₚH (x, ·)` is monotone when `H (x, ·)` is convex and differentiable. -/
lemma DvL_monotone (hconv : ∀ x, ConvexOn ℝ univ (H x)) (hdiff : ∀ x, Differentiable ℝ (H x))
    (x p q : Euc d) : 0 ≤ inner ℝ (DvL H x p - DvL H x q) (p - q) := by
  have h1 := AnalysisBase.Convex.tangent_inequality (hconv x) (hdiff x p) q
  have h2 := AnalysisBase.Convex.tangent_inequality (hconv x) (hdiff x q) p
  simp only [DvL]
  have e : q - p = -(p - q) := by abel
  rw [e, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

/-- In dimension one: if `u = ∂ₚH (x, p) - ∂ₚH (x, p')` satisfies `⟪u, w⟫ ≥ 0` and
`‖u‖ ≤ Lip ‖w‖`, `w = p - p'`, and `⟪w, X⟫ ≤ Cu ‖X‖²`, then `⟪X, u⟫ ≤ Lip Cu ‖X‖²`. -/
lemma inner_le_of_euc_one {u w X : Euc 1} {Lip Cu : ℝ} (hLip : 0 ≤ Lip) (hCu : 0 ≤ Cu)
    (hmono : 0 ≤ inner ℝ u w) (hnorm : ‖u‖ ≤ Lip * ‖w‖) (hX : inner ℝ w X ≤ Cu * ‖X‖ ^ 2) :
    inner ℝ X u ≤ Lip * Cu * ‖X‖ ^ 2 := by
  by_cases hw : w = 0
  · have h0 : ‖u‖ ≤ 0 := by simpa [hw] using hnorm
    have hu : u = 0 := norm_le_zero_iff.1 h0
    rw [hu, inner_zero_right]
    positivity
  · have hfin : Module.finrank ℝ (Euc 1) = 1 := finrank_euclideanSpace_fin
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' w hw).1 hfin u
    have hww : 0 < ‖w‖ := norm_pos_iff.2 hw
    have ha0 : 0 ≤ a := by
      rw [← ha, inner_smul_left, real_inner_self_eq_norm_sq] at hmono
      simp only [conj_trivial] at hmono
      exact nonneg_of_mul_nonneg_left hmono (by positivity)
    have haL : a ≤ Lip := by
      rw [← ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0] at hnorm
      exact le_of_mul_le_mul_right hnorm hww
    rw [← ha, inner_smul_right, real_inner_comm]
    have h1 : a * inner ℝ w X ≤ a * (Cu * ‖X‖ ^ 2) := mul_le_mul_of_nonneg_left hX ha0
    have h2 : a * (Cu * ‖X‖ ^ 2) ≤ Lip * (Cu * ‖X‖ ^ 2) :=
      mul_le_mul_of_nonneg_right haL (by positivity)
    linarith

end Elementary

/-! ### The separation estimate -/

section Separation

variable {r T : ℝ} {L : Euc 1 → Euc 1 → ℝ} {c : Euc 1 → ℝ → ℝ} {g : Euc 1 → ℝ}
  {a b B A M Ac : ℝ} {K : NNReal} {H : Euc 1 → Euc 1 → ℝ} {q C : ℝ}

/-- **Separation of optimal trajectories in dimension one.** If the second differences of `L`, `c`
and `g` satisfy the bounds `BL`, `Bc`, `Cg ≥ 0` of `value_semiconcave`, then for every `R₀` there
is `Cstar ≥ 0`, depending only on `R₀` and the data, with
`exp (-Cstar t) ‖y - z‖ ≤ ‖γy t - γz t‖` for all `t ∈ [0, T]`, all `‖y‖, ‖z‖ ≤ R₀` and all optimal
velocities `ωy`, `ωz` from `(0, y)`, `(0, z)`. -/
theorem trajectory_separation (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hAc : 0 ≤ Ac) (hs : IsSmooth L c) (hH : IsHamiltonian H L q C) (hg : LipschitzWith K g)
    (hT : 0 < T) {BL Bc Cg : ℝ} (hBL0 : 0 ≤ BL) (hBc0 : 0 ≤ Bc) (hCg0 : 0 ≤ Cg)
    (hBL : ∀ y k v, L (y + k) v - 2 * L y v + L (y - k) v ≤ BL * ‖k‖ ^ 2)
    (hBc : ∀ y k s, -(c (y + k) s - 2 * c y s + c (y - k) s) ≤ Bc * ‖k‖ ^ 2)
    (hCg : ∀ y k, g (y + k) - 2 * g y + g (y - k) ≤ Cg * ‖k‖ ^ 2) {R₀ : ℝ} (_hR₀ : 0 < R₀) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧ ∀ y z : Euc 1, ‖y‖ ≤ R₀ → ‖z‖ ≤ R₀ →
      ∀ ωy ωz : ℝ → Euc 1, Admissible r T 0 ωy →
        (∀ ω' : ℝ → Euc 1, Admissible r T 0 ω' →
          action L c g T 0 y ωy ≤ action L c g T 0 y ω') → Admissible r T 0 ωz →
        (∀ ω' : ℝ → Euc 1, Admissible r T 0 ω' →
          action L c g T 0 z ωz ≤ action L c g T 0 z ω') →
        ∀ t ∈ Icc 0 T,
          Real.exp (-Cstar * t) * ‖y - z‖ ≤ ‖path y 0 ωy t - path z 0 ωz t‖ := by
  have hr := hL.one_lt
  have hA0 := hL.A_nonneg
  set C0 : ℝ := K + T * (A + Ac) with hC0
  set Mv := speedConst r a b B C0 with hMv
  have hMv0 : 0 ≤ Mv := le_trans zero_le_one (one_le_speedConst _ _ _ _ _)
  set R : ℝ := R₀ + Mv * T with hR
  set Cu : ℝ := T * (BL + Bc) + Cg with hCu
  have hCu0 : 0 ≤ Cu := by positivity
  have hbox_conv : Convex ℝ (Metric.closedBall (0 : Euc 1) R ×ˢ Metric.closedBall (0 : Euc 1) C0) :=
    (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hbox_comp : IsCompact (Metric.closedBall (0 : Euc 1) R ×ˢ
      Metric.closedBall (0 : Euc 1) C0) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K1, hK1⟩ := exists_lipschitzOnWith_of_contDiff hH.contDiff_DvL hbox_conv hbox_comp
  set Lip : ℝ := (K1 : ℝ) with hLip
  have hLip0 : 0 ≤ Lip := K1.2
  set Cs : ℝ := Lip * Cu + Lip with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨Cs, hCs0, fun y z hy hz ωy ωz hωy hopty hωz hoptz t ht => ?_⟩
  obtain ⟨py, hpyc, hyγ, hyp, hysg, hydisp, hypb⟩ := optimal_pair hL hc hAc hs hH hg hT hωy hopty
  obtain ⟨pz, hpzc, hzγ, hzp, hzsg, hzdisp, hzpb⟩ := optimal_pair hL hc hAc hs hH hg hT hωz hoptz
  set gy := path y 0 ωy with hgy
  set gz := path z 0 ωz with hgz
  have hgyc : ContinuousOn gy (Icc 0 T) := continuousOn_path_Icc hr hT.le hωy y
  have hgzc : ContinuousOn gz (Icc 0 T) := continuousOn_path_Icc hr hT.le hωz z
  -- membership in the box
  have hmemγ : ∀ (w : Euc 1) (γ : ℝ → Euc 1), ‖w‖ ≤ R₀ →
      (∀ u ∈ Ico 0 T, ‖γ u - w‖ ≤ Mv * T) →
      ∀ u ∈ Ico 0 T, γ u ∈ Metric.closedBall (0 : Euc 1) R := by
    intro w γ hw hd u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖γ u‖ ≤ ‖γ u - w‖ + ‖w‖ := by
      have := norm_add_le (γ u - w) w
      rwa [sub_add_cancel] at this
    linarith [hd u hu]
  have hKy := hmemγ y gy hy hydisp
  have hKz := hmemγ z gz hz hzdisp
  have hmemp : ∀ (p : ℝ → Euc 1), (∀ u ∈ Ico 0 T, ‖p u‖ ≤ C0) →
      ∀ u ∈ Ico 0 T, p u ∈ Metric.closedBall (0 : Euc 1) C0 := by
    intro p hp u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hp u hu
  have hPy := hmemp py hypb
  have hPz := hmemp pz hzpb
  have hconv : ∀ x, ConvexOn ℝ univ (H x) := hH.convex
  have hdiff : ∀ x, Differentiable ℝ (H x) := hH.differentiable_right
  -- semiconcavity of `u (s, ·)` with the uniform constant `Cu`
  have hsc : ∀ s ∈ Icc (0 : ℝ) T, AnalysisBase.Convex.IsSemiconcaveWith Cu
      (value r L c g T s) := by
    intro s hs' x h
    have := value_semiconcave hL hc hg hBL hBc hCg hs'.2 x h
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h1 : (T - s) * (BL + Bc) ≤ T * (BL + Bc) :=
      mul_le_mul_of_nonneg_right (by linarith [hs'.1]) (by positivity)
    simp only [hCu]
    linarith
  -- the function `F s = exp (2 Cs s) ‖X s‖²`
  set X : ℝ → Euc 1 := fun s => gy s - gz s with hX
  set X' : ℝ → Euc 1 := fun s => -(DvL H (gy s) (py s)) - -(DvL H (gz s) (pz s)) with hX'
  set F : ℝ → ℝ := fun s => Real.exp (2 * Cs * s) * ‖X s‖ ^ 2 with hF
  set F' : ℝ → ℝ := fun s => Real.exp (2 * Cs * s) * (2 * Cs) * ‖X s‖ ^ 2 +
    Real.exp (2 * Cs * s) * (2 * inner ℝ (X s) (X' s)) with hF'
  have hXc : ContinuousOn X (Icc 0 T) := hgyc.sub hgzc
  have hFc : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (hXc.norm.pow 2)
  have hFd : ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt F (F' s) (Ici s) s := by
    intro s hs'
    have h1 : HasDerivWithinAt (fun r => Real.exp (2 * Cs * r))
        (Real.exp (2 * Cs * s) * (2 * Cs)) (Ici s) s := by
      have := ((hasDerivAt_id s).const_mul (2 * Cs)).exp
      simpa using this.hasDerivWithinAt
    have h2 : HasDerivWithinAt X (X' s) (Ici s) s := (hyγ s hs').sub (hzγ s hs')
    exact h1.mul h2.norm_sq
  have hF'nonneg : ∀ s ∈ Ico (0 : ℝ) T, 0 ≤ F' s := by
    intro s hs'
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs'.1, hs'.2.le⟩
    -- the one-sided inequality for the momenta
    have hmono := AnalysisBase.Convex.inner_sub_le_of_isSupergradient (hsc s hsI)
      (hysg s hs') (hzsg s hs')
    have hmono' : inner ℝ (py s - pz s) (X s) ≤ Cu * ‖X s‖ ^ 2 := by
      simpa [hX] using hmono
    -- points in the box
    have hby := hKy s hs'
    have hbz := hKz s hs'
    have hpy := hPy s hs'
    have hpz := hPz s hs'
    have hu : ‖DvL H (gy s) (py s) - DvL H (gy s) (pz s)‖ ≤ Lip * ‖py s - pz s‖ := by
      have := hK1.dist_le_mul (gy s, py s) ⟨hby, hpy⟩ (gy s, pz s) ⟨hby, hpz⟩
      rw [Prod.dist_eq, dist_self] at this
      simp only [dist_eq_norm] at this
      rwa [max_eq_right (norm_nonneg _)] at this
    have hv : ‖DvL H (gy s) (pz s) - DvL H (gz s) (pz s)‖ ≤ Lip * ‖X s‖ := by
      have := hK1.dist_le_mul (gy s, pz s) ⟨hby, hpz⟩ (gz s, pz s) ⟨hbz, hpz⟩
      rw [Prod.dist_eq, dist_self] at this
      simp only [dist_eq_norm] at this
      rwa [max_eq_left (norm_nonneg _)] at this
    have hX1 := inner_le_of_euc_one hLip0 hCu0
      (DvL_monotone hconv hdiff (gy s) (py s) (pz s)) hu hmono'
    have hX2 : inner ℝ (X s) (DvL H (gy s) (pz s) - DvL H (gz s) (pz s)) ≤ Lip * ‖X s‖ ^ 2 := by
      calc inner ℝ (X s) (DvL H (gy s) (pz s) - DvL H (gz s) (pz s))
          ≤ ‖X s‖ * ‖DvL H (gy s) (pz s) - DvL H (gz s) (pz s)‖ := real_inner_le_norm _ _
        _ ≤ ‖X s‖ * (Lip * ‖X s‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = Lip * ‖X s‖ ^ 2 := by ring
    have hsplit : X' s = -((DvL H (gy s) (py s) - DvL H (gy s) (pz s)) +
        (DvL H (gy s) (pz s) - DvL H (gz s) (pz s))) := by
      simp only [hX']; abel
    have hinner : inner ℝ (X s) (X' s) ≥ -(Cs * ‖X s‖ ^ 2) := by
      rw [hsplit, inner_neg_right, inner_add_right]
      have : Cs * ‖X s‖ ^ 2 = Lip * Cu * ‖X s‖ ^ 2 + Lip * ‖X s‖ ^ 2 := by
        simp only [hCs]; ring
      linarith
    have hE := Real.exp_pos (2 * Cs * s)
    have : 0 ≤ 2 * Cs * ‖X s‖ ^ 2 + 2 * inner ℝ (X s) (X' s) := by nlinarith
    have e : F' s = Real.exp (2 * Cs * s) * (2 * Cs * ‖X s‖ ^ 2 + 2 * inner ℝ (X s) (X' s)) := by
      simp only [hF']; ring
    rw [e]
    exact mul_nonneg hE.le this
  -- monotonicity of `F`
  have hmon : F 0 ≤ F t := by
    have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := fun s => -F s)
      (f' := fun s => -F' s) (hFc.mono (Icc_subset_Icc le_rfl ht.2)).neg
      (fun s hs' => (hFd s ⟨hs'.1, hs'.2.trans_le ht.2⟩).neg) (B := fun _ => -F 0)
      (B' := fun _ => 0) le_rfl continuousOn_const (fun s _ => hasDerivWithinAt_const s _ _)
      (fun s hs' => by simpa using hF'nonneg s ⟨hs'.1, hs'.2.trans_le ht.2⟩)
      (x := t) ⟨ht.1, le_rfl⟩
    simpa using this
  have hF0 : F 0 = ‖y - z‖ ^ 2 := by
    simp [hF, hX, hgy, hgz, path_self]
  have hFt : F t = Real.exp (2 * Cs * t) * ‖X t‖ ^ 2 := rfl
  rw [hF0, hFt] at hmon
  have hE2 : Real.exp (-Cs * t) * Real.exp (-Cs * t) * Real.exp (2 * Cs * t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have hsq : (Real.exp (-Cs * t) * ‖y - z‖) ^ 2 ≤ ‖X t‖ ^ 2 := by
    rw [mul_pow, sq (Real.exp _)]
    have h2 : 0 ≤ Real.exp (-Cs * t) * Real.exp (-Cs * t) := by positivity
    calc Real.exp (-Cs * t) * Real.exp (-Cs * t) * ‖y - z‖ ^ 2
        ≤ Real.exp (-Cs * t) * Real.exp (-Cs * t) * (Real.exp (2 * Cs * t) * ‖X t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmon h2
      _ = ‖X t‖ ^ 2 := by rw [← mul_assoc, hE2, one_mul]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq

end Separation

end PDEBase.Control

end
