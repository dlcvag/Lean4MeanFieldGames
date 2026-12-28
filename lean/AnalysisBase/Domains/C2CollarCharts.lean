/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.C2CollarProjection
import AnalysisBase.Domains.LipschitzBoundary

/-!
# Lipschitz boundary charts of a `C²` collar

A set `Ω ⊆ ℝ^(n+1)` with a `C²` collar (see `C2Collar`) has a Lipschitz boundary
(`C2Collar.hasLipschitzBoundary`).

At a frontier point `p` with inward unit normal `ν = ∇d p`, the chart is the rigid motion
`x ↦ L (x - p)`, where `L` is a linear isometry sending `ν` to the first axis, and `d` is
`C¹` there. On a small ball the function `Φ w = d (p + w) - ⟪ν, w⟫` is `1/2`-Lipschitz.
This gives the following facts about the transported function `G = d ∘ M⁻¹`
(`exists_lipschitz_graph_of_lipschitz_sub`): `G (·, y)` is strictly increasing with slope at
least `1/2`, so it has a unique zero `γ y`, `γ` is `1`-Lipschitz, and `G > 0` exactly above the
graph of `γ`. Since `Ω = {d > 0}`, this is the chart of `HasLipschitzBoundary`.
-/

namespace AnalysisBase.Domains

open Set Metric

section Graph

variable {n : ℕ}

/-- The point `(s, y)` of the model space. -/
abbrev chartPt (s : ℝ) (y : Ambient n) : ChartSpace n := WithLp.toLp 2 (s, y)

theorem norm_chartPt_le (s : ℝ) (y : Ambient n) : ‖chartPt s y‖ ≤ |s| + ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  have h1 : (chartPt s y).fst = s := rfl
  have h2 : (chartPt s y).snd = y := rfl
  rw [h1, h2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs s, abs_nonneg s, norm_nonneg y]

theorem chartPt_sub (s s' : ℝ) (y y' : Ambient n) :
    chartPt s y - chartPt s' y' = chartPt (s - s') (y - y') := rfl

theorem abs_fst_le_norm (z : ChartSpace n) : |z.fst| ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  refine Real.abs_le_sqrt ?_
  rw [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg ‖z.snd‖]

theorem norm_snd_le_norm (z : ChartSpace n) : ‖z.snd‖ ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by simp [Real.norm_eq_abs, sq_abs]; positivity)

/-- If `G` is `0` at `0` and `G z - z.fst` is `1/2`-Lipschitz on the ball of radius `R`, then
`G` is positive exactly above the graph of a `1`-Lipschitz function `γ`, in the ball of
radius `R / 2`. -/
theorem exists_lipschitz_graph_of_lipschitz_sub {G : ChartSpace n → ℝ} {R : ℝ} (hR : 0 < R)
    (hG0 : G 0 = 0)
    (hH : ∀ z₁ ∈ ball (0 : ChartSpace n) R, ∀ z₂ ∈ ball (0 : ChartSpace n) R,
      |(G z₁ - z₁.fst) - (G z₂ - z₂.fst)| ≤ 1 / 2 * ‖z₁ - z₂‖)
    (hGc : ContinuousOn G (ball (0 : ChartSpace n) R)) :
    ∃ γ : Ambient n → ℝ, LipschitzWith 1 γ ∧
      ∀ z : ChartSpace n, ‖z‖ < R / 2 → (0 < G z ↔ γ z.snd < z.fst) := by
  have hmem : ∀ (s : ℝ) (y : Ambient n), |s| ≤ R / 2 → ‖y‖ < R / 2 →
      chartPt s y ∈ ball (0 : ChartSpace n) R := fun s y hs hy => by
    rw [mem_ball_zero_iff]
    linarith [norm_chartPt_le s y]
  -- monotonicity along the first coordinate
  have key : ∀ (y : Ambient n) (s s' : ℝ), ‖y‖ < R / 2 → |s| ≤ R / 2 → |s'| ≤ R / 2 →
      s ≤ s' → (s' - s) / 2 ≤ G (chartPt s' y) - G (chartPt s y) := by
    intro y s s' hy hs hs' hss
    have h1 := hH _ (hmem s' y hs' hy) _ (hmem s y hs hy)
    have e1 : (chartPt s' y).fst = s' := rfl
    have e2 : (chartPt s y).fst = s := rfl
    rw [chartPt_sub, sub_self, e1, e2] at h1
    have h2 := norm_chartPt_le (n := n) (s' - s) 0
    rw [norm_zero, add_zero, abs_of_nonneg (sub_nonneg.2 hss)] at h2
    have h3 := (abs_le.1 h1).1
    linarith
  have hG0y : ∀ y : Ambient n, ‖y‖ < R / 2 → |G (chartPt 0 y)| ≤ ‖y‖ / 2 := by
    intro y hy
    have h1 := hH _ (hmem 0 y (by simp; positivity) hy) 0 (mem_ball_self hR)
    have h2 := norm_chartPt_le 0 y
    rw [sub_zero] at h1
    simp only [abs_zero, zero_add] at h2
    simp only [hG0] at h1
    have h3 : (0 : ChartSpace n).fst = 0 := rfl
    have h4 : (chartPt 0 y).fst = 0 := rfl
    rw [h3, h4] at h1
    simp only [sub_zero] at h1
    linarith
  have hzero : ∀ y : Ambient n, ∃ s : ℝ, ‖y‖ < R / 2 → |s| ≤ R / 2 ∧ G (chartPt s y) = 0 := by
    intro y
    by_cases hy : ‖y‖ < R / 2
    · have hcont : ContinuousOn (fun s : ℝ => G (chartPt s y)) (Icc (-(R / 2)) (R / 2)) := by
        refine hGc.comp (Continuous.continuousOn ?_) fun s hs => hmem s y ?_ hy
        · exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).symm.continuous.comp
            (continuous_id.prodMk continuous_const)
        · exact abs_le.2 ⟨hs.1, hs.2⟩
      have hup : 0 ≤ G (chartPt (R / 2) y) := by
        have := key y 0 (R / 2) hy (by simp; positivity) (by rw [abs_of_pos (by positivity)])
          (by positivity)
        have := (abs_le.1 (hG0y y hy)).1
        linarith
      have hlo : G (chartPt (-(R / 2)) y) ≤ 0 := by
        have := key y (-(R / 2)) 0 hy (by rw [abs_neg, abs_of_pos (by positivity)])
          (by simp; positivity) (by linarith)
        have := (abs_le.1 (hG0y y hy)).2
        linarith
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlo, hup⟩
      exact ⟨s, fun _ => ⟨abs_le.2 ⟨hs.1, hs.2⟩, hs0⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose γ₀ hγ₀ using hzero
  have hlip : LipschitzOnWith 1 γ₀ (ball (0 : Ambient n) (R / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    rw [mem_ball_zero_iff] at hy hy'
    obtain ⟨hs1, hz1⟩ := hγ₀ y hy
    obtain ⟨hs2, hz2⟩ := hγ₀ y' hy'
    have h1 := hH _ (hmem _ y hs1 hy) _ (hmem _ y' hs2 hy')
    rw [chartPt_sub, hz1, hz2] at h1
    have h2 := norm_chartPt_le (γ₀ y - γ₀ y') (y - y')
    have h3 : (chartPt (γ₀ y) y).fst = γ₀ y := rfl
    have h4 : (chartPt (γ₀ y') y').fst = γ₀ y' := rfl
    rw [h3, h4] at h1
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    have h5 : |(0 - γ₀ y) - (0 - γ₀ y')| = |γ₀ y - γ₀ y'| := by
      rw [← abs_neg]; congr 1; ring
    rw [h5] at h1
    linarith
  obtain ⟨γ, hγ, heq⟩ := hlip.extend_real
  refine ⟨γ, hγ, fun z hz => ?_⟩
  have hs : |z.fst| ≤ R / 2 := (abs_fst_le_norm z).trans hz.le
  have hy : ‖z.snd‖ < R / 2 := (norm_snd_le_norm z).trans_lt hz
  obtain ⟨hs0, hz0⟩ := hγ₀ z.snd hy
  have hγy : γ z.snd = γ₀ z.snd := (heq (mem_ball_zero_iff.2 hy)).symm
  rw [hγy]
  have hzz : z = chartPt z.fst z.snd := rfl
  constructor
  · intro hpos
    by_contra hle
    have := key z.snd z.fst (γ₀ z.snd) hy hs hs0 (not_lt.1 hle)
    rw [hz0, ← hzz] at this
    linarith
  · intro hlt
    have := key z.snd (γ₀ z.snd) z.fst hy hs0 hs hlt.le
    rw [hz0, ← hzz] at this
    linarith

end Graph

section Collar

variable {n : ℕ} {Ω : Set (Ambient (n + 1))} {δ : ℝ} {U : Set (Ambient (n + 1))}

/-- The function `w ↦ d (p + w) - ⟪ν, w⟫` is `1/2`-Lipschitz on a ball where `∇d` is within `1/2`
of `ν`. -/
theorem lipschitzOn_sub_inner (h : C2Collar Ω δ U) {p : Ambient (n + 1)} {R : ℝ}
    (hU : ∀ x ∈ ball p R, x ∈ U)
    (hν : ∀ x ∈ ball p R, ‖gradient (signedDist Ω) x - gradient (signedDist Ω) p‖ < 1 / 2)
    {w₁ w₂ : Ambient (n + 1)} (h₁ : w₁ ∈ ball (0 : Ambient (n + 1)) R)
    (h₂ : w₂ ∈ ball (0 : Ambient (n + 1)) R) :
    |(signedDist Ω (w₁ + p) - inner ℝ (gradient (signedDist Ω) p) w₁) -
      (signedDist Ω (w₂ + p) - inner ℝ (gradient (signedDist Ω) p) w₂)| ≤ 1 / 2 * ‖w₁ - w₂‖ := by
  set d := signedDist Ω with hd
  set ν := gradient d p with hν'
  have hmem : ∀ w ∈ ball (0 : Ambient (n + 1)) R, w + p ∈ ball p R := fun w hw => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact mem_ball_zero_iff.1 hw
  have hder : ∀ w ∈ ball (0 : Ambient (n + 1)) R,
      HasFDerivWithinAt (fun w => d (w + p) - inner ℝ ν w)
        (fderiv ℝ d (w + p) - innerSL ℝ ν) (ball (0 : Ambient (n + 1)) R) w := fun w hw => by
    have h1 : HasFDerivAt (fun w => d (w + p)) (fderiv ℝ d (w + p)) w := by
      exact (h.differentiableAt (hU _ (hmem w hw))).hasFDerivAt.comp w
        ((hasFDerivAt_id w).add_const p)
    exact (h1.sub (innerSL ℝ ν).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ w ∈ ball (0 : Ambient (n + 1)) R,
      ‖fderiv ℝ d (w + p) - innerSL ℝ ν‖ ≤ 1 / 2 := fun w hw => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have h1 := hν _ (hmem w hw)
    rw [sub_apply, fderiv_apply_eq_inner, innerSL_apply_apply,
      ← inner_sub_left]
    calc ‖inner ℝ (gradient d (w + p) - ν) v‖ ≤ ‖gradient d (w + p) - ν‖ * ‖v‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 / 2 * ‖v‖ := by gcongr
  have := (convex_ball (0 : Ambient (n + 1)) R).norm_image_sub_le_of_norm_hasFDerivWithin_le hder
    hbound h₂ h₁
  rwa [Real.norm_eq_abs] at this

/-- **A `C²` collar gives Lipschitz boundary charts.**  If `signedDist Ω` is `C²` on a nbhd of the
frontier, then `Ω` has a Lipschitz boundary: near each frontier point `p`, in the frame whose first
axis is the inward unit normal `∇d p`, `Ω` lies above the graph of a `1`-Lipschitz function. -/
theorem C2Collar.hasLipschitzBoundary (h : C2Collar Ω δ U) : HasLipschitzBoundary Ω := by
  intro p hp
  set d := signedDist Ω with hd
  have hpU : p ∈ U := h.collar_subset (h.abs_signedDist_frontier hp)
  have hd0 : d p = 0 := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hp
  set ν := gradient d p with hν'
  have hν : ‖ν‖ = 1 := h.norm_gradient_frontier hp
  have hgc : ContinuousAt (gradient d) p :=
    (contDiffOn_gradient h.isOpen h.contDiffOn).continuousOn.continuousAt (h.isOpen.mem_nhds hpU)
  have hcont : ContinuousAt (fun x => ‖gradient d x - ν‖) p := (hgc.sub continuousAt_const).norm
  have hev : ∀ᶠ x in nhds p, x ∈ U ∧ ‖gradient d x - ν‖ < 1 / 2 :=
    Filter.Eventually.and (h.isOpen.mem_nhds hpU) (hcont.eventually_lt continuousAt_const (by simp [ν]))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- a linear isometry sending `ν` to the first axis
  set e0 : Ambient (n + 1) := EuclideanSpace.single 0 (1 : ℝ) with he0'
  have he0 : ‖e0‖ = 1 := by simp [e0]
  set ρ : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1) := Submodule.reflection (ℝ ∙ (ν - e0))ᗮ with hρd
  have hρ : ρ ν = e0 := Submodule.reflection_sub (by rw [hν, he0])
  set L : Ambient (n + 1) ≃ₗᵢ[ℝ] ChartSpace n := ρ.trans (splitFirst n) with hLd
  have hLν : L ν = chartPt 1 0 := by
    simp only [hLd, LinearIsometryEquiv.trans_apply, hρ, splitFirst_apply]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp [e0]
    · ext i
      simp [e0]
  have hfst : ∀ w : ChartSpace n, w.fst = inner ℝ ν (L.symm w) := fun w => by
    rw [← L.inner_map_map, L.apply_symm_apply, hLν]
    simp
  set M : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n :=
    (AffineIsometryEquiv.constVAdd ℝ (Ambient (n + 1)) (-p)).trans
      L.toAffineIsometryEquiv with hMd
  have hM : ∀ x, M x = L (x - p) := fun x => by simp [hMd, neg_add_eq_sub]
  have hMsymm : ∀ z, M.symm z = L.symm z + p := fun z => by
    rw [AffineIsometryEquiv.symm_apply_eq, hM]
    simp
  have hMp : M p = 0 := by rw [hM]; simp
  have hlip : ∀ z₁ ∈ ball (0 : ChartSpace n) R, ∀ z₂ ∈ ball (0 : ChartSpace n) R,
      |(d (M.symm z₁) - z₁.fst) - (d (M.symm z₂) - z₂.fst)| ≤ 1 / 2 * ‖z₁ - z₂‖ := by
    intro z₁ h₁ z₂ h₂
    have := lipschitzOn_sub_inner h (p := p) (R := R) (fun x hx => (hball x hx).1)
      (fun x hx => (hball x hx).2) (w₁ := L.symm z₁) (w₂ := L.symm z₂)
      (by rwa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, ← mem_ball_zero_iff])
      (by rwa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, ← mem_ball_zero_iff])
    rw [← map_sub, LinearIsometryEquiv.norm_map] at this
    rw [hMsymm, hMsymm, hfst z₁, hfst z₂]
    exact this
  have hGc : ContinuousOn (fun z => d (M.symm z)) (ball (0 : ChartSpace n) R) :=
    ((signedDist_lipschitz Ω).continuous.comp M.symm.continuous).continuousOn
  have hG0 : d (M.symm 0) = 0 := by rw [hMsymm]; simpa using hd0
  obtain ⟨γ, hγ, hγG⟩ := exists_lipschitz_graph_of_lipschitz_sub (G := fun z => d (M.symm z))
    hR hG0 hlip hGc
  refine ⟨⟨M, γ, 1, R / 2, hγ, by positivity⟩, ?_⟩
  change M '' (Ω ∩ ball p (R / 2)) = graphRegion γ ∩ M '' ball p (R / 2)
  have hnorm : ∀ x, x ∈ ball p (R / 2) → ‖M x‖ < R / 2 := fun x hx => by
    have := M.dist_map x p
    rw [hMp, dist_zero_right] at this
    rw [this]
    exact hx
  ext z
  constructor
  · rintro ⟨x, ⟨hxΩ, hxb⟩, rfl⟩
    refine ⟨?_, ⟨x, hxb, rfl⟩⟩
    show γ (M x).snd < (M x).fst
    rw [← hγG _ (hnorm x hxb)]
    simp only [AffineIsometryEquiv.symm_apply_apply]
    exact (signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).2 hxΩ
  · rintro ⟨hz, x, hxb, rfl⟩
    refine ⟨x, ⟨?_, hxb⟩, rfl⟩
    have := (hγG _ (hnorm x hxb)).2 hz
    simp only [AffineIsometryEquiv.symm_apply_apply] at this
    exact (signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).1 this

end Collar

end AnalysisBase.Domains
