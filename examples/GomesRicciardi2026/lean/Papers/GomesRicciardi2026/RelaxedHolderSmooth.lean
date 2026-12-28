/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityCompetitorAction
import PDEBase.HamiltonJacobi.BoxHolderTimeSmooth

/-!
# `lem:holder` for smooth subsolutions, as printed (interior estimate)

Record: `docs/proposals/GR-RELAX-2.md`. The paper's `lem:holder`
(`final_version.tex` 1676–1727): for a subsolution `-v_t + H(x,∇v) ≤ α` of the Hamilton–Jacobi
equation on `[ta,tb] × V₁`, `ta ≤ s < t ≤ tb`, and a set `V₀` at distance at least `δ` from the
boundary of `V₁`,
`v(s,x) ≤ v(t,x) + C (t-s)^κ (‖α‖_{L^{q'}} + 1)` for `x ∈ V₀`. This file proves it **for a smooth
(`C¹`) pair**, the case the paper treats before invoking a "standard approximation argument", by
following the paper: tent paths `x_σ(τ) = x + σ h(τ)`, `σ` in a ball of radius `δ₀ ~ δ/(tb-ta)^ϖ`
(the ball of the supremum norm of `ℝᴺ`, see below), the Young bound for the Lagrangian from the
growth of `H^*` (`Hstar_growth_bddAbove`), and the average over the ball.

## Reading of the statement (tacit hypotheses, made explicit)

* `v`, `α` smooth: `v` continuous on `[s,t] × V₁` and differentiable on `(s,t) × V₁`, `α`
  continuous (the paper: "`v, α ∈ 𝒞¹`"); the inequality holds pointwise on `(s,t) × V₁`.
* `V₁ ⊆ Ω` (the open box, where `H` is defined and has the growth of `item2`) and `V₁` measurable.
* The distance condition is `dist(V₀,∂V₁) ≥ δ` in the Euclidean norm: it is stated as
  "`|y - x| < δ ⟹ y ∈ V₁` for `x ∈ V₀`". The parameter ball is a ball of the supremum norm of
  `Point N` of radius `δ' = δ/(√N (tb-ta)^ϖ)`, which keeps the tent paths inside the Euclidean
  ball of radius `δ`; so `δ₀` of the paper is changed by the factor `1/√N` (the constant depends
  on `δ`, as the paper says).
* `α ∈ L^{q'}((s,t) × V₁)`, expressed with `eLpNorm`; its norm is the one of the statement (over the
  slab `(s,t) × V₁` instead of `[ta,tb] × V₁`, which is smaller).
* `r > N (q-1)` (`item7`).

## Main results

* `gradVec`, `apply_eq_dot`: the gradient vector of a linear functional on `Point N`;
* `young_lagrangian_bound`: `H(y,g) + g ⬝ ξ ≥ -K (|ξ|^{r'} + 1)` for `y ∈ Ω` (the Young bound
  for the Lagrangian `L(y,ξ) = H^*(y,-ξ)`), from `Hstar_growth_bddAbove`;
* `young_sup_of_young`: the Young bound in the supremum norm from the Euclidean one, on any set;
* `lem_holder_smooth'`: the lemma for a Hamiltonian that satisfies the Young bound on the set `V₁`
  (a hypothesis), with the explicit constant `holderConst` (`∃ C'`); it applies to the reflected
  Hamiltonian of `BoundaryHolderSmooth.lean`, which is not defined by the data on the enlarged box;
* `lem_holder_smooth`: the lemma as printed, the case `V₁ ⊆ Ω` of `lem_holder_smooth'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026

open scoped ENNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- The gradient vector `(p e_i)_i` of a linear functional on `Point N`. -/
def gradVec (p : Point N →L[ℝ] ℝ) : Point N := fun i => p (Pi.single i 1)

theorem apply_eq_dot (p : Point N →L[ℝ] ℝ) (ξ : Point N) : p ξ = gradVec p ⬝ ξ := by
  conv_lhs => rw [← Finset.univ_sum_single ξ]
  rw [map_sum]
  simp only [dotProduct, gradVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (ξ i) : Point N) = ξ i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem vnorm_neg (p : Point N) : vnorm (-p) = vnorm p := by
  unfold vnorm
  simp [dotProduct_neg, neg_dotProduct]

theorem vnorm_le_sqrt_mul_norm (ξ : Point N) : vnorm ξ ≤ Real.sqrt N * ‖ξ‖ := by
  have h := vnorm_le_of_abs_le (p := ξ) (B := ‖ξ‖) (norm_nonneg _)
    (fun i => by simpa using norm_le_pi_norm ξ i)
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- **The Young bound in the supremum norm** from the Euclidean one (as in
`young_lagrangian_bound_sup`), on any set `S`. -/
theorem young_sup_of_young {H : Point N → Point N → ℝ} {S : Set (Point N)} {r : ℝ} (hr : 1 < r)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ y ∈ S, ∀ g ξ : Point N,
      -(K * (vnorm ξ ^ conjExp r + 1)) ≤ H y g + g ⬝ ξ) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ S, ∀ (p : Point N →L[ℝ] ℝ) (ξ : Point N),
      -(K * (‖ξ‖ ^ conjExp r + 1)) ≤ H y (gradVec p) + p ξ := by
  obtain ⟨K, hK, hKb⟩ := h
  have hρ : 0 ≤ conjExp r := (conjExp_pos hr).le
  refine ⟨K * (Real.sqrt N ^ conjExp r + 1), by positivity, fun y hy p ξ => ?_⟩
  have h1 := hKb y hy (gradVec p) ξ
  rw [← apply_eq_dot] at h1
  have h2 : vnorm ξ ^ conjExp r ≤ Real.sqrt N ^ conjExp r * ‖ξ‖ ^ conjExp r := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (by unfold vnorm; positivity) (vnorm_le_sqrt_mul_norm ξ) hρ
  have h3 : 0 ≤ Real.sqrt N ^ conjExp r := by positivity
  have h4 : 0 ≤ ‖ξ‖ ^ conjExp r := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 hK.le
  nlinarith [mul_nonneg hK.le h3, mul_nonneg hK.le h4, mul_nonneg (mul_nonneg hK.le h3) h4]

/-- **The Young bound for the Lagrangian** (`L(y,ξ) = H^*(y,-ξ) ≤ K (|ξ|^{r'} + 1)`), in the form of
the Fenchel–Young inequality used along the tent paths: for `y ∈ Ω`,
`-K (|ξ|^{r'} + 1) ≤ H(y,g) + g ⬝ ξ` for every `g` and `ξ`, with `r' = r/(r-1)`. -/
theorem young_lagrangian_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ boxOpen a b, ∀ g ξ : Point N,
      -(K * (vnorm ξ ^ conjExp r + 1)) ≤ H y g + g ⬝ ξ := by
  obtain ⟨K, hK, hKb⟩ := Hstar_growth_bddAbove hp
  refine ⟨K, hK, fun y hy g ξ => ?_⟩
  obtain ⟨hbdd, -, hup⟩ := hKb y hy (-ξ)
  have h1 : g ⬝ (-ξ) - H y g ≤ Hstar H y (-ξ) := le_ciSup hbdd g
  rw [vnorm_neg] at hup
  rw [dotProduct_neg] at h1
  linarith

/-- The same in the supremum norm of `Point N` and for linear functionals, with the constant
`K (N^{r'/2} + 1)`. -/
theorem young_lagrangian_bound_sup (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ boxOpen a b, ∀ (p : Point N →L[ℝ] ℝ) (ξ : Point N),
      -(K * (‖ξ‖ ^ conjExp r + 1)) ≤ H y (gradVec p) + p ξ :=
  young_sup_of_young hp.r_gt (S := boxOpen a b) (young_lagrangian_bound hp)

/-- The iterated integral of `|α|^P` over the slab is the integral over the product. -/
theorem lintegral_slab_eq {α : SpaceTime N → ℝ} (hα : Continuous α) (P : ℝ) (s t : ℝ)
    (V : Set (Point N)) :
    ∫⁻ τ in Ioo s t, ∫⁻ y in V, ENNReal.ofReal |α (τ, y)| ^ P ∂volume ∂volume =
      ∫⁻ z in Ioo s t ×ˢ V, ENNReal.ofReal |α z| ^ P ∂(volume : Measure (SpaceTime N)) := by
  have hm : Measurable fun z : SpaceTime N => ENNReal.ofReal |α z| ^ P :=
    (ENNReal.measurable_ofReal.comp hα.abs.measurable).pow_const _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (lintegral_prod _ hm.aemeasurable).symm

/-- The `L^{P}` norm of `α` on the slab, as the `1/P` power of the integral of `|α|^P`. -/
theorem eLpNorm_slab_eq {α : SpaceTime N → ℝ} (hα : Continuous α) {P : ℝ} (hP : 0 < P)
    (μ : Measure (SpaceTime N)) :
    eLpNorm α (ENNReal.ofReal P) μ = (∫⁻ z, ENNReal.ofReal |α z| ^ P ∂μ) ^ (1 / P) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hP) ENNReal.ofReal_ne_top
      hα.aestronglyMeasurable, ENNReal.toReal_ofReal hP.le]
  simp only [Real.enorm_eq_ofReal_abs]

/-- **`lem:holder` for smooth subsolutions with the Young bound as a hypothesis** (the statement
of `lem_holder_smooth` for a Hamiltonian that is only known to satisfy the Young bound on the set
`V₁`, with constant `K`, instead of `V₁ ⊆ Ω` and `Hypothesis a b ...`). -/
theorem lem_holder_smooth' {H : Point N → Point N → ℝ} {q r K : ℝ} (hq : 1 < q) (hr : 1 < r)
    (hN : 0 < N) (hK : 0 < K) (h7 : (N : ℝ) * (q - 1) < r) {δ T0 : ℝ} (hδ : 0 < δ) (hT0 : 0 < T0) :
    ∃ C' : ℝ, ∀ {V0 V1 : Set (Point N)}, MeasurableSet V1 →
      (∀ y ∈ V1, ∀ (p : Point N →L[ℝ] ℝ) (ξ : Point N),
        -(K * (‖ξ‖ ^ conjExp r + 1)) ≤ H y (gradVec p) + p ξ) →
      (∀ x ∈ V0, ∀ y, vnorm (y - x) < δ → y ∈ V1) →
      ∀ {ta tb s t : ℝ}, tb - ta = T0 → ta ≤ s → s < t → t ≤ tb →
      ∀ {v α : SpaceTime N → ℝ}, ContinuousOn v (Icc s t ×ˢ V1) →
      (∀ z ∈ Ioo s t ×ˢ V1, DifferentiableAt ℝ v z) →
      (∀ z ∈ Ioo s t ×ˢ V1, -(fderiv ℝ v z (1, 0)) +
        H z.2 (fun i => fderiv ℝ v z (0, Pi.single i 1)) ≤ α z) →
      Continuous α →
      MemLp α (ENNReal.ofReal (conjExp q)) (volume.restrict (Ioo s t ×ˢ V1)) →
      ∀ {x : Point N}, x ∈ V0 →
        v (s, x) ≤ v (t, x) + C' * (t - s) ^ holderKappa N q r *
          ((eLpNorm α (ENNReal.ofReal (conjExp q))
            (volume.restrict (Ioo s t ×ˢ V1))).toReal + 1) := by
  set ϖ := PDEBase.HamiltonJacobi.holderVarpi N q r with hϖ
  have hϖpos : 0 < ϖ := div_pos (by linarith) (PDEBase.HamiltonJacobi.holderDenom_pos hq hr)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hT0ϖ : 0 < T0 ^ ϖ := Real.rpow_pos_of_pos hT0 _
  set δ' : ℝ := δ / (Real.sqrt N * T0 ^ ϖ) with hδ'
  have hδ'pos : 0 < δ' := div_pos hδ (mul_pos hsN hT0ϖ)
  refine ⟨PDEBase.HamiltonJacobi.holderConst N q r K δ'
    ((volume (Metric.ball (0 : Point N) δ')).toReal) T0, ?_⟩
  intro V0 V1 hV1m hFY0 hdist ta tb s t hT0' hta hst htb v α hvc hvd hHJ hα hαL x hx
  have hconj : conjExp q = q / (q - 1) := rfl
  have hq1 : 0 < q - 1 := by linarith
  have hP : 0 < conjExp q := conjExp_pos hq
  have hfin : volume (Metric.ball (0 : Point N) δ') ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < volume (Metric.ball (0 : Point N) δ') :=
    Metric.measure_ball_pos volume 0 hδ'pos
  have hfr : Module.finrank ℝ (Point N) = N := by simp
  -- finiteness of the norm of `α`
  have hLn : ∫⁻ z in Ioo s t ×ˢ V1, ENNReal.ofReal |α z| ^ conjExp q
      ∂(volume : Measure (SpaceTime N)) ≠ ⊤ := by
    have h := hαL.eLpNorm_lt_top
    rw [eLpNorm_slab_eq hα hP] at h
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h
    exact lt_irrefl _ h
  have hJeq : ∫⁻ τ in Ioo s t, ∫⁻ y in V1, ENNReal.ofReal |α (τ, y)| ^ (q / (q - 1)) ∂volume
      ∂volume = ∫⁻ z in Ioo s t ×ˢ V1, ENNReal.ofReal |α z| ^ conjExp q
        ∂(volume : Measure (SpaceTime N)) := lintegral_slab_eq hα (conjExp q) s t V1
  -- the tent paths stay in `V₁`
  have hpath : ∀ σ ∈ Metric.ball (0 : Point N) δ', ∀ τ ∈ Icc s t,
      PDEBase.HamiltonJacobi.tentPath ϖ s t x σ τ ∈ V1 := by
    intro σ hσ τ hτ
    apply hdist x hx
    have hσn : ‖σ‖ < δ' := mem_ball_zero_iff.1 hσ
    have h1 : PDEBase.HamiltonJacobi.tentPath ϖ s t x σ τ - x =
        PDEBase.HamiltonJacobi.tentH ϖ s t τ • σ := by
      simp [PDEBase.HamiltonJacobi.tentPath]
    rw [h1]
    have h2 := vnorm_le_sqrt_mul_norm (PDEBase.HamiltonJacobi.tentH ϖ s t τ • σ)
    have h0 := PDEBase.HamiltonJacobi.tentH_nonneg (ϖ := ϖ) hτ
    have h3 : ‖PDEBase.HamiltonJacobi.tentH ϖ s t τ • σ‖ =
        PDEBase.HamiltonJacobi.tentH ϖ s t τ * ‖σ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    have h4 : PDEBase.HamiltonJacobi.tentH ϖ s t τ ≤ T0 ^ ϖ :=
      (PDEBase.HamiltonJacobi.tentH_le hϖpos hτ).trans
        (Real.rpow_le_rpow (by linarith [hτ.1, hτ.2]) (by linarith) hϖpos.le)
    calc vnorm (PDEBase.HamiltonJacobi.tentH ϖ s t τ • σ)
        ≤ Real.sqrt N * ‖PDEBase.HamiltonJacobi.tentH ϖ s t τ • σ‖ := h2
      _ = Real.sqrt N * (PDEBase.HamiltonJacobi.tentH ϖ s t τ * ‖σ‖) := by rw [h3]
      _ ≤ Real.sqrt N * (T0 ^ ϖ * ‖σ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (norm_nonneg σ)) hsN.le
      _ < Real.sqrt N * (T0 ^ ϖ * δ') :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hσn hT0ϖ) hsN
      _ = δ := by
          have h5 := hsN.ne'
          have h6 := hT0ϖ.ne'
          rw [hδ']; field_simp
  have key := PDEBase.HamiltonJacobi.holder_time_smooth (E := Point N) volume
    (H := fun y p => H y (gradVec p)) (K := K) (R := δ') (T := T0) (q := q) (r := r) hq hr
    (by rw [hfr]; exact h7) hK.le hδ'pos.le (S := Metric.ball (0 : Point N) δ') (V := V1)
    hFY0 measurableSet_ball hV1m hpos hfin
    (fun σ hσ => (mem_ball_zero_iff.1 hσ).le) hst (by linarith) (x := x)
    (by rw [hfr]; exact hpath) hvc hvd
    (fun z hz => hHJ z hz) hα (by rw [hJeq]; exact hLn)
  rw [hfr] at key
  rw [hJeq] at key
  have hA : (∫⁻ z in Ioo s t ×ˢ V1, ENNReal.ofReal |α z| ^ conjExp q
      ∂(volume : Measure (SpaceTime N))).toReal ^ ((q - 1) / q) =
      (eLpNorm α (ENNReal.ofReal (conjExp q)) (volume.restrict (Ioo s t ×ˢ V1))).toReal := by
    rw [eLpNorm_slab_eq hα hP, ENNReal.toReal_rpow, hconj, one_div_div]
  rw [hA] at key
  exact key

/-- **`lem:holder` for smooth subsolutions, as printed (interior estimate).** For a pair `(v,α)`
with `v` continuous on `[s,t] × V₁` and differentiable on `(s,t) × V₁`, `α` continuous with
`α ∈ L^{q'}((s,t) × V₁)`, satisfying `-v_t + H(x,∇v) ≤ α` pointwise on `(s,t) × V₁ ⊆ (s,t) × Ω`,
and a set `V₀` with `|y - x| < δ ⟹ y ∈ V₁` for `x ∈ V₀`: for `ta ≤ s < t ≤ tb`, `tb - ta = T₀`,
`v(s,x) ≤ v(t,x) + C (t-s)^κ (‖α‖_{L^{q'}} + 1)` for `x ∈ V₀`, with `κ` the paper's exponent and
`C` depending only on `N, q, r`, the constant of the Young bound, `δ` and `T₀`. -/
theorem lem_holder_smooth (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (h7 : (N : ℝ) * (q - 1) < r) {δ T0 : ℝ} (hδ : 0 < δ) (hT0 : 0 < T0) :
    ∃ C' : ℝ, ∀ {V0 V1 : Set (Point N)}, V1 ⊆ boxOpen a b → MeasurableSet V1 →
      (∀ x ∈ V0, ∀ y, vnorm (y - x) < δ → y ∈ V1) →
      ∀ {ta tb s t : ℝ}, tb - ta = T0 → ta ≤ s → s < t → t ≤ tb →
      ∀ {v α : SpaceTime N → ℝ}, ContinuousOn v (Icc s t ×ˢ V1) →
      (∀ z ∈ Ioo s t ×ˢ V1, DifferentiableAt ℝ v z) →
      (∀ z ∈ Ioo s t ×ˢ V1, -(fderiv ℝ v z (1, 0)) +
        H z.2 (fun i => fderiv ℝ v z (0, Pi.single i 1)) ≤ α z) →
      Continuous α →
      MemLp α (ENNReal.ofReal (conjExp q)) (volume.restrict (Ioo s t ×ˢ V1)) →
      ∀ {x : Point N}, x ∈ V0 →
        v (s, x) ≤ v (t, x) + C' * (t - s) ^ holderKappa N q r *
          ((eLpNorm α (ENNReal.ofReal (conjExp q))
            (volume.restrict (Ioo s t ×ˢ V1))).toReal + 1) := by
  obtain ⟨K, hK, hFY0⟩ := young_lagrangian_bound_sup hp
  obtain ⟨C', hC'⟩ := lem_holder_smooth' (H := H) hp.q_gt hp.r_gt hp.dim_pos hK h7 hδ hT0
  refine ⟨C', fun {V0 V1} hV1 hV1m hdist {ta tb s t} hT0' hta hst htb {v α} hvc hvd hHJ hα hαL
    {x} hx => ?_⟩
  exact hC' hV1m (fun y hy p ξ => hFY0 y (hV1 hy) p ξ) hdist hT0' hta hst htb hvc hvd hHJ hα hαL hx

end GomesRicciardiChallenge

end
