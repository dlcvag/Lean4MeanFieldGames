import LpSpaces.LpDuality

/-!
# Constructing the L¹ Representer via Radon–Nikodym

This module discharges the hypothetical `L¹` representer hypothesis
that `LpDualityRN.exists_representer_norm_eq_of_two_le_p_given_L1`
takes as input. Concretely, given a continuous linear functional
`φ : L^p(Ω) →L[ℝ] ℝ` with `1 < p < ∞` on a finite-measure
`Ω ⊆ ℝ^d`, we construct `g ∈ L¹(Ω)` such that
`φ(h) = ∫ h · g` for every `h ∈ L^p(Ω)`.

## Strategy

1. Define the set function `phiSet A := φ(indicatorConstLp p hA … 1)`
   for measurable `A`.
2. Verify the four `VectorMeasure` axioms (empty, non-measurable,
   σ-additivity) to obtain a `SignedMeasure E`. The σ-additivity is
   the load-bearing step: it rests on absolute summability of
   `(φ(𝟙_{A_i}))_i` (proved via the sign trick) plus convergence
   of partial sums (via `tendsto_indicatorConstLp_set` +
   `φ.continuous`).
3. The signed measure is absolutely continuous with respect to
   `volume.restrict Ω` (immediate: `μ(A) = 0 ⟹ 𝟙_A = 0` in `L^p`).
4. Apply `SignedMeasure.withDensityᵥ_rnDeriv_eq` to extract a
   density `g := s.rnDeriv μ ∈ L¹(Ω)` representing `φ` on indicators.
5. Bridge to `c · 𝟙_A` via scalar multiplication.
6. Extend to all `h ∈ L^p(Ω)` via `Lp.induction` (with a
   bounded-truncation closure argument, since `h ↦ ∫ h · g` is not
   continuous on `L^p` for general `g ∈ L¹`).

The deliverable, `exists_L1_representer`, exactly matches the
`hrepr` hypothesis of `LpDualityRN.exists_representer_norm_eq_of_two_le_p_given_L1`
(modulo a trivial `g · h` ↔ `h · g` reorder), so Parts A and B
combine into the full finite-measure Riesz theorem for
`1 < p < ∞`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal Topology symmDiff

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace LpDualityRNConstruction

/-! ## Section 1 — The set function `phiSet`

`phiSet φ A` evaluates `φ` on the indicator-of-`A`-with-value-1 element
of `L^p(Ω)` when `A` is measurable, and is zero otherwise. Since `Ω`
has finite measure and we work with `volume.restrict Ω`, every
measurable subset of the universe automatically has finite measure
under the restriction, so the `μ s ≠ ∞` hypothesis to
`indicatorConstLp` is discharged automatically.
-/

/-- The set function `A ↦ φ(𝟙_A · 1)` extended by zero on non-measurable
sets. -/
noncomputable def phiSet {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) (A : Set E) : ℝ := by
  classical
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  exact if h : MeasurableSet A then
    φ (indicatorConstLp p h (measure_ne_top _ _) (1 : ℝ))
  else 0

/-- On measurable `A`, `phiSet` is exactly `φ` of the indicator. -/
theorem phiSet_apply_measurable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    {A : Set E} (hA : MeasurableSet A) :
    phiSet (d := d) hΩ φ A =
      letI : IsFiniteMeasure (volume.restrict Ω) := by
        rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
      φ (indicatorConstLp p hA (measure_ne_top _ _) (1 : ℝ)) := by
  classical
  unfold phiSet
  exact dif_pos hA

/-- On non-measurable `A`, `phiSet` is zero. -/
theorem phiSet_apply_not_measurable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    {A : Set E} (hA : ¬ MeasurableSet A) :
    phiSet (d := d) hΩ φ A = 0 := by
  classical
  unfold phiSet
  exact dif_neg hA

/-- The empty set is sent to zero. -/
theorem phiSet_empty {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    phiSet (d := d) hΩ φ ∅ = 0 := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  rw [phiSet_apply_measurable hΩ φ MeasurableSet.empty]
  -- `indicatorConstLp p MeasurableSet.empty _ 1 = 0`, then `φ 0 = 0`.
  rw [show indicatorConstLp p MeasurableSet.empty (measure_ne_top _ _) (1 : ℝ) = 0 from
        indicatorConstLp_empty]
  exact map_zero φ

/-! ## Section 2 — σ-additivity of `phiSet`

The load-bearing piece: for any countable disjoint family of measurable
sets `(A_n)`, the values `phiSet A_n` form a `HasSum` family with
limit `phiSet (⋃ A_n)`.

The argument has two parts:

* **Convergence of partial sums.** The partial union
  `S_n := ⋃_{i<n} A_i` has `(volume.restrict Ω) (S_n) → (volume.restrict Ω) (⋃ A_i)`,
  hence `μ(S_n ∆ (⋃ A_i)) → 0`, hence
  `indicatorConstLp p (S_n) … 1 → indicatorConstLp p (⋃ A_i) … 1`
  in the `L^p`-norm topology (`tendsto_indicatorConstLp_set`).
  Applying the continuous `φ` converts this to convergence of partial
  sums of `phiSet (A_i)` to `phiSet (⋃ A_i)`.

* **Absolute summability** (sign trick). For any `N`, set
  `f_N := ∑_{i<N} sign(phiSet (A_i)) · 𝟙_{A_i}`. Then `f_N` is
  bounded by `1` on `⋃_{i<N} A_i` and zero outside, so
  `‖f_N‖_p ≤ μ(⋃_i A_i)^{1/p} < ∞`. By linearity of `φ`,
  `φ(f_N) = ∑_{i<N} |phiSet (A_i)|`. The bound
  `|φ(f_N)| ≤ ‖φ‖ · ‖f_N‖_p` then gives uniform absolute summability.

Combining the two via `hasSum_iff_tendsto_nat_of_summable_norm`
yields `HasSum`.
-/

/-- `phiSet` is finitely additive on disjoint measurable sets. -/
theorem phiSet_disjoint_union {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    phiSet (d := d) hΩ φ (A ∪ B) =
      phiSet (d := d) hΩ φ A + phiSet (d := d) hΩ φ B := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  rw [phiSet_apply_measurable hΩ φ (hA.union hB),
      phiSet_apply_measurable hΩ φ hA,
      phiSet_apply_measurable hΩ φ hB]
  rw [show indicatorConstLp p (hA.union hB) (measure_ne_top _ _) (1 : ℝ)
        = indicatorConstLp p hA (measure_ne_top _ _) (1 : ℝ)
          + indicatorConstLp p hB (measure_ne_top _ _) (1 : ℝ) from
        indicatorConstLp_disjoint_union hA hB (measure_ne_top _ _)
          (measure_ne_top _ _) hAB (1 : ℝ)]
  exact map_add φ _ _

/-- Finite additivity over `Finset.range n` of disjoint measurable sets. -/
theorem phiSet_finset_sum_range {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) (n : ℕ) :
    ∑ i ∈ Finset.range n, phiSet (d := d) hΩ φ (A i) =
      phiSet (d := d) hΩ φ (⋃ i ∈ Finset.range n, A i) := by
  induction n with
  | zero =>
    simp [phiSet_empty hp_ne_top hΩ φ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h_set_eq : (⋃ i ∈ Finset.range (n + 1), A i) =
        (⋃ i ∈ Finset.range n, A i) ∪ A n := by
      ext x
      simp only [mem_iUnion, Finset.mem_range, mem_union]
      constructor
      · rintro ⟨i, hi, hxi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inl ⟨i, hlt, hxi⟩
        · exact Or.inr (heq ▸ hxi)
      · rintro (⟨i, hi, hxi⟩ | hxn)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
        · exact ⟨n, Nat.lt_succ_self n, hxn⟩
    have h_disj : Disjoint (⋃ i ∈ Finset.range n, A i) (A n) := by
      rw [Set.disjoint_iUnion_left]
      intro i
      rw [Set.disjoint_iUnion_left]
      intro hi
      exact hAd (Finset.mem_range.mp hi).ne
    have h_meas : MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
      MeasurableSet.biUnion (Finset.range n).countable_toSet (fun i _ => hA i)
    have h_split := phiSet_disjoint_union hp_ne_top hΩ φ h_meas (hA n) h_disj
    rw [h_set_eq, h_split]

/-- The partial unions `⋃_{i<n} A i` form a monotone family. -/
private theorem partial_iUnion_monotone (A : ℕ → Set E) :
    Monotone (fun n => ⋃ i ∈ Finset.range n, A i) := by
  intro n m hnm
  intro x hx
  simp only [mem_iUnion, Finset.mem_range] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, lt_of_lt_of_le hi hnm, hxi⟩

/-- `μ((⋃_{i<n} A i) ∆ (⋃_i A i)) → 0` for disjoint measurable A on a
finite measure space. -/
private theorem measure_symmDiff_partial_iUnion_tendsto
    {μ : Measure E} [IsFiniteMeasure μ]
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun n => μ ((⋃ i ∈ Finset.range n, A i) ∆ (⋃ i, A i)))
      atTop (𝓝 0) := by
  -- `S_n ⊆ ⋃ A`, so `S_n ∆ (⋃ A) = (⋃ A) \ S_n`. By continuity from below,
  -- `μ(S_n) → μ(⋃ A)`, so the difference tends to zero (finite measure).
  have h_subset : ∀ n, (⋃ i ∈ Finset.range n, A i) ⊆ ⋃ i, A i := by
    intro n x hx
    simp only [mem_iUnion, Finset.mem_range] at hx
    obtain ⟨i, _, hxi⟩ := hx
    exact mem_iUnion.mpr ⟨i, hxi⟩
  have h_eq : ∀ n, μ ((⋃ i ∈ Finset.range n, A i) ∆ (⋃ i, A i))
      = μ (⋃ i, A i) - μ (⋃ i ∈ Finset.range n, A i) := by
    intro n
    rw [Set.symmDiff_def]
    rw [Set.diff_eq_empty.mpr (h_subset n)]
    simp only [empty_union]
    -- μ((⋃ A) \ S_n) = μ(⋃ A) - μ(S_n) since S_n ⊆ ⋃ A and finite.
    have hSn : MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
      MeasurableSet.biUnion (Finset.range n).countable_toSet (fun i _ => hA i)
    rw [measure_diff (h_subset n) hSn.nullMeasurableSet (measure_ne_top _ _)]
  rw [show (fun n => μ ((⋃ i ∈ Finset.range n, A i) ∆ (⋃ i, A i)))
        = (fun n => μ (⋃ i, A i) - μ (⋃ i ∈ Finset.range n, A i)) from
        funext h_eq]
  have h_tendsto_partial :
      Tendsto (fun n => μ (⋃ i ∈ Finset.range n, A i)) atTop
        (𝓝 (μ (⋃ n, ⋃ i ∈ Finset.range n, A i))) :=
    tendsto_measure_iUnion_atTop (partial_iUnion_monotone A)
  have h_iUnion_eq : (⋃ n, ⋃ i ∈ Finset.range n, A i) = ⋃ i, A i := by
    ext x
    simp only [mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨n, i, _, hxi⟩
      exact ⟨i, hxi⟩
    · rintro ⟨i, hxi⟩
      exact ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩
  rw [h_iUnion_eq] at h_tendsto_partial
  -- μ(⋃ A) - μ(S_n) → μ(⋃ A) - μ(⋃ A) = 0 in ℝ≥0∞.
  have h_finite : μ (⋃ i, A i) ≠ ∞ := measure_ne_top _ _
  have h_sub_tendsto :
      Tendsto (fun n => μ (⋃ i, A i) - μ (⋃ i ∈ Finset.range n, A i)) atTop
        (𝓝 (μ (⋃ i, A i) - μ (⋃ i, A i))) := by
    apply ENNReal.Tendsto.sub tendsto_const_nhds h_tendsto_partial
    exact Or.inr h_finite
  rw [tsub_self] at h_sub_tendsto
  exact h_sub_tendsto

/-- Partial-union indicators tend to the full-union indicator in `L^p`. -/
private theorem indicatorConstLp_partial_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i)) :
    haveI : IsFiniteMeasure (volume.restrict Ω) := by
      rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
    Tendsto (fun n =>
      indicatorConstLp (μ := volume.restrict Ω) p
        (MeasurableSet.biUnion (Finset.range n).countable_toSet (fun i _ => hA i))
        (measure_ne_top _ _) (1 : ℝ))
      atTop
      (𝓝 (indicatorConstLp (μ := volume.restrict Ω) p
        (MeasurableSet.iUnion hA) (measure_ne_top _ _) (1 : ℝ))) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  apply tendsto_indicatorConstLp_set hp_ne_top
  exact measure_symmDiff_partial_iUnion_tendsto A hA

/-- The underlying function of a finite sum in `Lp` is a.e. the pointwise
finite sum. -/
private theorem Lp_coeFn_finset_sum
    {α G : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup G] {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) (f : ι → Lp G p μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h_zero : ⇑(0 : Lp G p μ) =ᵐ[μ] (0 : α → G) := Lp.coeFn_zero G p μ
    filter_upwards [h_zero] with x hx
    rw [hx]; rfl
  | insert a s hns ih =>
    rw [Finset.sum_insert hns]
    have h_add := Lp.coeFn_add (f a) (∑ i ∈ s, f i)
    filter_upwards [h_add, ih] with x hx hx_ih
    rw [hx, Pi.add_apply, hx_ih, Finset.sum_insert hns]

/-- **Partial sums of `phiSet` converge to `phiSet (⋃ A)`.** -/
private theorem phiSet_partial_sum_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, phiSet (d := d) hΩ φ (A i))
      atTop (𝓝 (phiSet (d := d) hΩ φ (⋃ i, A i))) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- Rewrite each partial sum as `phiSet (⋃_{i<n} A_i)`.
  have h_sum_eq : ∀ n, ∑ i ∈ Finset.range n, phiSet (d := d) hΩ φ (A i) =
      phiSet (d := d) hΩ φ (⋃ i ∈ Finset.range n, A i) :=
    fun n => phiSet_finset_sum_range hp_ne_top hΩ φ A hA hAd n
  rw [show (fun n => ∑ i ∈ Finset.range n, phiSet (d := d) hΩ φ (A i)) =
      (fun n => phiSet (d := d) hΩ φ (⋃ i ∈ Finset.range n, A i)) from funext h_sum_eq]
  -- Each value is `φ (indicatorConstLp p ...)`; convergence follows from
  -- `tendsto_indicatorConstLp_set` + continuity of `φ`.
  have h_partial_meas : ∀ n,
      MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
    fun n => MeasurableSet.biUnion (Finset.range n).countable_toSet (fun i _ => hA i)
  have h_iU_meas : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have h_eq_partial : ∀ n,
      phiSet (d := d) hΩ φ (⋃ i ∈ Finset.range n, A i) =
        φ (indicatorConstLp (μ := volume.restrict Ω) p (h_partial_meas n)
            (measure_ne_top _ _) (1 : ℝ)) := fun n =>
    phiSet_apply_measurable hΩ φ (h_partial_meas n)
  have h_eq_full :
      phiSet (d := d) hΩ φ (⋃ i, A i) =
        φ (indicatorConstLp (μ := volume.restrict Ω) p h_iU_meas
            (measure_ne_top _ _) (1 : ℝ)) :=
    phiSet_apply_measurable hΩ φ h_iU_meas
  rw [show (fun n => phiSet (d := d) hΩ φ (⋃ i ∈ Finset.range n, A i)) =
      (fun n => φ (indicatorConstLp (μ := volume.restrict Ω) p (h_partial_meas n)
                  (measure_ne_top _ _) (1 : ℝ))) from funext h_eq_partial]
  rw [h_eq_full]
  exact (φ.continuous.tendsto _).comp
    (indicatorConstLp_partial_tendsto hp_ne_top hΩ A hA)

/-! ### Sign trick — absolute summability of `(phiSet ∘ A)`

For each `N`, build a single `L^p` element bounded by `1` whose
`φ`-image equals `∑_{i<N} |phiSet (A_i)|`. The bound
`|φ(f_N)| ≤ ‖φ‖ · ‖f_N‖_p ≤ ‖φ‖ · μ(⋃ A_i)^{1/p}` then gives
uniform absolute summability.
-/

/-- The sign-weighted partial indicator function as an `L^p` element.
For each `i < N`, weight the indicator of `A_i` by `sign(phiSet (A_i))`. -/
private noncomputable def signedPartialIndicator
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i)) (N : ℕ) :
    LpOn (d := d) p Ω :=
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  ∑ i ∈ Finset.range N,
    (Real.sign (phiSet (d := d) hΩ φ (A i))) •
      indicatorConstLp (μ := volume.restrict Ω) p (hA i)
        (measure_ne_top _ _) (1 : ℝ)

/-- `Real.sign x * x = |x|` for any real `x`. -/
private theorem Real_sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · rw [Real.sign_zero]; simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- `φ` of the sign-weighted partial indicator equals the sum of absolute
values of `phiSet ∘ A`. -/
private theorem phi_signedPartialIndicator_eq_sum_abs
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i)) (N : ℕ) :
    φ (signedPartialIndicator (d := d) hΩ φ A hA N) =
      ∑ i ∈ Finset.range N, |phiSet (d := d) hΩ φ (A i)| := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  unfold signedPartialIndicator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [φ.map_smul]
  rw [show φ (indicatorConstLp (μ := volume.restrict Ω) p (hA i)
              (measure_ne_top _ _) (1 : ℝ))
        = phiSet (d := d) hΩ φ (A i) from
        (phiSet_apply_measurable hΩ φ (hA i)).symm]
  simp only [smul_eq_mul]
  exact Real_sign_mul_self _

/-- The signed partial indicator's underlying function is bounded by `1`
in absolute value, supported in `⋃ i, A i`. -/
private theorem signedPartialIndicator_abs_le_one
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) (N : ℕ) :
    ∀ᵐ x ∂(volume.restrict Ω),
      ‖signedPartialIndicator (d := d) hΩ φ A hA N x‖ ≤
        (⋃ i, A i).indicator (fun _ => (1 : ℝ)) x := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- The L^p element `signedPartialIndicator` has underlying function
  -- a.e. equal to the bare sum `∑ σ_i · 𝟙_{A_i}`.
  -- Pointwise: this sum is `σ_{i(x)}` if `x ∈ A_{i(x)}` (unique by disjointness),
  -- or `0` otherwise; in either case bounded by `𝟙_{⋃ A_i}(x)`.
  -- Use `Lp.coeFn_sum` and `Lp.coeFn_smul` to get the a.e. equality.
  -- Each summand `σ_i • indicatorConstLp p hA_i ... 1` has underlying
  -- function a.e. equal to `σ_i • (A i).indicator (fun _ => 1)`.
  have h_summand_coe : ∀ i,
      ⇑(Real.sign (phiSet (d := d) hΩ φ (A i)) •
          indicatorConstLp (μ := volume.restrict Ω) p (hA i)
            (measure_ne_top _ _) (1 : ℝ)) =ᵐ[volume.restrict Ω]
        fun x => Real.sign (phiSet (d := d) hΩ φ (A i)) •
                  (A i).indicator (fun _ => (1 : ℝ)) x := by
    intro i
    have h_smul := Lp.coeFn_smul
      (Real.sign (phiSet (d := d) hΩ φ (A i)))
      (indicatorConstLp (μ := volume.restrict Ω) p (hA i)
        (measure_ne_top _ _) (1 : ℝ))
    have h_ind : ⇑(indicatorConstLp (μ := volume.restrict Ω) p (hA i)
          (measure_ne_top _ _) (1 : ℝ))
        =ᵐ[volume.restrict Ω] (A i).indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    refine h_smul.trans ?_
    filter_upwards [h_ind] with x hx
    show Real.sign (phiSet (d := d) hΩ φ (A i)) •
        ((indicatorConstLp (μ := volume.restrict Ω) p (hA i)
          (measure_ne_top _ _) (1 : ℝ)) x) =
        Real.sign (phiSet (d := d) hΩ φ (A i)) •
          (A i).indicator (fun _ => (1 : ℝ)) x
    rw [hx]
  -- Combine via `Lp_coeFn_finset_sum`.
  have h_sum_coe := Lp_coeFn_finset_sum (μ := volume.restrict Ω) (p := p) (G := ℝ)
    (Finset.range N)
    (fun i =>
      Real.sign (phiSet (d := d) hΩ φ (A i)) •
        indicatorConstLp (μ := volume.restrict Ω) p (hA i)
          (measure_ne_top _ _) (1 : ℝ))
  -- Eventual equality of the per-summand a.e. equalities (no membership).
  have h_each_eq : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
        (Real.sign (phiSet (d := d) hΩ φ (A i)) •
            indicatorConstLp (μ := volume.restrict Ω) p (hA i)
              (measure_ne_top _ _) (1 : ℝ)) x =
        Real.sign (phiSet (d := d) hΩ φ (A i)) •
          (A i).indicator (fun _ => (1 : ℝ)) x := by
    rw [ae_all_iff]
    intro i
    exact h_summand_coe i
  filter_upwards [h_sum_coe, h_each_eq] with x hx_sum hx_each
  -- Unfold the LHS to expose the sum.
  show ‖(signedPartialIndicator (d := d) hΩ φ A hA N) x‖ ≤ _
  unfold signedPartialIndicator
  rw [hx_sum]
  -- Replace each summand using hx_each.
  rw [Finset.sum_congr rfl (fun i _ => hx_each i)]
  -- Now show pointwise bound on the bare sum.
  by_cases hxU : x ∈ ⋃ i, A i
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
    -- x ∈ A_i for some i. By disjointness, only the i-th term contributes (if i < N).
    rw [Set.indicator_of_mem hxU]
    -- Compute the sum: extract the term at i (if i < N).
    by_cases hiN : i < N
    · -- Sum = σ_i since only the i-th 𝟙_{A_i}(x) is non-zero.
      have h_only_i : ∀ j ∈ Finset.range N, j ≠ i →
          Real.sign (phiSet (d := d) hΩ φ (A j)) •
            (A j).indicator (fun _ => (1 : ℝ)) x = 0 := by
        intro j _ hji
        have hxj : x ∉ A j := by
          intro hxj
          exact (hAd (Ne.symm hji)).le_bot ⟨hxi, hxj⟩
        rw [Set.indicator_of_notMem hxj]
        simp
      rw [Finset.sum_eq_single i h_only_i (fun h => absurd (Finset.mem_range.mpr hiN) h)]
      rw [Set.indicator_of_mem hxi]
      show ‖Real.sign (phiSet (d := d) hΩ φ (A i)) • (1 : ℝ)‖ ≤ 1
      simp only [smul_eq_mul, mul_one, Real.norm_eq_abs]
      rcases Real.sign_apply_eq (phiSet (d := d) hΩ φ (A i)) with h | h | h
      all_goals rw [h]; simp
    · -- i ≥ N, so the sum is 0 (no term at i).
      have h_all_zero : ∀ j ∈ Finset.range N,
          Real.sign (phiSet (d := d) hΩ φ (A j)) •
            (A j).indicator (fun _ => (1 : ℝ)) x = 0 := by
        intro j hj
        have hji : j ≠ i := by
          intro h_eq
          rw [h_eq] at hj
          exact absurd (Finset.mem_range.mp hj) hiN
        have hxj : x ∉ A j := by
          intro hxj
          exact (hAd (Ne.symm hji)).le_bot ⟨hxi, hxj⟩
        rw [Set.indicator_of_notMem hxj]
        simp
      rw [Finset.sum_eq_zero h_all_zero]
      simp
  · -- x ∉ ⋃ A_i, so all indicators vanish.
    rw [Set.indicator_of_notMem hxU]
    have h_all_zero : ∀ j ∈ Finset.range N,
        Real.sign (phiSet (d := d) hΩ φ (A j)) •
          (A j).indicator (fun _ => (1 : ℝ)) x = 0 := by
      intro j _
      have hxj : x ∉ A j := fun h => hxU (mem_iUnion.mpr ⟨j, h⟩)
      rw [Set.indicator_of_notMem hxj]
      simp
    rw [Finset.sum_eq_zero h_all_zero]
    simp

/-- The L^p norm of the signed partial indicator is bounded by
`μ(⋃ A_i)^{1/p}`. -/
private theorem norm_signedPartialIndicator_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) (N : ℕ) :
    ‖signedPartialIndicator (d := d) hΩ φ A hA N‖ ≤
      ((volume.restrict Ω) (⋃ i, A i)).toReal ^ (1 / p.toReal) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- ‖f_N‖_p^p ≤ ∫ 𝟙_{⋃A_i} dμ = μ(⋃ A_i), via pointwise bound.
  have hp_ne_zero : p ≠ 0 := (one_pos.trans_le (Fact.out (p := (1 ≤ p)))).ne'
  have h_iU_meas : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  rw [Lp.norm_def]
  have h_aestrong : AEStronglyMeasurable
      (fun x => (⋃ i, A i).indicator (fun _ => (1 : ℝ)) x) (volume.restrict Ω) :=
    (measurable_const.indicator h_iU_meas).aestronglyMeasurable
  have h_le : eLpNorm
      (⇑(signedPartialIndicator (d := d) hΩ φ A hA N)) p (volume.restrict Ω) ≤
      eLpNorm (fun x => (⋃ i, A i).indicator (fun _ => (1 : ℝ)) x) p
        (volume.restrict Ω) := by
    refine eLpNorm_mono_ae ?_
    have h_bound := signedPartialIndicator_abs_le_one (d := d) hΩ φ A hA hAd N
    filter_upwards [h_bound] with x hx
    have h_ind_nn : 0 ≤ (⋃ i, A i).indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx' : x ∈ ⋃ i, A i
      · rw [Set.indicator_of_mem hx']; norm_num
      · rw [Set.indicator_of_notMem hx']
    rw [Real.norm_eq_abs (((⋃ i, A i).indicator _) x), abs_of_nonneg h_ind_nn]
    exact hx
  have h_indicator_norm :
      eLpNorm (fun x => (⋃ i, A i).indicator (fun _ => (1 : ℝ)) x) p
        (volume.restrict Ω) =
      (1 : ℝ≥0∞) * ((volume.restrict Ω) (⋃ i, A i)) ^ (1 / p.toReal) := by
    rw [eLpNorm_indicator_const h_iU_meas hp_ne_zero hp_ne_top]
    -- ‖(1 : ℝ)‖ₑ = 1
    simp [enorm_one]
  have h_le2 : eLpNorm
      (⇑(signedPartialIndicator (d := d) hΩ φ A hA N)) p (volume.restrict Ω) ≤
      ((volume.restrict Ω) (⋃ i, A i)) ^ (1 / p.toReal) := by
    rw [h_indicator_norm, one_mul] at h_le
    exact h_le
  have h_mu_ne_top : (volume.restrict Ω) (⋃ i, A i) ≠ ∞ := measure_ne_top _ _
  have h_rpow_ne_top :
      ((volume.restrict Ω) (⋃ i, A i)) ^ (1 / p.toReal) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ h_mu_ne_top
    positivity
  -- Convert to `toReal`.
  have h_toReal := ENNReal.toReal_mono h_rpow_ne_top h_le2
  rw [show ((volume.restrict Ω) (⋃ i, A i) ^ (1 / p.toReal)).toReal =
        ((volume.restrict Ω) (⋃ i, A i)).toReal ^ (1 / p.toReal) from
        (ENNReal.toReal_rpow _ _).symm] at h_toReal
  exact h_toReal

/-- **Absolute summability of `phiSet ∘ A`** (sign trick). -/
private theorem summable_abs_phiSet {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (A : ℕ → Set E) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) :
    Summable (fun i => |phiSet (d := d) hΩ φ (A i)|) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  set C : ℝ := ‖φ‖ * ((volume.restrict Ω) (⋃ i, A i)).toReal ^ (1 / p.toReal) with hC_def
  apply summable_of_sum_range_le (c := C)
  · intro n; exact abs_nonneg _
  intro N
  -- ∑_{i<N} |phiSet (A_i)| = φ(signedPartialIndicator) ≤ ‖φ‖ · ‖f_N‖_p ≤ C
  rw [← phi_signedPartialIndicator_eq_sum_abs hΩ φ A hA N]
  -- The sum of nonnegs equals an absolute value of itself.
  have h_eq : φ (signedPartialIndicator (d := d) hΩ φ A hA N) =
      |φ (signedPartialIndicator (d := d) hΩ φ A hA N)| := by
    rw [phi_signedPartialIndicator_eq_sum_abs hΩ φ A hA N]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
  rw [h_eq]
  calc |φ (signedPartialIndicator (d := d) hΩ φ A hA N)|
      ≤ ‖φ‖ * ‖signedPartialIndicator (d := d) hΩ φ A hA N‖ := by
        rw [← Real.norm_eq_abs]; exact φ.le_opNorm _
    _ ≤ ‖φ‖ * (((volume.restrict Ω) (⋃ i, A i)).toReal ^ (1 / p.toReal)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact norm_signedPartialIndicator_le hp_ne_top hΩ φ A hA hAd N
    _ = C := rfl

/-- **σ-additivity of `phiSet`.** This is the key axiom needed to package
`phiSet` as a `SignedMeasure`. -/
theorem phiSet_hasSum_disjoint {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    {A : ℕ → Set E} (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) :
    HasSum (fun i => phiSet (d := d) hΩ φ (A i))
      (phiSet (d := d) hΩ φ (⋃ i, A i)) := by
  -- Combine partial-sum tendsto + absolute summability.
  have h_summable : Summable (fun i => |phiSet (d := d) hΩ φ (A i)|) :=
    summable_abs_phiSet hp_ne_top hΩ φ A hA hAd
  have h_summable_norm : Summable (fun i => ‖phiSet (d := d) hΩ φ (A i)‖) := by
    have h_eq : (fun i => ‖phiSet (d := d) hΩ φ (A i)‖) =
        (fun i => |phiSet (d := d) hΩ φ (A i)|) := by
      funext i; exact Real.norm_eq_abs _
    rw [h_eq]; exact h_summable
  rw [hasSum_iff_tendsto_nat_of_summable_norm h_summable_norm]
  exact phiSet_partial_sum_tendsto hp_ne_top hΩ φ A hA hAd

/-! ## Section 3 — Packaging as a `SignedMeasure`

With the four `VectorMeasure` axioms (`empty`, `not_measurable`,
`m_iUnion = HasSum`) verified, we package `phiSet` as a
`SignedMeasure E`. The implicit ambient measurable structure is the
Borel σ-algebra inherited from `EuclideanSpace ℝ (Fin d)`.
-/

/-- The signed measure `A ↦ φ(𝟙_A · 1)` associated to a continuous
linear functional `φ : L^p(Ω) →L[ℝ] ℝ`. -/
noncomputable def phiSignedMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    SignedMeasure E where
  measureOf' := phiSet (d := d) hΩ φ
  empty' := phiSet_empty hp_ne_top hΩ φ
  not_measurable' _ hi := phiSet_apply_not_measurable hΩ φ hi
  m_iUnion' _ hAm hAd := phiSet_hasSum_disjoint hp_ne_top hΩ φ hAm hAd

/-- Application of `phiSignedMeasure` agrees with `phiSet`. -/
@[simp]
theorem phiSignedMeasure_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) (A : Set E) :
    phiSignedMeasure (d := d) hp_ne_top hΩ φ A = phiSet (d := d) hΩ φ A := rfl

/-! ## Section 4 — Absolute continuity

The signed measure `phiSignedMeasure` is absolutely continuous with
respect to `volume.restrict Ω` (interpreted via
`Measure.toENNRealVectorMeasure`). The reason is purely
`L^p`-theoretic: when a measurable `A` has `(volume.restrict Ω) A = 0`,
the indicator `indicatorConstLp p hA … 1` has zero `L^p`-norm and is
therefore the zero element of `L^p`, so `φ` evaluates to zero on it.
-/

/-- The indicator-on-a-null-set is the zero element of `L^p`. -/
private theorem indicatorConstLp_eq_zero_of_measure_zero
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    {A : Set E} (hA : MeasurableSet A)
    (hμA : (volume.restrict Ω) A = 0) :
    haveI : IsFiniteMeasure (volume.restrict Ω) := by
      rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
    indicatorConstLp (μ := volume.restrict Ω) p hA
        (measure_ne_top _ _) (1 : ℝ) = 0 := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- The L^p norm vanishes since the indicator is a.e. zero on a null set.
  apply Lp.ext
  have h_coe := indicatorConstLp_coeFn (μ := volume.restrict Ω) (p := p)
    (hs := hA) (hμs := (measure_ne_top _ _ : (volume.restrict Ω) A ≠ ∞))
    (c := (1 : ℝ))
  have h_zero : ⇑(0 : LpOn (d := d) p Ω) =ᵐ[volume.restrict Ω] (0 : E → ℝ) :=
    Lp.coeFn_zero ℝ p (volume.restrict Ω)
  -- A.indicator =ᵐ[μ] 0 because μ A = 0.
  have h_ind_zero : A.indicator (fun _ => (1 : ℝ)) =ᵐ[volume.restrict Ω] (0 : E → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    apply measure_mono_null _ hμA
    intro x hx
    by_contra hxA
    apply hx
    show A.indicator (fun _ => (1 : ℝ)) x = 0
    rw [Set.indicator_of_notMem hxA]
  exact h_coe.trans (h_ind_zero.trans h_zero.symm)

/-- **Absolute continuity of `phiSignedMeasure`.** -/
theorem phiSignedMeasure_absolutelyContinuous {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    phiSignedMeasure (d := d) hp_ne_top hΩ φ
      ≪ᵥ (volume.restrict Ω).toENNRealVectorMeasure := by
  refine MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk ?_
  intro A hA hμA_zero
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- Convert the ennreal-vector-measure-zero hypothesis to `μ A = 0`.
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA_zero
  -- Then phiSignedMeasure A = phiSet A = φ(indicatorConstLp p hA … 1) = φ(0) = 0.
  show phiSet (d := d) hΩ φ A = 0
  rw [phiSet_apply_measurable hΩ φ hA]
  rw [indicatorConstLp_eq_zero_of_measure_zero hp_ne_top hΩ hA hμA_zero]
  exact map_zero φ

/-! ## Section 5 — The L¹ representer via Radon–Nikodym

By `SignedMeasure.withDensityᵥ_rnDeriv_eq`, the absolutely continuous
signed measure has a real-valued integrable density. Define this
density as our representer `g`.
-/

/-- The L¹ representer `g := (phiSignedMeasure φ).rnDeriv (volume.restrict Ω)`. -/
noncomputable def phiRepresenter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) : E → ℝ :=
  (phiSignedMeasure (d := d) hp_ne_top hΩ φ).rnDeriv (volume.restrict Ω)

/-- The representer is integrable. -/
theorem integrable_phiRepresenter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    Integrable (phiRepresenter (d := d) hp_ne_top hΩ φ) (volume.restrict Ω) := by
  unfold phiRepresenter
  exact MeasureTheory.SignedMeasure.integrable_rnDeriv _ _

/-- The representer is measurable, hence a.e.-strongly measurable. -/
theorem aestronglyMeasurable_phiRepresenter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    AEStronglyMeasurable (phiRepresenter (d := d) hp_ne_top hΩ φ)
      (volume.restrict Ω) :=
  (integrable_phiRepresenter (d := d) hp_ne_top hΩ φ).aestronglyMeasurable

/-- `MemLpOn 1` membership of the representer. -/
theorem memLpOn_one_phiRepresenter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    MemLpOn 1 (phiRepresenter (d := d) hp_ne_top hΩ φ) Ω :=
  memLp_one_iff_integrable.mpr (integrable_phiRepresenter (d := d) hp_ne_top hΩ φ)

/-- **The indicator integral formula.** For measurable `A ⊆ E`,
`φ(indicatorConstLp p hA … 1) = ∫_A g`. -/
theorem phi_indicator_eq_setIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    {A : Set E} (hA : MeasurableSet A) :
    haveI : IsFiniteMeasure (volume.restrict Ω) := by
      rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
    φ (indicatorConstLp (μ := volume.restrict Ω) p hA
        (measure_ne_top _ _) (1 : ℝ)) =
      ∫ x in A, phiRepresenter (d := d) hp_ne_top hΩ φ x ∂(volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- LHS = phiSet A = phiSignedMeasure A.
  -- RHS = withDensityᵥ g A.
  -- By RN: withDensityᵥ g = phiSignedMeasure, hence equal at A.
  have h_phi_set : φ (indicatorConstLp (μ := volume.restrict Ω) p hA
        (measure_ne_top _ _) (1 : ℝ)) = phiSet (d := d) hΩ φ A :=
    (phiSet_apply_measurable hΩ φ hA).symm
  rw [h_phi_set]
  -- withDensityᵥ_apply: μ.withDensityᵥ g A = ∫_A g, when g integrable.
  rw [← MeasureTheory.withDensityᵥ_apply
      (integrable_phiRepresenter (d := d) hp_ne_top hΩ φ) hA]
  -- Now: phiSet A = withDensityᵥ g A.
  -- Use the RN identity `μ.withDensityᵥ g = phiSignedMeasure`.
  have h_rn := MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq
    (phiSignedMeasure (d := d) hp_ne_top hΩ φ) (volume.restrict Ω)
    (phiSignedMeasure_absolutelyContinuous hp_ne_top hΩ φ)
  -- Rewrite `withDensityᵥ g` to `phiSignedMeasure`.
  show phiSet (d := d) hΩ φ A = (volume.restrict Ω).withDensityᵥ
    (phiRepresenter (d := d) hp_ne_top hΩ φ) A
  show phiSet (d := d) hΩ φ A =
    (volume.restrict Ω).withDensityᵥ
      ((phiSignedMeasure (d := d) hp_ne_top hΩ φ).rnDeriv (volume.restrict Ω)) A
  rw [h_rn]
  rfl

/-! ## Section 6 — Scalar indicator bridge

Extension to `c · 𝟙_A` for any constant `c`, using linearity of `φ`. -/

/-- **The scaled-indicator integral formula.** -/
theorem phi_smul_indicator_eq_integral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    {A : Set E} (hA : MeasurableSet A) (c : ℝ) :
    haveI : IsFiniteMeasure (volume.restrict Ω) := by
      rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
    φ (c • indicatorConstLp (μ := volume.restrict Ω) p hA
        (measure_ne_top _ _) (1 : ℝ)) =
      ∫ x, A.indicator (fun _ => c) x *
        phiRepresenter (d := d) hp_ne_top hΩ φ x ∂(volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- φ (c • indicator) = c • φ(indicator) = c · ∫_A g.
  rw [φ.map_smul]
  rw [phi_indicator_eq_setIntegral hp_ne_top hΩ φ hA]
  -- Goal: c • (∫ x in A, g x ∂μ) = ∫ x, A.indicator (fun _ => c) x * g x ∂μ.
  rw [smul_eq_mul]
  -- Pull `c` inside as `c * g`, then convert the set-integral to indicator-integral.
  rw [show c * (∫ x in A, phiRepresenter (d := d) hp_ne_top hΩ φ x ∂(volume.restrict Ω))
        = ∫ x in A, c * phiRepresenter (d := d) hp_ne_top hΩ φ x ∂(volume.restrict Ω) from
        (integral_const_mul c _).symm]
  rw [← integral_indicator hA]
  -- Now: ∫ A.indicator (fun y => c * g y) x = ∫ A.indicator (fun _ => c) x * g x.
  apply integral_congr_ae
  filter_upwards with x
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA]
  · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxA, zero_mul]

/-! ## Section 7 — Simple-function integral formula

Lifts the indicator/scaled-indicator formulas (Sections 5–6) to all of
`Lp.simpleFunc ℝ p (volume.restrict Ω)` by `Lp.simpleFunc.induction`:
the indicator base case is supplied by `phi_smul_indicator_eq_integral`,
and the additivity step uses linearity of `φ` together with
`integral_add` (each summand `↑s · g` is integrable: `s` is bounded,
`g ∈ L¹`).

This is the input the `2 ≤ p < ∞` Riesz wrapper needs: the saturator
argument of `LpDualityRN.lean` only ever calls `hrepr` on the **bounded**
truncated saturator, and the bridge from "simple-function identity" to
"bounded-`Lp` identity" is a one-step DCT (handled in the wrapper).
-/

/-- **The simple-function integral formula.** For every
`s : Lp.simpleFunc ℝ p (volume.restrict Ω)`,
`φ ↑s = ∫ ↑s · g_repr` where `g_repr := phiRepresenter φ ∈ L¹(Ω)`.
Proof by `Lp.simpleFunc.induction`. -/
theorem phi_simpleFunc_eq_integral
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (s : Lp.simpleFunc ℝ p (volume.restrict Ω)) :
    haveI : IsFiniteMeasure (volume.restrict Ω) := by
      rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
    φ (s : LpOn (d := d) p Ω) =
      ∫ x, (s : LpOn (d := d) p Ω) x *
        phiRepresenter (d := d) hp_ne_top hΩ φ x ∂(volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  have hp_ne_zero : p ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1)
      (Fact.out : (1 : ℝ≥0∞) ≤ p))
  set μ : Measure E := volume.restrict Ω with hμ_def
  set g_repr : E → ℝ := phiRepresenter (d := d) hp_ne_top hΩ φ with hg_repr_def
  have hg_int : Integrable g_repr μ :=
    integrable_phiRepresenter (d := d) hp_ne_top hΩ φ
  apply Lp.simpleFunc.induction (p := p) (μ := μ) hp_ne_zero hp_ne_top
    (P := fun s' : Lp.simpleFunc ℝ p μ =>
      φ (s' : LpOn (d := d) p Ω) =
        ∫ x in Ω, (s' : LpOn (d := d) p Ω) x * g_repr x)
  · -- Indicator case.
    intro c A hA hμA
    -- Bridge `↑(Lp.simpleFunc.indicatorConst p hA hμA.ne c)` to the
    -- form `c • indicatorConstLp p hA _ 1` so we can apply
    -- `phi_smul_indicator_eq_integral`.
    have h_lp_eq :
        ((Lp.simpleFunc.indicatorConst p hA hμA.ne c) : LpOn (d := d) p Ω) =
        c • indicatorConstLp (μ := μ) p hA (measure_ne_top _ _) (1 : ℝ) := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      refine Lp.ext ?_
      have h_c := indicatorConstLp_coeFn (μ := μ) (p := p)
        (hs := hA) (hμs := measure_ne_top _ _) (c := c)
      have h_smul := Lp.coeFn_smul (𝕜 := ℝ) c
        (indicatorConstLp (μ := μ) p hA (measure_ne_top _ _) (1 : ℝ))
      have h_one := indicatorConstLp_coeFn (μ := μ) (p := p)
        (hs := hA) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
      filter_upwards [h_c, h_smul, h_one] with x hxc hxsmul hxone
      rw [hxc, hxsmul, Pi.smul_apply, hxone]
      by_cases hxA : x ∈ A
      · simp [Set.indicator_of_mem hxA]
      · simp [Set.indicator_of_notMem hxA]
    rw [h_lp_eq, φ.map_smul, phi_indicator_eq_setIntegral hp_ne_top hΩ φ hA]
    rw [smul_eq_mul]
    rw [show c * (∫ x in A, g_repr x ∂μ) =
            ∫ x in A, c * g_repr x ∂μ from (integral_const_mul c _).symm]
    rw [← integral_indicator hA]
    apply integral_congr_ae
    -- Goal: A.indicator (fun _ => c * g_repr) =ᵐ fun x => ↑(c • indicatorConstLp ... 1) x * g_repr x
    have h_smul := Lp.coeFn_smul (𝕜 := ℝ) c
      (indicatorConstLp (μ := μ) p hA (measure_ne_top _ _) (1 : ℝ))
    have h_one := indicatorConstLp_coeFn (μ := μ) (p := p)
      (hs := hA) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
    filter_upwards [h_smul, h_one] with x hxsmul hxone
    rw [hxsmul, Pi.smul_apply, smul_eq_mul, hxone]
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA, mul_one]
    · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxA,
          mul_zero, zero_mul]
  · -- Add case.
    intro f g_simp hf hg _ hf_eq hg_eq
    -- The coercion of (a + b) in Lp.simpleFunc to Lp is the sum of coercions.
    have h_add_coe :
        ((Lp.simpleFunc.toLp f hf + Lp.simpleFunc.toLp g_simp hg : Lp.simpleFunc ℝ p μ)
          : LpOn (d := d) p Ω) =
        (Lp.simpleFunc.toLp f hf : LpOn (d := d) p Ω) +
        (Lp.simpleFunc.toLp g_simp hg : LpOn (d := d) p Ω) := rfl
    rw [h_add_coe, φ.map_add, hf_eq, hg_eq]
    -- Integrability of each summand × g_repr (bounded × L¹).
    obtain ⟨Mf, hMf⟩ := f.exists_forall_norm_le
    obtain ⟨Mg, hMg⟩ := g_simp.exists_forall_norm_le
    have hf_coe : ⇑(Lp.simpleFunc.toLp f hf : LpOn (d := d) p Ω) =ᵐ[μ] f := by
      have h := MemLp.coeFn_toLp hf
      have h_eq : ((Lp.simpleFunc.toLp f hf : Lp.simpleFunc ℝ p μ)
          : LpOn (d := d) p Ω) = hf.toLp f :=
        Lp.simpleFunc.toLp_eq_toLp f hf
      rw [h_eq]; exact h
    have hg_coe : ⇑(Lp.simpleFunc.toLp g_simp hg : LpOn (d := d) p Ω) =ᵐ[μ] g_simp := by
      have h := MemLp.coeFn_toLp hg
      have h_eq : ((Lp.simpleFunc.toLp g_simp hg : Lp.simpleFunc ℝ p μ)
          : LpOn (d := d) p Ω) = hg.toLp g_simp :=
        Lp.simpleFunc.toLp_eq_toLp g_simp hg
      rw [h_eq]; exact h
    have h_int_f : Integrable
        (fun x => (Lp.simpleFunc.toLp f hf : LpOn (d := d) p Ω) x * g_repr x) μ := by
      apply hg_int.bdd_mul (Lp.aestronglyMeasurable _) (c := Mf)
      filter_upwards [hf_coe] with x hx
      rw [hx]; exact hMf x
    have h_int_g : Integrable
        (fun x => (Lp.simpleFunc.toLp g_simp hg : LpOn (d := d) p Ω) x * g_repr x) μ := by
      apply hg_int.bdd_mul (Lp.aestronglyMeasurable _) (c := Mg)
      filter_upwards [hg_coe] with x hx
      rw [hx]; exact hMg x
    rw [← MeasureTheory.integral_add h_int_f h_int_g]
    apply integral_congr_ae
    have h_sum_coe := Lp.coeFn_add
      (Lp.simpleFunc.toLp f hf : LpOn (d := d) p Ω)
      (Lp.simpleFunc.toLp g_simp hg : LpOn (d := d) p Ω)
    filter_upwards [h_sum_coe] with x hx
    rw [hx, Pi.add_apply, add_mul]

end LpDualityRNConstruction

/-! ## Public re-exports

The public-facing API of this module: the L¹ representer `g` and its
indicator/scaled-indicator integral formulas.
-/

/-- **The L¹ representer.** Given a continuous linear functional
`φ : L^p(Ω) →L[ℝ] ℝ` on a finite-measure `Ω ⊆ ℝ^d` with
`1 ≤ p < ∞`, there is a function `g ∈ L¹(Ω)` such that for every
measurable `A` (automatically of finite measure under
`volume.restrict Ω`),
`φ(indicatorConstLp p hA _ 1) = ∫ x in A, g x ∂(volume.restrict Ω)`. -/
theorem exists_L1_representer_indicator
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞)
    {Ω : Set E} (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ) :
    haveI : IsFiniteMeasure (volume.restrict Ω) := by
      rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
    ∃ g : E → ℝ,
      AEStronglyMeasurable g (volume.restrict Ω) ∧
      MemLpOn 1 g Ω ∧
      ∀ {A : Set E} (hA : MeasurableSet A),
        φ (indicatorConstLp (μ := volume.restrict Ω) p hA
            (measure_ne_top _ _) (1 : ℝ)) =
          ∫ x in A, g x ∂(volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  refine ⟨LpDualityRNConstruction.phiRepresenter (d := d) hp_ne_top hΩ φ,
          LpDualityRNConstruction.aestronglyMeasurable_phiRepresenter
            (d := d) hp_ne_top hΩ φ,
          LpDualityRNConstruction.memLpOn_one_phiRepresenter
            (d := d) hp_ne_top hΩ φ,
          ?_⟩
  intro A hA
  exact LpDualityRNConstruction.phi_indicator_eq_setIntegral
    (d := d) hp_ne_top hΩ φ hA

end LpSpaces
