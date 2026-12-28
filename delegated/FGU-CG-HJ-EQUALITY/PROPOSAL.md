# Hamilton–Jacobi equality for congestion

All declarations below belong to `Papers.FerreiraGomesUcer2025.Congestion`.
They use the existing `X`, `K`, representatives and `regularizedOperator`.
The hypotheses are those of the packet; the proofs in fact allow every real
regularization parameter, since density tests cancel the regularizer.

The decreasing correction is the minimum of the original density and the
infimum of the positive residual sublevel at `-k`, with the original density
used when the sublevel is empty. The redundant condition `0 ≤ a` in its
implementation permits direct reuse of `minimalCorrection`.

At correction zero and positive original density the limiting residual
product is only bounded below by `k * (m - μ)`; it need not equal it. The proof
will retain this inequality and use the finite extension `SimplePower.Hfin`
whose finiteness is proved from upper bounds at positive densities.

The exact signatures and readable statements are recorded below before each
corresponding proof is added. Supporting declarations are included.

## `lowerCorrection`

The decreasing correction at residual level `-k`, with the original density as fallback when the positive sublevel set is empty.

```lean
noncomputable def lowerCorrection (g : ℝ → ℝ) (m k : ℝ) : ℝ
```

## `lowerCorrection_eq_min`

On a nonempty sublevel the correction is the minimum with its threshold.

```lean
theorem lowerCorrection_eq_min {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty) :
    lowerCorrection g m k = min m (minimalCorrection g 0 (-k))
```

## `lowerCorrection_le`

The decreasing correction never exceeds the original density.

```lean
theorem lowerCorrection_le {g : ℝ → ℝ} {m k : ℝ} :
    lowerCorrection g m k ≤ m
```

## `lowerCorrection_nonneg`

A nonnegative original density has a nonnegative decreasing correction.

```lean
theorem lowerCorrection_nonneg {g : ℝ → ℝ} {m k : ℝ} (hm : 0 ≤ m) :
    0 ≤ lowerCorrection g m k
```

## `lowerCorrection_sublevels`

Above the correction the residual is nonpositive, using the old upper bound on the branch where the original density is the minimum.

```lean
theorem lowerCorrection_sublevels {g : ℝ → ℝ} {m k : ℝ} (hk : 0 ≤ k)
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → m ≤ a → g a ≤ 0) :
    ∀ a : ℝ, 0 < a → lowerCorrection g m k ≤ a → g a ≤ 0
```

## `lowerCorrection_strict_sublevels`

A strict decrease puts every positive density above the correction in the negative residual sublevel, even when the correction itself is zero.

```lean
theorem lowerCorrection_strict_sublevels {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (hlt : lowerCorrection g m k < m) :
    ∀ a : ℝ, 0 < a → lowerCorrection g m k ≤ a → g a ≤ -k
```

## `lowerCorrection_product_nonneg`

At positive correction density the signed residual product is nonnegative.

```lean
theorem lowerCorrection_product_nonneg {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (hpos : 0 < lowerCorrection g m k) :
    0 ≤ (lowerCorrection g m k - m) * (k + g (lowerCorrection g m k))
```

## `neg_le_of_lowerCorrection_eq`

Equality of the correction and a positive original density forces the residual to be at least the negative level.

```lean
theorem neg_le_of_lowerCorrection_eq {g : ℝ → ℝ} {m k : ℝ}
    (hm : 0 < m)
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (he : lowerCorrection g m k = m) : -k ≤ g m
```

## `aestronglyMeasurable_hamiltonian_lowerCorrection`

The decreasing Hamiltonian correction is almost everywhere measurable.

```lean
theorem aestronglyMeasurable_hamiltonian_lowerCorrection {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} (k : ℝ)
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hu : AEStronglyMeasurable u (cubeMeasure d))
    (hV : AEStronglyMeasurable V (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d)) :
    AEStronglyMeasurable (fun x =>
      lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (cubeMeasure d)
```

## `memLp_hamiltonian_lowerCorrection`

Domination by the nonnegative original density gives the density exponent.

```lean
theorem memLp_hamiltonian_lowerCorrection {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} (k : ℝ)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : AEStronglyMeasurable u (cubeMeasure d))
    (hV : AEStronglyMeasurable V (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hm0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    MemLp (fun x => lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d)
```

## `hamiltonian_lowerCorrection_bounds`

Above the decreasing correction the Hamiltonian obeys the solution upper bound; on the strict-decrease set it obeys the stronger negative-level bound.

```lean
theorem hamiltonian_lowerCorrection_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    ∀ᵐ x ∂cubeMeasure d,
      let μ := lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
      (∀ a : ℝ, 0 < a → μ ≤ a → H x (Du x) a ≤ V x - u x) ∧
      (μ < m x → ∀ a : ℝ, 0 < a → μ ≤ a → H x (Du x) a ≤ V x - u x - k)
```

## `memLp_weightedEnergy_lowerCorrection`

The decreasing correction has dual-density weighted momentum energy, including where it is zero.

```lean
theorem memLp_weightedEnergy_lowerCorrection {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hm0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    let μ : Field d := fun x =>
      lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
    MemLp (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (μ x ^ hcong.τ + 1)) (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)
```

## `exists_lowerCorrection_truncation`

Every positive truncation of the decreasing correction is an admissible pair with the original value function.

```lean
theorem exists_lowerCorrection_truncation {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∃ v ∈ Kc hcong, v.2 = w.2 ∧ densityRep hcong v =ᵐ[cubeMeasure d]
      (fun x => max (lowerCorrection
        (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
        (densityRep hcong w x) k) δ)
```

## `exists_density_truncation_majorant`

Positive density truncations up to one have a common integrable residual majorant whenever an upper bound holds at every positive density above the chosen one.

```lean
theorem exists_density_truncation_majorant {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J)
    {m μ u V : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hμ : MemLp μ (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → μ x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    ∃ bound : Field d, Integrable bound (cubeMeasure d) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᵐ x ∂cubeMeasure d,
        ‖(u x + H x (Du x) (max (μ x) δ) - V x) * (max (μ x) δ - m x)‖ ≤
          bound x
```

## `lowerCorrection_residual_limit`

The residual product converges to a finite limit which dominates the correction gap. This includes zero correction and positive original density.

```lean
theorem lowerCorrection_residual_limit {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    ∀ᵐ x ∂cubeMeasure d,
      let μ := lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
      let R := u x + SimplePower.Hfin H x (Du x) μ - V x
      Tendsto (fun δ : ℝ => (u x + H x (Du x) (max μ δ) - V x) *
        (max μ δ - m x)) (𝓝[>] (0 : ℝ)) (𝓝 (R * (μ - m x))) ∧
      k * (m x - μ) ≤ R * (μ - m x)
```

## `density_eq_of_dominated_lower_tests`

Dominated tests with a limit bounded below by a positive multiple of a nonnegative density gap force that gap to vanish almost everywhere.

```lean
theorem density_eq_of_dominated_lower_tests {d : ℕ} {m μ : Field d} {k : ℝ}
    (hk : 0 < k)
    (hgap : Integrable (fun x => m x - μ x) (cubeMeasure d))
    (horder : ∀ᵐ x ∂cubeMeasure d, μ x ≤ m x)
    {F : ℕ → Field d} {f bound : Field d}
    (hF : ∀ n, AEStronglyMeasurable (F n) (cubeMeasure d))
    (hf : Integrable f (cubeMeasure d))
    (hbound : Integrable bound (cubeMeasure d))
    (hdom : ∀ n, ∀ᵐ x ∂cubeMeasure d, ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂cubeMeasure d, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hlower : ∀ᵐ x ∂cubeMeasure d, k * (m x - μ x) ≤ f x)
    (htest : ∀ n, (∫ x, F n x ∂cubeMeasure d) ≤ 0) :
    μ =ᵐ[cubeMeasure d] m
```

## `lowerCorrection_eq_of_weak_vi`

A weak variational solution equals every decreasing correction at a strictly negative residual level.

```lean
theorem lowerCorrection_eq_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k : ℝ} (hk : 0 < k) :
    (fun x => lowerCorrection
      (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
      (densityRep hcong w x) k) =ᵐ[cubeMeasure d] densityRep hcong w
```

## `integral_lowerCorrection_gap_eq_zero_of_weak_vi`

The nonnegative decreasing-correction gap is integrable and has zero integral.

```lean
theorem integral_lowerCorrection_gap_eq_zero_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k : ℝ} (hk : 0 < k) :
    let gap : Field d := fun x => densityRep hcong w x - lowerCorrection
      (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
      (densityRep hcong w x) k
    Integrable gap (cubeMeasure d) ∧ (∫ x, gap x ∂cubeMeasure d) = 0
```

## `hjb_eq_pos_of_weak_vi`

The real Hamilton–Jacobi residual vanishes almost everywhere on positive density.

```lean
theorem hjb_eq_pos_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hcong w x → valueRep hcong w x +
      H x (gradientRep hcong w x) (densityRep hcong w x) - V x = 0
```

## `strongSolution_hjb_of_weak_vi`

The representatives satisfy the challenge's full Hamilton–Jacobi predicate, including its extended-real inequality at zero density.

```lean
theorem strongSolution_hjb_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    IsStrongSolution_HJB V H (gradientRep hcong w) (densityRep hcong w)
      (valueRep hcong w)
```

## `hjb_complementarity_of_weak_vi`

The density times the residual, read as zero off positive density, is integrable, vanishes almost everywhere, and has integral zero.

```lean
theorem hjb_complementarity_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    let f : Field d := fun x => if 0 < densityRep hcong w x then
      densityRep hcong w x * (valueRep hcong w x +
        H x (gradientRep hcong w x) (densityRep hcong w x) - V x) else 0
    Integrable f (cubeMeasure d) ∧ (∀ᵐ x ∂cubeMeasure d, f x = 0) ∧
      (∫ x, f x ∂cubeMeasure d) = 0
```

