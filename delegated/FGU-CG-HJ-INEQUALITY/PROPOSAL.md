# Congestion Hamilton–Jacobi inequality: statement inventory

All declarations are in `Papers.FerreiraGomesUcer2025.Congestion`. The signatures
below are the exact implemented interfaces. Every listed declaration is proved;
no pending statement is represented by an axiom or placeholder. The scalar
residual is instantiated by `fun a => u x + H x (Du x) a - V x`.

The only new definition is `minimalCorrection`. The construction reuses the
existing product space, representatives, truncation bridge, and `SimplePower.Hfin`.
Scalar hypotheses in intermediate lemmas are discharged from the original
congestion and monotonicity hypotheses in the final weak-VI theorems.

## Clarifications to the task

- Measurability means `AEStronglyMeasurable` on the cube: the structural assumptions
  hold almost everywhere, and the raw infimum need not be globally Borel measurable
  on the exceptional set. Rational strict sublevels prove the required property.
- The zero-density upper bound alone is insufficient to justify the integral limit.
  The congestion lower bound also gives `δ * (u - V - 2*C) ≤ δ * G(δ)` for
  `0 < δ ≤ 1`. Both bounds prove convergence to zero. No hypothesis was added.
- A positive trial density gives the correction bound directly. Consequently the
  bound is independent of the nonnegative level `k`. On strict density increase,
  the maximum bound reduces to the task's stated growth bound.
- At zero correction the energy estimate uses the sublevel property at density
  one. It never evaluates the Hamiltonian at density zero.
- The final results allow arbitrary real `ε`, since every test keeps the value
  function fixed and the regularizer cancels.

## Outcomes

`minimalCorrection_eq_of_weak_vi` proves equality of every positive-level correction
with the solution density. `hjb_inequality_of_weak_vi` gives the challenge's `WithTop`
inequality including zero density. `hjb_inequality_pos_of_weak_vi` gives the real
positive-density version. `regularity_of_weak_vi` gives both dual-density `MemLp`
properties and identifies `Hext` with a real value almost everywhere.

## Correction.lean

### `minimalCorrection`

The smallest nonnegative density above `m` at residual level at most `k`.
Nonemptiness is established separately; no boundary value of `g` is used.

```lean
noncomputable def minimalCorrection (g : ℝ → ℝ) (m k : ℝ) : ℝ
```

### `le_minimalCorrection`

The correction dominates the original density whenever its defining set is nonempty.

```lean
theorem le_minimalCorrection {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ m ≤ a ∧ g a ≤ k}.Nonempty) :
    m ≤ minimalCorrection g m k
```

### `minimalCorrection_nonneg`

Positive sublevel sets have nonnegative infimum.

```lean
theorem minimalCorrection_nonneg {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ m ≤ a ∧ g a ≤ k}.Nonempty) :
    0 ≤ minimalCorrection g m k
```

### `minimalCorrection_le_of_mem`

Every admissible positive density bounds the correction from above.

```lean
theorem minimalCorrection_le_of_mem {g : ℝ → ℝ} {m k a : ℝ}
    (ha : 0 < a) (hma : m ≤ a) (hga : g a ≤ k) :
    minimalCorrection g m k ≤ a
```

### `sublevel_of_minimalCorrection_lt`

Every positive density strictly above the correction is in the residual sublevel set.

```lean
theorem sublevel_of_minimalCorrection_lt {g : ℝ → ℝ} {m k a : ℝ}
    (hne : {b : ℝ | 0 < b ∧ m ≤ b ∧ g b ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) (ha : 0 < a)
    (hlt : minimalCorrection g m k < a) : m ≤ a ∧ g a ≤ k
```

### `minimalCorrection_le_iff`

Positive sublevel sets are exactly the positive upper bounds of the correction.

```lean
theorem minimalCorrection_le_iff {g : ℝ → ℝ} {m k a : ℝ}
    (hne : {b : ℝ | 0 < b ∧ m ≤ b ∧ g b ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) (hcont : ContinuousOn g (Ioi 0))
    (ha : 0 < a) : minimalCorrection g m k ≤ a ↔ m ≤ a ∧ g a ≤ k
```

### `minimalCorrection_eq_level`

A strict density increase puts the residual exactly at the prescribed level.

```lean
theorem minimalCorrection_eq_level {g : ℝ → ℝ} {m k : ℝ}
    (hm : 0 ≤ m)
    (hne : {a : ℝ | 0 < a ∧ m ≤ a ∧ g a ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) (hcont : ContinuousOn g (Ioi 0))
    (hlt : m < minimalCorrection g m k) : g (minimalCorrection g m k) = k
```

### `hamiltonian_sublevel_nonempty`

The upper congestion estimate makes every residual sublevel set nonempty.

```lean
theorem hamiltonian_sublevel_nonempty {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (p : Point d) (m u V k : ℝ),
      {a : ℝ | 0 < a ∧ m ≤ a ∧ u + H x p a - V ≤ k}.Nonempty
```

### `minimalCorrection_lt_iff_rat`

Rational positive sublevels determine every strict sublevel of the correction.

```lean
theorem minimalCorrection_lt_iff_rat {g : ℝ → ℝ} {m k a : ℝ}
    (hne : {b : ℝ | 0 < b ∧ m ≤ b ∧ g b ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) :
    minimalCorrection g m k < a ↔
      ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < a ∧ m ≤ (q : ℝ) ∧ g q ≤ k
```

### `aestronglyMeasurable_minimalCorrection`

The minimal correction is almost everywhere measurable from measurable positive slices.

```lean
theorem aestronglyMeasurable_minimalCorrection {d : ℕ}
    {g : Point d → ℝ → ℝ} {m : Field d} {k : ℝ}
    (hm : AEMeasurable m (cubeMeasure d))
    (hg : ∀ a : ℝ, 0 < a → AEMeasurable (fun x => g x a) (cubeMeasure d))
    (hne : ∀ᵐ x ∂cubeMeasure d,
      {a : ℝ | 0 < a ∧ m x ≤ a ∧ g x a ≤ k}.Nonempty)
    (hanti : ∀ᵐ x ∂cubeMeasure d, AntitoneOn (g x) (Ioi 0)) :
    AEStronglyMeasurable (fun x => minimalCorrection (g x) (m x) k)
      (cubeMeasure d)
```

### `aestronglyMeasurable_hamiltonian_correction`

The residual correction is measurable under the original standing assumptions.

```lean
theorem aestronglyMeasurable_hamiltonian_correction {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} (k : ℝ)
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hu : AEStronglyMeasurable u (cubeMeasure d))
    (hV : AEStronglyMeasurable V (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d)) :
    AEStronglyMeasurable (fun x =>
      minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (cubeMeasure d)
```

### `correction_trial_bound`

An explicit positive trial density has nonpositive residual.

```lean
theorem correction_trial_bound {g : ℝ → ℝ} {α β τ C a A : ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hC : 0 < C) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hu : ∀ r : ℝ, 0 < r →
      g r ≤ A + C * (1 / r + 1 / r ^ τ) *
        (a ^ (α * (1 + τ / β)) + 1) - r ^ β / C) :
    let D := max 1 (max ((2 * C) ^ (1 / β))
      ((8 * C ^ 2) ^ (1 / (β + τ))))
    let R := D * (a ^ (α / β) + A ^ (1 / β) + 1)
    0 < D ∧ 0 < R ∧ g R ≤ 0
```

### `minimalCorrection_le_growth`

The correction is bounded by the old density or an explicit growth threshold.

```lean
theorem minimalCorrection_le_growth {g : ℝ → ℝ} {α β τ C a A m k : ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hC : 0 < C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hanti : AntitoneOn g (Ioi 0))
    (hu : ∀ r : ℝ, 0 < r →
      g r ≤ A + C * (1 / r + 1 / r ^ τ) *
        (a ^ (α * (1 + τ / β)) + 1) - r ^ β / C) :
    let D := max 1 (max ((2 * C) ^ (1 / β))
      ((8 * C ^ 2) ^ (1 / (β + τ))))
    minimalCorrection g m k ≤
      max m (D * (a ^ (α / β) + A ^ (1 / β) + 1))
```

### `hamiltonian_correction_bound`

A single constant bounds every nonnegative-level Hamiltonian correction.

```lean
theorem hamiltonian_correction_bound {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ x ∂cubeMeasure d,
      ∀ (p : Point d) (m u V k : ℝ), 0 ≤ k →
        minimalCorrection (fun a => u + H x p a - V) m k ≤
          max m (D * (‖p‖ ^ (hcong.α / hcong.β) +
            (|u| + |V|) ^ (1 / hcong.β) + 1))
```

### `memLp_of_correction_bound`

The correction growth exponents give exactly the required density integrability.

```lean
theorem memLp_of_correction_bound {d : ℕ} {α β D : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hD : 0 ≤ D)
    {m u V μ : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar α β)) (cubeMeasure d))
    (hμ : AEStronglyMeasurable μ (cubeMeasure d))
    (hμ0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ μ x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, μ x ≤ max (m x)
      (D * (‖Du x‖ ^ (α / β) + (|u x| + |V x|) ^ (1 / β) + 1))) :
    MemLp μ (ENNReal.ofReal (betaBar β)) (cubeMeasure d)
```

### `memLp_hamiltonian_correction`

The Hamiltonian correction belongs to the original density space.

```lean
theorem memLp_hamiltonian_correction {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    MemLp (fun x => minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d)
```

### `weightedEnergy_le_of_sublevels`

Positive residual sublevels control the weighted momentum energy also at density zero.
At zero density the proof uses the lower growth estimate at density one.

```lean
theorem weightedEnergy_le_of_sublevels {H : ℝ → ℝ} {β τ C k m u V P : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (hk : 0 ≤ k) (hm : 0 ≤ m) (hP : 0 ≤ P)
    (hlower : ∀ a : ℝ, 0 < a →
      (1 / C) * (1 / (a ^ τ + 1)) * P - C * (a ^ β + 1) ≤ H a)
    (hupper : ∀ a : ℝ, 0 < a → m ≤ a → u + H a - V ≤ k) :
    P / (m ^ τ + 1) ≤ 2 * C * (k + |u| + |V| + C * (m ^ β + 2))
```

### `memLp_weightedEnergy_correction`

The corrected weighted momentum energy has the dual density exponent,
including on the set where the correction vanishes.

```lean
theorem memLp_weightedEnergy_correction {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    let μ : Field d := fun x =>
      minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
    MemLp (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (μ x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)
```

### `exists_correction_truncation`

Every positive truncation of the correction is represented by an admissible
pair with precisely the original value function.

```lean
theorem exists_correction_truncation {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) (w : X hcong)
    {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∃ v ∈ Kc hcong, v.2 = w.2 ∧ densityRep hcong v =ᵐ[cubeMeasure d]
      (fun x => max (minimalCorrection
        (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
        (densityRep hcong w x) k) δ)
```

### `exists_correction_majorant`

All positive correction truncations up to one have a common integrable
majorant for their density-test residual.

```lean
theorem exists_correction_majorant {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    let μ : Field d := fun x =>
      minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
    ∃ bound : Field d, Integrable bound (cubeMeasure d) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᵐ x ∂cubeMeasure d,
        ‖(u x + H x (Du x) (max (μ x) δ) - V x) * (max (μ x) δ - m x)‖ ≤
          bound x
```

## HJInequality.lean

### `hext_eq_coe_Hfin_of_bddAbove`

A bounded antitone Hamiltonian has the finite extension already defined for
simple-power growth; the identification needs no simple-power growth assumption.

```lean
theorem hext_eq_coe_Hfin_of_bddAbove {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d)
    (ha : AntitoneOn (H x p) (Ioi 0)) (hb : BddAbove (H x p '' Ioi 0)) (m : ℝ) :
    Hext H x p m = (SimplePower.Hfin H x p m : WithTop ℝ)
```

### `hext_eq_coe_Hfin_and_le_of_density_bounds`

Bounds above the given nonnegative density yield a finite extended value and
the same upper bound, including at zero density.

```lean
theorem hext_eq_coe_Hfin_and_le_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d) {m b : ℝ}
    (hm : 0 ≤ m) (ha : AntitoneOn (H x p) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → m ≤ a → H x p a ≤ b) :
    Hext H x p m = (SimplePower.Hfin H x p m : WithTop ℝ) ∧
      SimplePower.Hfin H x p m ≤ b
```

### `tendsto_hamiltonian_truncation_of_density_bounds`

Positive density truncations converge to the finite Hamiltonian whenever the
positive-density values above the original density have a finite bound.

```lean
theorem tendsto_hamiltonian_truncation_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d) {m b : ℝ}
    (hm : 0 ≤ m) (ha : AntitoneOn (H x p) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → m ≤ a → H x p a ≤ b) :
    Tendsto (fun δ : ℝ => H x p (max m δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (SimplePower.Hfin H x p m))
```

### `aestronglyMeasurable_Hfin_of_density_bounds`

The finite extension along measurable fields is measurable when the needed
upper bound holds only at the chosen momentum and above the chosen density.

```lean
theorem aestronglyMeasurable_Hfin_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) {m b : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ b x) :
    AEStronglyMeasurable (fun x => SimplePower.Hfin H x (Du x) (m x))
      (cubeMeasure d)
```

### `hamiltonian_fin_lower_of_density_bounds`

The literal congestion lower bound passes to the finite value at zero density
where a finite upper bound has been established along the chosen fields.

```lean
theorem hamiltonian_fin_lower_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m b : Field d} {Du : Gradient d}
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ b x) :
    ∀ᵐ x ∂cubeMeasure d,
      (1 / hcong.C) * (1 / (m x ^ hcong.τ + 1)) *
        ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) -
          hcong.C * (m x ^ hcong.β + 1) ≤
            SimplePower.Hfin H x (Du x) (m x)
```

### `memLp_Hfin_of_density_bounds`

A Hamilton–Jacobi upper bound above the density puts the finite Hamiltonian
in the dual density space, including on the zero-density set.

```lean
theorem memLp_Hfin_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    MemLp (fun x => SimplePower.Hfin H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)
```

### `memLp_weightedEnergy_of_density_bounds`

The same upper bound and the congestion lower bound give the extra weighted
momentum integrability needed by the congestion domain.

```lean
theorem memLp_weightedEnergy_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    MemLp (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (m x ^ hcong.τ + 1)) (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)
```

### `hext_le_of_reciprocal_density_bounds`

Countably many reciprocal residual bounds imply the exact extended-real
Hamilton–Jacobi inequality, with a finite value at zero density as well.

```lean
theorem hext_le_of_reciprocal_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d) {m u V : ℝ}
    (hm : 0 ≤ m) (ha : AntitoneOn (H x p) (Ioi 0))
    (hb : ∀ n : ℕ, ∀ a : ℝ, 0 < a → m ≤ a →
      u + H x p a - V ≤ 1 / ((n : ℝ) + 1)) :
    Hext H x p m = (SimplePower.Hfin H x p m : WithTop ℝ) ∧
      Hext H x p m ≤ ((V - u : ℝ) : WithTop ℝ)
```

### `hext_inequality_of_minimalCorrection_eq`

If all reciprocal-level minimal corrections equal the original density, the
extended Hamiltonian is finite and satisfies the Hamilton–Jacobi inequality.

```lean
theorem hext_inequality_of_minimalCorrection_eq {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hcorr : ∀ n : ℕ, (fun x => minimalCorrection
      (fun a => u x + H x (Du x) a - V x) (m x) (1 / ((n : ℝ) + 1)))
        =ᵐ[cubeMeasure d] m) :
    ∀ᵐ x ∂cubeMeasure d,
      Hext H x (Du x) (m x) = (SimplePower.Hfin H x (Du x) (m x) : WithTop ℝ) ∧
      Hext H x (Du x) (m x) ≤ ((V x - u x : ℝ) : WithTop ℝ)
```

### `truncated_residual_tendsto`

The truncated residual product has the correction-gap limit. At zero
density both a lower and an upper bound are used to prove convergence.

```lean
theorem truncated_residual_tendsto {g : ℝ → ℝ} {m μ k L : ℝ}
    (hm : 0 ≤ m) (hμ : m ≤ μ)
    (hupper : ∀ a : ℝ, 0 < a → μ ≤ a → g a ≤ k)
    (hlower : ∀ a : ℝ, 0 < a → a ≤ 1 → L ≤ g a)
    (hlevel : m < μ → g μ = k) :
    Tendsto (fun δ : ℝ => g (max μ δ) * (max μ δ - m))
      (𝓝[>] (0 : ℝ)) (𝓝 (k * (μ - m)))
```

### `minimalCorrection_residual_tendsto`

The actual congestion correction has the required residual-product limit,
including where the correction and the original density both vanish.

```lean
theorem minimalCorrection_residual_tendsto {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) (k : ℝ) :
    ∀ᵐ x ∂cubeMeasure d,
      let μ := minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
      Tendsto (fun δ : ℝ => (u x + H x (Du x) (max μ δ) - V x) *
        (max μ δ - m x)) (𝓝[>] (0 : ℝ)) (𝓝 (k * (μ - m x)))
```

### `density_eq_of_dominated_tests`

Dominated convergence turns nonpositive test integrals into equality of a
density and its nonnegative correction. Integrability of the gap is explicit.

```lean
theorem density_eq_of_dominated_tests {d : ℕ} {m μ : Field d} {k : ℝ}
    (hk : 0 < k)
    (hgap : Integrable (fun x => μ x - m x) (cubeMeasure d))
    (horder : ∀ᵐ x ∂cubeMeasure d, m x ≤ μ x)
    {F : ℕ → Field d} {bound : Field d}
    (hF : ∀ n, AEStronglyMeasurable (F n) (cubeMeasure d))
    (hbound : Integrable bound (cubeMeasure d))
    (hdom : ∀ n, ∀ᵐ x ∂cubeMeasure d, ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂cubeMeasure d,
      Tendsto (fun n => F n x) atTop (𝓝 (k * (μ x - m x))))
    (htest : ∀ n, (∫ x, F n x ∂cubeMeasure d) ≤ 0) :
    μ =ᵐ[cubeMeasure d] m
```

### `same_value_density_test`

A weak variational test with the same value function has an integrable
density residual and nonpositive integral. The regularization parameter cancels.

```lean
theorem same_value_density_test {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w v : X hcong} (hv : v ∈ Kc hcong) (hvalue : v.2 = w.2)
    (hvi : ∀ z ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV ε z (z - w)) :
    let f : Field d := fun x => (valueRep hcong w x +
      H x (gradientRep hcong w x) (densityRep hcong v x) - V x) *
        (densityRep hcong v x - densityRep hcong w x)
    Integrable f (cubeMeasure d) ∧ (∫ x, f x ∂cubeMeasure d) ≤ 0
```

### `minimalCorrection_eq_of_weak_vi`

A weak variational solution equals each of its positive-level minimal corrections.

```lean
theorem minimalCorrection_eq_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k : ℝ} (hk : 0 < k) :
    (fun x => minimalCorrection
      (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
      (densityRep hcong w x) k) =ᵐ[cubeMeasure d] densityRep hcong w
```

### `hamiltonian_density_bounds_of_weak_vi`

The weak inequality bounds the Hamiltonian at every positive density above the solution.

```lean
theorem hamiltonian_density_bounds_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → densityRep hcong w x ≤ a →
      H x (gradientRep hcong w x) a ≤ V x - valueRep hcong w x
```

### `hjb_inequality_of_weak_vi`

The challenge's Hamilton–Jacobi inequality holds also on the zero-density set.

```lean
theorem hjb_inequality_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d,
      Hext H x (gradientRep hcong w x) (densityRep hcong w x) ≤
        ((V x - valueRep hcong w x : ℝ) : WithTop ℝ)
```

### `hjb_inequality_pos_of_weak_vi`

At positive solution density the real Hamilton–Jacobi residual is nonpositive.

```lean
theorem hjb_inequality_pos_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hcong w x → valueRep hcong w x +
      H x (gradientRep hcong w x) (densityRep hcong w x) - V x ≤ 0
```

### `regularity_of_weak_vi`

A weak solution has dual-density weighted energy and finite Hamiltonian regularity.

```lean
theorem regularity_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) ∧
    MemLp (fun x => SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) ∧
    (∀ᵐ x ∂cubeMeasure d,
      Hext H x (gradientRep hcong w x) (densityRep hcong w x) =
        (SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x) : WithTop ℝ))
```
