# Proposal for ABGU-LAGRANGIAN-PROPERTIES

Source: A. Almadeh, T. Bakaryan, D. Gomes, and M. Üçer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`), Remark 2.1 (`rem:Lagrangian`, lines 424–446), Lemma 2.2 (`lem:pers-mu`, lines 449–461), `non-sing pers func` (lines 326–330), the remark after Definition 1.4 (lines 393–398), and the pointwise monotonicity of `(F_j, F_m)` (lines 640–652, 1119–1134).

Namespace: `RankingMFPChallenge`.

---

## Module 1: `Papers.AlmadehBakaryanGomesUcer2026.Lagrangian`

### `lagrangian_attainment_unique`
- **Paper reference:** `Legendre trans` (line 263), `rem:Lagrangian` (lines 424–431).
- **Readable statement:** Under Assumption 1, for $x \in [0, 1]$ and $v \in \mathbb{R}$, the supremum defining $L(x, v)$ is bounded above and uniquely attained at the unique $p$ solving $D_p H(x, p) = -v$.
- **Exact Lean signature:**
```lean
theorem lagrangian_attainment_unique {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    BddAbove (Set.range fun p : ℝ => -(v * p) - H x p) ∧
      (∃! p : ℝ, DpH x p = -v) ∧
      ∀ p : ℝ, DpH x p = -v →
        IsGreatest (Set.range fun q : ℝ => -(v * q) - H x q) (-(v * p) - H x p) ∧
          lagrangian H x v = -(v * p) - H x p
```

### `contDiff_lagrangian_v` and `lagrangian_hasDerivAt`
- **Paper reference:** Remark 2.1 (`rem:Lagrangian`, lines 424–431).
- **Readable statement:** Under Assumption 1, for $x \in [0, 1]$, $L(x, \cdot)$ is $C^1$ on $\mathbb{R}$ and has derivative $D_v L(x, v)$ at every $v \in \mathbb{R}$.
- **Exact Lean signatures:**
```lean
theorem contDiff_lagrangian_v {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (lagrangian H x)

theorem lagrangian_hasDerivAt {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    HasDerivAt (lagrangian H x) (DvL H x v) v
```

### `DpH_neg_DvL`, `H_neg_DvL`, and `DvL_neg_DpH`
- **Paper reference:** `compos D_{v}L and D_{p}H` (lines 432–436), and Lemma 2.4 (line 588).
- **Readable statement:** For $x \in [0, 1]$ and $v, p \in \mathbb{R}$, $D_p H(x, -D_v L(x, v)) = -v$, $H(x, -D_v L(x, v)) = v D_v L(x, v) - L(x, v)$, and $D_v L(x, -D_p H(x, p)) = -p$.
- **Exact Lean signatures:**
```lean
theorem DpH_neg_DvL {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    DpH x (-(DvL H x v)) = -v

theorem H_neg_DvL {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    H x (-(DvL H x v)) = v * DvL H x v - lagrangian H x v

theorem DvL_neg_DpH {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    DvL H x (-(DpH x p)) = -p
```

### `lagrangian_strictConvexOn` and `lagrangian_strict_tangent_lt`
- **Paper reference:** Remark 2.1 (`rem:Lagrangian`, line 425), Theorem 1.2 (line 645).
- **Readable statement:** $L(x, \cdot)$ is strictly convex on $\mathbb{R}$ and satisfies the strict tangent inequality $L(x, v) + D_v L(x, v)(w - v) < L(x, w)$ for $w \ne v$.
- **Exact Lean signatures:**
```lean
theorem lagrangian_strictConvexOn {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    StrictConvexOn ℝ univ (lagrangian H x)

theorem lagrangian_strict_tangent_lt {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {v w : ℝ} (hwv : w ≠ v) :
    lagrangian H x v + DvL H x v * (w - v) < lagrangian H x w
```

### `contDiffOn_lagrangian` and `contDiffOn_DvL`
- **Paper reference:** Remark 2.1 (`rem:Lagrangian`, line 427).
- **Readable statement:** $(x, v) \mapsto L(x, v)$ and $(x, v) \mapsto D_v L(x, v)$ are $C^1$ on $[0, 1] \times \mathbb{R}$.
- **Exact Lean signatures:**
```lean
theorem contDiffOn_lagrangian {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (Function.uncurry (lagrangian H)) (Icc (0 : ℝ) 1 ×ˢ univ)

theorem contDiffOn_DvL {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (Function.uncurry (DvL H)) (Icc (0 : ℝ) 1 ×ˢ univ)
```

---

## Module 2: `Papers.AlmadehBakaryanGomesUcer2026.Perspective`

### `perspective_eq_mul_lagrangian`
- **Paper reference:** `non-sing pers func` (lines 326–330).
- **Readable statement:** For $x \in [0, 1]$ and $m > 0$, $F(x, j, m) = m\,L(x, j/m)$.
- **Exact Lean signature:**
```lean
theorem perspective_eq_mul_lagrangian {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    perspective H x j m = m * lagrangian H x (j / m)
```

### `hasFDerivAt_perspective_paper`
- **Paper reference:** Remark 2.1 (`eq:pers-derivatives`, lines 438–445).
- **Readable statement:** For $x \in [0, 1]$ and $m > 0$, $F_j(x, j, m)$ and $F_m(x, j, m)$ are the partial derivatives (and Fréchet derivative components) of $(j, m) \mapsto F(x, j, m)$.
- **Exact Lean signature:**
```lean
theorem hasFDerivAt_perspective_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    HasFDerivAt (fun p : ℝ × ℝ => perspective H x p.1 p.2)
      (Fj H x j m • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Fm H x j m • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (j, m) ∧
      HasDerivAt (fun j' : ℝ => perspective H x j' m) (Fj H x j m) j ∧
      HasDerivAt (fun m' : ℝ => perspective H x j m') (Fm H x j m) m
```

### `contDiffOn_Fj`, `contDiffOn_Fm`, `contDiffOn_perspective`, and `convexOn_perspective_paper`
- **Paper reference:** Remark 2.1 (`rem:Lagrangian`, line 446).
- **Readable statement:** $F_j$, $F_m$, and $F$ are $C^1$ on $[0, 1] \times \mathbb{R} \times (0, \infty)$, and $F(x, \cdot, \cdot)$ is jointly convex on $\mathbb{R} \times (0, \infty)$.
- **Exact Lean signatures:**
```lean
theorem contDiffOn_Fj {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => Fj H q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ)))

theorem contDiffOn_Fm {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => Fm H q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ)))

theorem contDiffOn_perspective {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => perspective H q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ)))

theorem convexOn_perspective_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (univ ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ => perspective H x p.1 p.2)
```

### `perspective_euler_paper`, `perspective_tangent_le_paper`, and `perspective_tangent_eq_iff_paper`
- **Paper reference:** Lemma 2.2 (`lem:pers-mu`, lines 449–461) and Theorem 1.2 (lines 641–650).
- **Readable statement:** Euler identity $F_j j + F_m m = F(x, j, m)$, linear minorant inequality $F_j(x, j, m) j_0 + F_m(x, j, m) m_0 \le F(x, j_0, m_0)$, and equality characterization $j/m = j_0/m_0$.
- **Exact Lean signatures:**
```lean
theorem perspective_euler_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    Fj H x j m * j + Fm H x j m * m = perspective H x j m

theorem perspective_tangent_le_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (j₀ : ℝ) {m₀ : ℝ}
    (hm : 0 < m) (hm₀ : 0 < m₀) :
    Fj H x j m * j₀ + Fm H x j m * m₀ ≤ perspective H x j₀ m₀

theorem perspective_tangent_eq_iff_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {j m j₀ m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀) :
    Fj H x j m * j₀ + Fm H x j m * m₀ = perspective H x j₀ m₀ ↔ j / m = j₀ / m₀
```

### `perspective_monotone_nonneg_paper` and `perspective_monotone_eq_zero_iff_paper`
- **Paper reference:** Theorem 1.2 (`uniq. assoc. prob.`, lines 640–652) and Proposition 3.14 (lines 1119–1134).
- **Readable statement:** Pointwise monotonicity $(F_j^1 - F_j^2)(j_1 - j_2) + (F_m^1 - F_m^2)(m_1 - m_2) \ge 0$, with equality iff $j_1 / m_1 = j_2 / m_2$.
- **Exact Lean signatures:**
```lean
theorem perspective_monotone_nonneg_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 ≤ (Fj H x j₁ m₁ - Fj H x j₂ m₂) * (j₁ - j₂) +
      (Fm H x j₁ m₁ - Fm H x j₂ m₂) * (m₁ - m₂)

theorem perspective_monotone_eq_zero_iff_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (Fj H x j₁ m₁ - Fj H x j₂ m₂) * (j₁ - j₂) +
        (Fm H x j₁ m₁ - Fm H x j₂ m₂) * (m₁ - m₂) = 0 ↔
      j₁ / m₁ = j₂ / m₂
```

### `Fm_zero_j` and `Fj_zero_j`
- **Paper reference:** Remark after Definition 1.4 (lines 393–398).
- **Readable statement:** $F_m(x, 0, m) = L(x, 0)$ and $F_j(x, 0, m) = D_v L(x, 0)$.
- **Exact Lean signatures:**
```lean
theorem Fm_zero_j (H : ℝ → ℝ → ℝ) (x m : ℝ) :
    Fm H x 0 m = lagrangian H x 0

theorem Fj_zero_j (H : ℝ → ℝ → ℝ) (x m : ℝ) :
    Fj H x 0 m = DvL H x 0
```
