# Proposal for ABGU-REFERENCE-POTENTIAL

Source: A. Almadeh, T. Bakaryan, D. Gomes, and M. Üçer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`), `defining phi^0` (line 319), Assumption 2 (`assump:positivity`, line 465) and the remark following it (lines 468–489), Definition 1.4 (`def:weak_solution`, line 373), and Lemma 2.4 boundary computations (lines 553–570).

Module: `Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential` (namespace `RankingMFPChallenge`).

---

## 1. Geometry of the Rectangle and Its Boundary

### `uniqueDiffOn_closedRect_of_pos`
- **Readable statement:** When $T > 0$, the closed rectangle $[0, T] \times [0, 1]$ has unique derivatives (`UniqueDiffOn`).
- **Exact Lean signature:**
```lean
theorem uniqueDiffOn_closedRect_of_pos {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (closedRect T)
```

### `mem_boundaryRect_iff`
- **Paper reference:** `defining phi^0` (line 319) and lines 553–568.
- **Readable statement:** A point $z = (t, x) \in [0, T] \times [0, 1]$ lies in $\partial\Omega = \text{boundaryRect } T$ if and only if $t = 0 \lor t = T \lor x = 0 \lor x = 1$.
- **Exact Lean signature:**
```lean
theorem mem_boundaryRect_iff {T : ℝ} {z : SpaceTime} (hz : z ∈ closedRect T) :
    z ∈ boundaryRect T ↔ z.1 = 0 ∨ z.1 = T ∨ z.2 = 0 ∨ z.2 = 1
```

### `boundaryRect_eq_union`
- **Paper reference:** `defining phi^0` (line 319) and lines 553–568.
- **Readable statement:** For $T > 0$, `boundaryRect T` is the union of the four sides $\{0\} \times [0, 1]$, $\{T\} \times [0, 1]$, $[0, T] \times \{0\}$, and $[0, T] \times \{1\}$.
- **Exact Lean signature:**
```lean
theorem boundaryRect_eq_union {T : ℝ} (hT : 0 < T) :
    boundaryRect T =
      ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) ∪ ({T} ×ˢ Icc (0 : ℝ) 1) ∪
      (Icc (0 : ℝ) T ×ˢ {(0 : ℝ)}) ∪ (Icc (0 : ℝ) T ×ˢ {(1 : ℝ)})
```

---

## 2. Regularity and Partial Derivatives of `phi0`

### `contDiffOn_phi0`
- **Paper reference:** `defining phi^0` (line 319), Assumption 2 (line 465).
- **Readable statement:** Under Assumption 2 (`HypothesisData m₀ mT`), the reference potential $\varphi^0$ is $C^2$ on $\overline{\Omega} = [0, T] \times [0, 1]$.
- **Exact Lean signature:**
```lean
theorem contDiffOn_phi0 {T : ℝ} {m₀ mT : ℝ → ℝ} (hdata : HypothesisData m₀ mT) :
    ContDiffOn ℝ 2 (phi0 T m₀ mT) (closedRect T)
```

### `partialX_phi0`
- **Paper reference:** `defining phi^0` (line 319), remark after Assumption 2 (lines 472–477).
- **Readable statement:** On $\overline{\Omega}$ with $T > 0$, $\varphi^0_x(t, x) = \frac{T - t}{T} m_0(x) + \frac{t}{T} m_T(x)$.
- **Exact Lean signature:**
```lean
theorem partialX_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialX T (phi0 T m₀ mT) z = (T - z.1) / T * m₀ z.2 + z.1 / T * mT z.2
```

### `partialT_phi0`
- **Paper reference:** `defining phi^0` (line 319), lines 553–570.
- **Readable statement:** On $\overline{\Omega}$ with $T > 0$, $\varphi^0_t(t, x) = \frac{1}{T}\left(\int_0^x m_T(y)\,dy - \int_0^x m_0(y)\,dy\right)$.
- **Exact Lean signature:**
```lean
theorem partialT_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialT T (phi0 T m₀ mT) z =
      ((∫ y in (0 : ℝ)..z.2, mT y) - ∫ y in (0 : ℝ)..z.2, m₀ y) / T
```

---

## 3. Positivity and Uniform Bounds on `partialX (phi0)`

### `partialX_phi0_pos`
- **Paper reference:** Remark after Assumption 2 (lines 472–477).
- **Readable statement:** $\varphi^0_x(t, x) > 0$ at every $(t, x) \in \overline{\Omega}$.
- **Exact Lean signature:**
```lean
theorem partialX_phi0_pos {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {z : SpaceTime} (hz : z ∈ closedRect T) :
    0 < partialX T (phi0 T m₀ mT) z
```

### `partialX_phi0_bounds`
- **Paper reference:** Remark after Assumption 2 (lines 472–477).
- **Readable statement:** There exist constants $c > 0$ and $C$ such that $c \le \varphi^0_x(t, x) \le C$ for all $(t, x) \in \overline{\Omega}$.
- **Exact Lean signature:**
```lean
theorem partialX_phi0_bounds {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) :
    ∃ c C : ℝ, 0 < c ∧
      ∀ z ∈ closedRect T,
        c ≤ partialX T (phi0 T m₀ mT) z ∧ partialX T (phi0 T m₀ mT) z ≤ C
```

---

## 4. Boundary Values and Admissibility

### `phi0_at_zero_x`, `phi0_at_one_x`, `phi0_at_zero_t`, `phi0_at_T_t`
- **Paper reference:** `defining phi^0` (line 319), lines 555–568.
- **Readable statement:** $\varphi^0(t, 0) = 0$, $\varphi^0(t, 1) = 1$, $\varphi^0(0, x) = \int_0^x m_0(y)\,dy$, and $\varphi^0(T, x) = \int_0^x m_T(y)\,dy$.
- **Exact Lean signatures:**
```lean
theorem phi0_at_zero_x (T : ℝ) (m₀ mT : ℝ → ℝ) (t : ℝ) :
    phi0 T m₀ mT (t, 0) = 0

theorem phi0_at_one_x {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) (t : ℝ) :
    phi0 T m₀ mT (t, 1) = 1

theorem phi0_at_zero_t {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) (x : ℝ) :
    phi0 T m₀ mT (0, x) = ∫ y in (0 : ℝ)..x, m₀ y

theorem phi0_at_T_t {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) (x : ℝ) :
    phi0 T m₀ mT (T, x) = ∫ y in (0 : ℝ)..x, mT y
```

### `partialT_phi0_at_zero_x` and `partialT_phi0_at_one_x`
- **Paper reference:** Lines 564–570.
- **Readable statement:** For $t \in [0, T]$, $\varphi^0_t(t, 0) = 0$ and $\varphi^0_t(t, 1) = 0$.
- **Exact Lean signatures:**
```lean
theorem partialT_phi0_at_zero_x {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    partialT T (phi0 T m₀ mT) (t, 0) = 0

theorem partialT_phi0_at_one_x {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    partialT T (phi0 T m₀ mT) (t, 1) = 0
```

### `isTestPotential_phi0`
- **Paper reference:** Definition 1.4 (`def:weak_solution`, line 373).
- **Readable statement:** Under Assumption 2 and $T > 0$, $\varphi^0$ is an admissible test potential (`IsTestPotential T m₀ mT (phi0 T m₀ mT)`).
- **Exact Lean signature:**
```lean
theorem isTestPotential_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) :
    IsTestPotential T m₀ mT (phi0 T m₀ mT)
```
