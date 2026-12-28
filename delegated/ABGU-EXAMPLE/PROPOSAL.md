# Proposal for ABGU-EXAMPLE

Source: A. Almadeh, T. Bakaryan, D. Gomes, and M. Üçer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`), Example 2.5 (`ex:smooth_construction`, lines 677–808), stationary instance.

Module: `Papers.AlmadehBakaryanGomesUcer2026.Example` (namespace `RankingMFPChallenge`).

---

## 1. Main Target Theorem: `RankingMFPChallenge.Theorems.example_stationary` (and `RankingMFPChallenge.example_stationary`)

- **Paper reference:** Example 2.5 (`ex:smooth_construction`), stationary instance, lines 677–808.
- **Readable statement:** For $T = 1$, $H(x, p) = \frac{p^2}{2} + \frac{(8 - 3x)x}{5}$, and $m_0(x) = m_T(x) = \frac{8}{5} - \frac{6}{5}x$, Assumptions 1 and 2 (`HypothesisH` and `HypothesisData`) hold, and $\varphi(t, x) = \frac{(8 - 3x)x}{5}$ is a classical solution of the associated problem (`IsClassicalPotential`).
- **Exact Lean signature:**
```lean
theorem example_stationary :
    HypothesisH exampleH (fun _ p => p) ∧ HypothesisData exampleDensity exampleDensity ∧
      IsClassicalPotential 1 exampleH exampleDensity exampleDensity
        (fun z => (8 - 3 * z.2) * z.2 / 5)

theorem Theorems.example_stationary :
    HypothesisH exampleH (fun _ p => p) ∧ HypothesisData exampleDensity exampleDensity ∧
      IsClassicalPotential 1 exampleH exampleDensity exampleDensity
        (fun z => (8 - 3 * z.2) * z.2 / 5)
```

---

## 2. Supporting Lemmas (Mirroring the Steps of Example 2.5)

### `exampleH_hypothesisH`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 678–689 and 805–808.
- **Readable statement:** $H(x, p) = \frac{p^2}{2} + \frac{(8 - 3x)x}{5}$ satisfies Assumption 1 (`assump:H`) with $D_p H(x, p) = p$.
- **Exact Lean signature:**
```lean
theorem exampleH_hypothesisH : HypothesisH exampleH (fun _ p => p)
```

### `exampleDensity_integral`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 791–798.
- **Readable statement:** $\int_0^x \left(\frac{8}{5} - \frac{6}{5}y\right)\,dy = \frac{(8 - 3x)x}{5}$ for all $x \in \mathbb{R}$.
- **Exact Lean signature:**
```lean
theorem exampleDensity_integral (x : ℝ) :
    ∫ y in (0 : ℝ)..x, exampleDensity y = (8 - 3 * x) * x / 5
```

### `exampleDensity_hypothesisData`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 747–768 and 791–798.
- **Readable statement:** $m_0(x) = m_T(x) = \frac{8}{5} - \frac{6}{5}x$ satisfies Assumption 2 (`assump:positivity`).
- **Exact Lean signature:**
```lean
theorem exampleDensity_hypothesisData :
    HypothesisData exampleDensity exampleDensity
```

### `lagrangian_exampleH`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 717–724.
- **Readable statement:** The Legendre transform of `exampleH` is $L(x, v) = \frac{v^2}{2} - \frac{(8 - 3x)x}{5}$.
- **Exact Lean signature:**
```lean
theorem lagrangian_exampleH (x v : ℝ) :
    lagrangian exampleH x v = v ^ 2 / 2 - (8 - 3 * x) * x / 5
```

### `DvL_exampleH`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 725–729.
- **Readable statement:** $D_v L(x, v) = v$ for `exampleH`.
- **Exact Lean signature:**
```lean
theorem DvL_exampleH (x v : ℝ) : DvL exampleH x v = v
```

### `uniqueDiffOn_closedRect`
- **Readable statement:** The closed rectangle $[0, T] \times [0, 1]$ has unique derivatives (`UniqueDiffOn`) whenever $T > 0$.
- **Exact Lean signature:**
```lean
theorem uniqueDiffOn_closedRect {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (closedRect T)
```

### `partialT_examplePhi` and `partialX_examplePhi`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 791–800.
- **Readable statement:** On $[0, 1] \times [0, 1]$, $\varphi_t(t, x) = 0$ and $\varphi_x(t, x) = \frac{8 - 6x}{5}$ for $\varphi(t, x) = \frac{(8 - 3x)x}{5}$.
- **Exact Lean signature:**
```lean
theorem partialT_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    partialT 1 (fun w => (8 - 3 * w.2) * w.2 / 5) z = 0

theorem partialX_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    partialX 1 (fun w => (8 - 3 * w.2) * w.2 / 5) z = (8 - 6 * z.2) / 5
```

### `FjAlong_examplePhi` and `FmAlong_examplePhi`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 726–730 and 791–804.
- **Readable statement:** Along $\varphi(t, x) = \frac{(8 - 3x)x}{5}$ on $[0, 1] \times [0, 1]$, $F_j(x, -\varphi_t, \varphi_x) = 0$ and $F_m(x, -\varphi_t, \varphi_x) = -\frac{(8 - 3x)x}{5}$.
- **Exact Lean signature:**
```lean
theorem FjAlong_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    FjAlong 1 exampleH (fun w => (8 - 3 * w.2) * w.2 / 5) z = 0

theorem FmAlong_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    FmAlong 1 exampleH (fun w => (8 - 3 * w.2) * w.2 / 5) z =
      -((8 - 3 * z.2) * z.2 / 5)
```

### `phi0_exampleDensity`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 747–770.
- **Readable statement:** The reference potential $\varphi^0$ associated with $T = 1$ and $m_0 = m_T = \text{exampleDensity}$ equals $\frac{(8 - 3x)x}{5}$ everywhere.
- **Exact Lean signature:**
```lean
theorem phi0_exampleDensity (z : SpaceTime) :
    phi0 1 exampleDensity exampleDensity z = (8 - 3 * z.2) * z.2 / 5
```

### `examplePhi_isClassicalPotential`
- **Paper reference:** Example 2.5 (`ex:smooth_construction`), lines 731–808.
- **Readable statement:** $\varphi(t, x) = \frac{(8 - 3x)x}{5}$ satisfies `IsClassicalPotential 1 exampleH exampleDensity exampleDensity`.
- **Exact Lean signature:**
```lean
theorem examplePhi_isClassicalPotential :
    IsClassicalPotential 1 exampleH exampleDensity exampleDensity
      (fun z => (8 - 3 * z.2) * z.2 / 5)
```
