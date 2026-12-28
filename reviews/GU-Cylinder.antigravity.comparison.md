# Independent comparison for `GU-Cylinder`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026) (`main.tex`, line 205), the space-time domain is the open cylinder $Q := (0, T) \times \mathbb{T}^d$ with time horizon $T > 0$ and $d$-dimensional torus $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$. Functions on $Q$ are scalar or vector fields of $(t, x) \in (0, T) \times \mathbb{T}^d$, periodic in the space variable $x$ only, integrated with respect to product Lebesgue measure on $(0, T) \times [0, 1)^d$.

## Five definition checks

1. **Body:**
   - `SpaceTime d := ℝ × Point d` (time first, space second),
   - `STField d := SpaceTime d → ℝ`,
   - `STGradient d := SpaceTime d → Point d`,
   - `IsPeriodicInSpace f := ∀ k : Fin d → ℤ, ∀ (t : ℝ) (x : Point d), f (t, x + fun i => (k i : ℝ)) = f (t, x)`,
   - `cylinder T d := Set.Ioo (0 : ℝ) T ×ˢ UnitCube d` ($(0, T) \times [0, 1)^d$),
   - `cylMeasure T d := volume.restrict (cylinder T d)` (product Lebesgue measure restricted to $Q$).
   All six definitions match $Q = (0, T) \times \mathbb{T}^d$ exactly.
2. **Carrier and type:** `SpaceTime d`, `STField d`, `STGradient d` are `Type`; `IsPeriodicInSpace` is a `Prop` polymorphic in `{X : Type*}`; `cylinder T d : Set (SpaceTime d)`; `cylMeasure T d : Measure (SpaceTime d)`.
3. **Well-definedness independent of representatives:** `UnitCube d = [0, 1)^d` is a measurable fundamental domain for $\mathbb{T}^d$, so for spatially periodic functions, integrals on `cylMeasure T d` agree with integrals on $(0, T) \times \mathbb{T}^d$. Using the open interval `Set.Ioo 0 T` ensures the time-derivative measure in `BV(Q)` does not charge $t = 0$ or $t = T$.
4. **Characterization vs. mere consistency:** Exact formalization of the space-time cylinder $Q = (0, T) \times \mathbb{T}^d$, its measure, and spatial periodicity.
5. **Arbitrary choice and junk values:** No `Classical.choose` and no junk values. For $T \le 0$, `cylinder T d` is empty (`Set.Ioo 0 T = ∅`), which Fidelity documents and `ProblemSetting` excludes via $0 < T$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(d : ℕ)` in `SpaceTime`, `STField`, `STGradient`, `cylinder`, `cylMeasure`, and `{d : ℕ}` in `IsPeriodicInSpace` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `{X : Type*}` in `IsPeriodicInSpace` | typing | Codomain type of a spatially periodic function. |
| `(f : SpaceTime d → X)` in `IsPeriodicInSpace` | source | Space-time function tested for $\mathbb{Z}^d$-periodicity in $x$. |
| `(T : ℝ)` in `cylinder` and `cylMeasure` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |

## Note vs. Lean check

The note accurately describes all six declarations (`SpaceTime`, `STField`, `STGradient`, `IsPeriodicInSpace`, `cylinder`, `cylMeasure`), the open time interval $(0, T)$, and the free real $T$ (with $T > 0$ enforced in `GU-Problem-Setting`). No discrepancies found.
