Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, (2.2.1)–(2.2.2) and Definition 2.2.1, printed p. 12:

- For $0 \le t_1 \le t_2 \le \cdots \le t_k$, define $\nu_{t_1, \dots, t_k}$ on $\mathbb R^{nk}$ by
  $$\nu_{t_1, \dots, t_k}(F_1 \times \cdots \times F_k) = \int_{F_1 \times \cdots \times F_k} p(t_1, x, x_1) p(t_2 - t_1, x_1, x_2) \cdots p(t_k - t_{k-1}, x_{k-1}, x_k) \, dx_1 \cdots dx_k \quad (2.2.1)$$
  with the convention $p(0, x, y)\,dy = \delta_x(y)$.
- Brownian motion starting at $x$ satisfies (2.2.2):
  $$P^x(B_{t_1} \in F_1, \dots, B_{t_k} \in F_k) = \int_{F_1 \times \cdots \times F_k} p(t_1, x, x_1) \cdots p(t_k - t_{k-1}, x_{k-1}, x_k) \, dx_1 \cdots dx_k.$$

## Declaration

`Challenges.AnalysisBase.Stochastic.BrownianMotionTransition` states:

```lean
theorem IsPreBrownianMotion.measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hB : IsPreBrownianMotion B x P) {k : ℕ} {t : Fin (k + 1) → ℝ≥0}
    (ht : StrictMono t) (ht0 : t 0 = 0) {F : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hF : ∀ j, MeasurableSet (F j)) :
    P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
      ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
        (t j.succ - t j.castSucc : ℝ)
        ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j))
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | The stochastic process $(B_t)_{t \ge 0}$. |
| `{x : EuclideanSpace ℝ (Fin n)}` | source | Starting point $x \in \mathbb R^n$. |
| `{P : Measure Ω}` | source | The measure $P^x$ (automatically a probability measure by `Brownian-Motion-Start`). |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of Brownian motion: `B · i - x i` are independent real pre-Brownian motions. Ruling ST1 adopts this as the library definition and derives (2.2.2) as a theorem. |
| `{k : ℕ}` | source | Number of positive times $t_1, \dots, t_k$. |
| `{t : Fin (k + 1) → ℝ≥0}` | source | Times $t_0, t_1, \dots, t_k \ge 0$. |
| `ht : StrictMono t` | source | Strict ordering $t_0 < t_1 < \cdots < t_k$. Excludes ties $t_j = t_{j-1}$ where the book uses the singular convention $p(0, x_{j-1}, x_j)\,dx_j = \delta_{x_{j-1}}(x_j)$, which has no Lebesgue density; tie cases reduce to the strict case and `Brownian-Motion-Start`, as disclosed in the note. |
| `ht0 : t 0 = 0` | source | Sets $t_0 = 0$ so the first time difference is $t_1 - t_0 = t_1 > 0$. |
| `{F : Fin k → Set (EuclideanSpace ℝ (Fin n))}` | source | Target sets $F_1, \dots, F_k \subseteq \mathbb R^n$. |
| `hF : ∀ j, MeasurableSet (F j)` | standing | Borel measurability of $F_1, \dots, F_k$ in (2.2.1)–(2.2.2). |

## Conclusion and non-vacuity

- `(t j.succ - t j.castSucc : ℝ)` uses real subtraction (not truncated `ℝ≥0` subtraction) and is strictly positive since `ht : StrictMono t`.
- `Fin.cons x y j.castSucc` places $x_0 = x$ in the first factor $p(t_1, x, x_1)$ and $y_{j-1} = x_j$ in subsequent factors $p(t_{j+1} - t_j, x_j, x_{j+1})$.
- Because `transitionDensity` is strictly positive for positive time arguments, the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal` of the product agrees exactly with the book's Lebesgue integral over $F_1 \times \cdots \times F_k$.
- `volume` on `Fin k → EuclideanSpace ℝ (Fin n)` is Lebesgue measure on $(\mathbb R^n)^k$.
- Both edge cases `k = 0` (empty product, both sides equal $1$) and `n = 0` (subsingleton space) hold cleanly. No junk values enter because all time arguments to `transitionDensity` are strictly positive.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Finite-Dimensional-Laws.md` matches the Lean signature and clearly discloses the strict-time restriction relative to the book's $\delta_x$ convention at repeated times and $t_1 = 0$.

## Verdict

Verdict: PASS.
