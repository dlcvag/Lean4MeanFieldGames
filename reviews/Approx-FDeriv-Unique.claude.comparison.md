# Approx-FDeriv-Unique: Claude's comparison

Verdict: PASS. The note states the first assertion of Evans–Gariepy (2015), Theorem 6.3: an approximate derivative is unique. It does so for arbitrary `f : ℝⁿ → ℝᵐ` with no measurability, exactly as the source does. `HasApproxFDerivAt` encodes Definition 6.1 faithfully, through Definition 1.27 of the approximate limit and density on balls. The Lean statement matches the note. There is no challenge, so the note is compared with the Lean alone.

## Premises from the source, written before reading the Lean

**Evans–Gariepy (2015), §1.7.2, Definition 1.27, printed p. 56** (`literature/books/foundations/EvansGariepy2015.pdf`, PDF page = printed page + 16).
- For `f : Rⁿ → Rᵐ`, `ap lim_{y→x} f(y) = l` if, for each `ε > 0`, `Lⁿ(B(x, r) ∩ {|f − l| ≥ ε}) / Lⁿ(B(x, r)) → 0` as `r → 0`.
- `B(x, r)` is a closed ball, and `Lⁿ` is Lebesgue outer measure, since the book's measures are outer measures. So no measurability of `f` is assumed.

**Definition 6.1, printed p. 262.** `f : Rⁿ → Rᵐ` is approximately differentiable at `x` if there is a linear `L : Rⁿ → Rᵐ` with `ap lim_{y→x} |f(y) − f(x) − L(y − x)| / |y − x| = 0`.

**Theorem 6.3, printed pp. 262–263.**
- "An approximate derivative is unique": if `L` and `L′` both satisfy Definition 6.1 at `x`, then `L = L′`. The second assertion, that `ap Df = 0` almost everywhere on `{f = 0}`, isn't claimed by this note.
- Quantification: every `f`, every `x`, every pair `L, L′`. The proof is the sector argument with `ε = ‖L − L′‖/6`.

## Comparison

**The definition used, `HasApproxFDerivAt` in `Spec/Lp/Approximate.lean`.**
- **Body.** For every `ε > 0`, `volume (closedBall x r ∩ {y | ε‖y − x‖ < ‖f y − f x − L(y − x)‖}) / volume (closedBall x r) → 0` as `r → 0⁺`.
- **Agreement with Definition 6.1.**
  - The source's set is `{|q(y)| ≥ ε}`, where `q(y)` is the difference quotient, undefined at `y = x`. The Lean set is `{ε|y − x| < |f(y) − f(x) − L(y − x)|}`, which automatically excludes `y = x`.
  - The Lean set at `ε` contains the source's set at `2ε`, after removing the point `x`, and is contained in the source's set at `ε`. So "density 0 for every `ε`" is the same condition. When `n ≥ 1` the point `y = x` has measure zero.
  - When `n = 0` both conditions are trivial and so is the conclusion.
- **Measure and topology.** `volume` on `EuclideanSpace ℝ (Fin n)` is Lebesgue measure, extended as an outer measure to arbitrary sets, as in the source. Balls are closed, as in the source. The limit is `𝓝[>] 0`.
- **No division junk.** `volume (closedBall x r) ∈ (0, ∞)` for `r > 0`, and in `ℝ≥0∞` there is no division by zero.
- **Carrier.** `L` is a `ContinuousLinearMap`, which in finite dimension is the same as a linear map.
- **Well defined and no arbitrary choice.** It is a `Prop`, and no `Classical.choose` is involved.

**Source against note.** The note says that for `f : ℝⁿ → ℝᵐ`, `x`, and continuous linear `L` and `L′` that are both approximate derivatives of `f` at `x`, `L = L′`. That is Theorem 6.3's first assertion, with no added hypotheses and nothing lost.

**Note against Lean.** The Lean is `HasApproxFDerivAt.unique (h : HasApproxFDerivAt f L x) (h' : HasApproxFDerivAt f L' x) : L = L'`, with `f`, `L`, `L'` and `x` implicit and universally quantified. This matches the note.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n m : ℕ` | source | The dimensions of `Rⁿ` and `Rᵐ`. |
| `f : ℝⁿ → ℝᵐ` | source | "Let f : Rⁿ → Rᵐ", arbitrary, with no measurability. |
| `L L' : ℝⁿ →L[ℝ] ℝᵐ` | source | Linear maps `Rⁿ → Rᵐ`, automatically continuous in finite dimension. |
| `x : ℝⁿ` | source | The point. |
| `h : HasApproxFDerivAt f L x` | source | `L` satisfies Definition 6.1 at `x`. |
| `h' : HasApproxFDerivAt f L' x` | source | `L′` satisfies Definition 6.1 at `x`. |

**Vacuity.** The hypotheses are satisfiable: any `f` differentiable at `x` has `HasApproxFDerivAt f (fderiv f x) x`, since the bad set is empty in a small ball. So is any function equal to such an `f` except on a set of density 0. The conclusion doesn't depend on any junk value.

**Constants and witnesses.** None.

**Readability.** Every hypothesis can be stated in standard mathematical language.

**Weak target.** No: the first assertion of Theorem 6.3 is stated in full, and the note doesn't claim the second.
