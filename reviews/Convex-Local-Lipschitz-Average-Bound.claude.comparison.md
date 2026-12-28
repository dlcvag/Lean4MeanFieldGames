# Convex-Local-Lipschitz-Average-Bound: Claude comparison

Verdict: PASS. The Lean states that every convex f : R^n -> R is Lipschitz on the closed ball B(x, r/2) with constant (C/r) ⨍_{B(x,r)} |f|, C depending only on n. On a convex set, for a locally Lipschitz function, this is equivalent to the source's bound ess sup_{B(x,r/2)} |Df| <= (C/r) ⨍_{B(x,r)} |f| in Theorem 6.7(ii). The `toNNReal` never truncates, and the average is genuine.

## Premises (from the source)

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. 2015, `literature/books/foundations/EvansGariepy2015.pdf`, Section 6.3, Theorem 6.7(ii), printed p. 267, proof pp. 267-270.

- Standing conventions: Definition 6.3: f : R^n -> R convex on all of R^n. B(x, r) is a closed ball. ⨍ is the L^n average.
- Hypotheses: f convex. Part (i): f is locally Lipschitz.
- Conclusion (second inequality of (ii)): there is C depending only on n with ess sup_{B(x,r/2)} |Df| <= (C/r) ⨍_{B(x,r)} |f| dy for each ball B(x, r).
- Quantification: ∃ C (depending on n) ∀ f ∀ x ∀ r > 0.
- The book's proof (Step 7) in fact gives sup_{B(x,r/2)} r|Df^ε| <= C ⨍ |f^ε| for mollifications and passes to the limit; a Lipschitz bound on B(x, r/2) is the integrated form of the gradient bound on a convex set.

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/Convex/ConvexGradientBound.lean`, line 224) and challenge (`Challenges/AnalysisBase/Convex/ConvexGradientBound.lean`) have the same statement:

`∃ C : ℝ, 0 ≤ C ∧ ∀ f, ConvexOn ℝ univ f → ∀ x r, 0 < r → LipschitzOnWith (Real.toNNReal ((C / r) * ⨍ y in closedBall x r, |f y|)) f (closedBall x (r / 2))`.

- Equivalence with the source: if f is L-Lipschitz on the closed ball B, then |Df| <= L at every interior differentiability point, so ess sup_B |Df| <= L (the sphere is null). Conversely, if f is locally Lipschitz and |Df| <= L a.e. on B(x, r/2), then for y, w in the interior, Fubini on a thin tube around the segment gives |f(y) - f(w)| <= L|y - w|, and continuity extends this to the closed ball. So the Lipschitz form says the same thing as the source's estimate.
- `toNNReal`: C >= 0, r > 0 and the average of |f| is >= 0, so the argument is nonnegative and `toNNReal` is the identity on it. The note says so.
- Average: f convex on R^n is continuous, hence integrable on the compact ball, which has positive finite measure; `⨍` is the genuine average. For n = 0 the space is a point and the statement is trivial.
- Closed balls match the book's B(x, r).
- `0 ≤ C` is harmless.
- Note against Lean: the Statement says exactly this; Fidelity names Theorem 6.7(ii), second inequality, Lipschitz form.
- Vacuity: f = 0 or f(y) = ‖y‖² satisfy the hypotheses.
- Weak target: this covers the gradient inequality of (ii), in Lipschitz form, and does not claim the first inequality (sup |f|), which the note's proof idea uses as a helper.

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `n : ℕ` | source | dimension |
| `C : ℝ` with `0 ≤ C` (existential) | source | C depending only on n |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` | source | f : R^n -> R |
| `ConvexOn ℝ univ f` | source | convex, Definition 6.3 |
| `x : EuclideanSpace ℝ (Fin n)` | source | centre |
| `r : ℝ`, `0 < r` | standing | a ball has positive radius |

## Constants and witnesses

C depends only on n, chosen before f, x and r; the Lipschitz constant (C/r) ⨍ |f| depends on f, x and r exactly as in the source.

## Mechanical warnings

No `Prop`-valued definition with no arguments appears; only Mathlib definitions are used.
