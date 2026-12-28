Verdict: PASS

## Source premises and quantifiers

Source: L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), `literature/books/foundations/EvansGariepy2015.pdf`, Section 3.1.2, Theorem 3.3(ii) ("Differentiability on level sets", printed pp. 107–108):
- **Maps:** Let $f, g : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz continuous, and put $Y := \{x \in \mathbb{R}^n \mid g(f(x)) = x\}$.
- **Conclusion:** $Dg(f(x))\, Df(x) = I$ for $\mathcal{L}^n$-a.e. $x \in Y$.

## Statement and note comparison

Checked against `vault/AnalysisBase/GeometricMeasure/Lipschitz-Left-Inverse-Derivative.md` and `Challenges/AnalysisBase/GeometricMeasure/LipschitzInverseDerivative.lean:20-27`:

- **Explicit differentiability:** Lean asserts `DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g (f x)` alongside `(fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))` for `∀ᵐ x ∂volume.restrict {x | g (f x) = x}`, ruling out `fderiv = 0` junk values (even at $n = 0$ every map is differentiable).
- **Local Lipschitz equivalence:** On $\mathbb{R}^n$, Mathlib's `LocallyLipschitz` is equivalent to the book's Lipschitz continuity on every compact set (Definition 3.1(iii), p. 102).
- **Closed level set `Y`:** `{x | g (f x) = x}` is closed (hence measurable) since `f, g` are continuous, so `volume.restrict {x | g (f x) = x}` faithfully represents $\mathcal{L}^n$-a.e. $x \in Y$.
- **Constants and witnesses:** No existential witnesses or hidden constants.
- **Non-vacuity and coherence:** Verified with $f = g = \mathrm{id}$ ($Y = \mathbb{R}^n$, identity derivatives everywhere). No mechanical coherence warnings.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean dimension (`EvansGariepy2015`, Section 3.1, p. 107). |
| `{f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Locally Lipschitz self-maps $f, g : \mathbb{R}^n \to \mathbb{R}^n$ in Theorem 3.3(ii) (printed p. 107). |
| `(hf : LocallyLipschitz f)` | source | Hypothesis "$f$ be locally Lipschitz continuous" (Theorem 3.3(ii), p. 107). |
| `(hg : LocallyLipschitz g)` | source | Hypothesis "$g$ be locally Lipschitz continuous" (Theorem 3.3(ii), p. 107). |
