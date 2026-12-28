# Fidelity Comparison: `BV-AE-Stieltjes-Measure-Invariance`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans–Gariepy (`evansgariepy`), *Measure Theory and Fine Properties of Functions*, §5.1 (pp. 193–198) and §5.10.1, Theorem 1 (pp. 245–247; 1st ed. pp. 217–219).
- **Source context and statement**:
  - In the classical one-dimensional theory of functions of bounded variation and Lebesgue–Stieltjes measures (used in §5.10.1 when identifying 1D distributional derivatives and essential variation on sections with the variation of a right-continuous representative), if two scalar functions $f, g : \mathbb{R} \to \mathbb{R}$ of bounded variation on $\mathbb{R}$ agree $\mathcal{L}^1$-almost everywhere on $\mathbb{R}$, then they have the same one-sided limits $f(x^+) = g(x^+)$ and $f(x^-) = g(x^-)$ at every $x \in \mathbb{R}$ (since $\{x \in \mathbb{R} \mid f(x) = g(x)\}$ has full Lebesgue measure and is therefore dense in $\mathbb{R}$), and consequently induce the exact same signed Lebesgue–Stieltjes measure $\mu_f = \mu_g$ on $\mathbb{R}$.
  - Quantifiers: for all $f, g : \mathbb{R} \to \mathbb{R}$ of bounded variation on $\mathbb{R}$ such that $f = g$ $\mathcal{L}^1$-almost everywhere, their associated Stieltjes vector measures on $\mathbb{R}$ are equal.

## 2. Comparison: Source vs. Note vs. Lean/Challenge

- **Vault note** (`vault/AnalysisBase/BoundedVariation/BV-AE-Stieltjes-Measure-Invariance.md`):
  - Marked `adaptation: auxiliary-lemma`.
  - Prose theorem statement: if $f, g : \mathbb{R} \to \mathbb{R}$ have bounded variation on $\mathbb{R}$ and agree Lebesgue-almost everywhere, then their associated Stieltjes vector measures agree: `hf.vectorMeasure = hg.vectorMeasure`.
- **Challenge / Generated Lean signature** (`Challenges/AnalysisBase/BoundedVariation/Sectional.lean`, lines 43–45):
  ```lean
  AnalysisBase.BoundedVariation.bv_vectorMeasure_eq_of_ae_eq {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f Set.univ) (hg : BoundedVariationOn g Set.univ)
    (hfg : f =ᵐ[MeasureTheory.volume] g) : hf.vectorMeasure = hg.vectorMeasure
  ```
- **Mathematical fidelity check**:
  - In Mathlib (`Mathlib.MeasureTheory.VectorMeasure.BoundedVariation`), `BoundedVariationOn.vectorMeasure` for $f : \mathbb{R} \to \mathbb{R}$ with `hf : BoundedVariationOn f Set.univ` is the Borel vector measure on $\mathbb{R}$ satisfying `hf.vectorMeasure (Set.Ioc a b) = Function.rightLim f b - Function.rightLim f a` for all $a \le b$ (`BoundedVariationOn.vectorMeasure_Ioc`), with no bottom-element Dirac correction on $\mathbb{R}$ since $\mathbb{R}$ has no bottom element (`¬ ∃ x : ℝ, IsBot x`).
  - Because `hfg : f =ᵐ[volume] g`, the set $S = \{x \in \mathbb{R} \mid f(x) = g(x)\}$ has full Lebesgue measure and is therefore dense in every open interval $(x, x+\delta)$. Since both $f$ and $g$ have right limits at every $x \in \mathbb{R}$ (`hf.tendsto_rightLim x` and `hg.tendsto_rightLim x`), uniqueness of limits along the nontrivial filter $\mathcal{N}_{>}(x) \sqcap \mathcal{P}(S)$ yields `Function.rightLim f = Function.rightLim g` everywhere on $\mathbb{R}$.
  - Consequently, `hf.vectorMeasure` and `hg.vectorMeasure` assign the exact same value to every half-open interval `(a, b]` (and, via `bv_rightLim_vectorMeasure`, both equal `(hf.rightLim).vectorMeasure = (hg.rightLim).vectorMeasure`), so `hf.vectorMeasure = hg.vectorMeasure` as `VectorMeasure ℝ ℝ`.

## 3. Binder and Hypothesis Classification

No project-defined structures or bundles appear in the signature; all types and predicates come directly from Mathlib.

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{f : ℝ → ℝ}` | `typing` | First scalar function on $\mathbb{R}$. |
| `{g : ℝ → ℝ}` | `typing` | Second scalar function on $\mathbb{R}$. |
| `(hf : BoundedVariationOn f Set.univ)` | `source` | Premise that $f$ has bounded variation on $\mathbb{R}$, required both mathematically for existence of right/left limits and for typing `hf.vectorMeasure`. |
| `(hg : BoundedVariationOn g Set.univ)` | `source` | Premise that $g$ has bounded variation on $\mathbb{R}$, required both mathematically for existence of right/left limits and for typing `hg.vectorMeasure`. |
| `(hfg : f =ᵐ[MeasureTheory.volume] g)` | `source` | Premise that $f$ and $g$ agree Lebesgue-almost everywhere on $\mathbb{R}$. |

## 4. Dependency of Conclusion and Closure of Definitions

- **Conclusion dependencies**: The conclusion `hf.vectorMeasure = hg.vectorMeasure` is an equality of `VectorMeasure ℝ ℝ` objects determined by `f`, `g`, `hf`, and `hg`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `BoundedVariationOn` (`Mathlib.Topology.EMetricSpace.BoundedVariation`): standard extended variation finiteness `eVariationOn f s ≠ ⊤`.
  - `BoundedVariationOn.vectorMeasure` (`Mathlib.MeasureTheory.VectorMeasure.BoundedVariation`): standard Lebesgue–Stieltjes vector measure associated to a function of bounded variation on `Set.univ`, characterized on half-open intervals `(a, b]` by `f.rightLim b - f.rightLim a`. Although its internal construction uses `Classical.choose` on an extension existence lemma (`exists_vectorMeasure_le_measureAux`), the resulting `VectorMeasure ℝ ℝ` is uniquely determined by its values on the generating semiring of half-open intervals `Ioc a b` (and moreover `bv_rightLim_vectorMeasure` equates `hf.vectorMeasure` with `hf.rightLim.vectorMeasure`, where `Function.rightLim f = Function.rightLim g` holds pointwise).
  - `Filter.EventuallyEq` (`=ᵐ[MeasureTheory.volume]`): standard Mathlib almost-everywhere equality with respect to Lebesgue measure on $\mathbb{R}$.
- **Vacuity, junk values, and readability**:
  - None of the hypotheses can be satisfied vacuously; `BoundedVariationOn f Set.univ` holds for all constant, compactly supported smooth, or bounded monotone functions.
  - No division by zero, unguarded `toReal`, or unguarded `fderiv`/`∫` junk values appear.
  - Statement is concise, readable, and matches the vault note and challenge file.

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `Coherence check passed.` with 0 mechanical warnings.
