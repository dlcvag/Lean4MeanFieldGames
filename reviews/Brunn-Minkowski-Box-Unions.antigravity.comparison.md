# Fidelity Audit: `Brunn-Minkowski-Box-Unions`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged. Since the earlier audit, `CoordBox`, `CoordBox.set`, `CoordBox.int`, `CoordBox.vol`, `boxUnion`, and `totalVol` were moved verbatim into `lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean`, shifting `brunn_minkowski_boxUnion` to line 740 of `lean/AnalysisBase/GeometricMeasure/BrunnMinkowski.lean`, and the note now links `[[Coordinate-Box]]` and carries the `project-lemma` tag.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source / Context:** Project lemma (`project-lemma`): the standard Hadwiger–Ohmann finite-box-union form of the Brunn–Minkowski inequality (for instance, the finite-box-union step of the proof of the Brunn–Minkowski inequality; as noted in the Fidelity section, no source in `bibliography/` prints this lemma, so the note makes no claim to follow a specific bibliographic source).
- **Premises:**
  - Dimension $n \ge 1$.
  - Two nonempty finite families $U = (B_1, \dots, B_p)$ and $V = (C_1, \dots, C_q)$ ($p, q \ge 1$) of nondegenerate compact coordinate boxes $B = \prod_{i=1}^n [a_i, b_i] \subseteq \mathbb{R}^n$ ($a_i < b_i$ for all $i$) such that the boxes in $U$ have pairwise disjoint interiors ($\operatorname{int} B_j \cap \operatorname{int} B_k = \varnothing$ for $j \ne k$), and likewise for $V$.
- **Conclusion:**
  - Putting $\operatorname{vol}(U) = \sum_{j=1}^p |B_j|$ and $\operatorname{vol}(V) = \sum_{k=1}^q |C_k|$,
    $$\bigl(\operatorname{vol}(U)^{1/n} + \operatorname{vol}(V)^{1/n}\bigr)^n \le \lambda^n\Bigl(\bigl(\bigcup_j B_j\bigr) + \bigl(\bigcup_k C_k\bigr)\Bigr).$$

## 2. Table of Binders and Hypotheses

Target declaration: `AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion` in `lean/AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:740`, using `CoordBox`, `CoordBox.set`, `CoordBox.int`, `CoordBox.vol`, `boxUnion`, and `totalVol` from `lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean` (including all fields of `CoordBox`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Spatial dimension $n$ of $\mathbb{R}^n$. |
| `[NeZero n]` | `source` | Dimension requirement $n \ge 1$ (needed for the $1/n$ exponent). |
| `(U : List (CoordBox n))` | `source` | Finite family of compact coordinate boxes $B_1, \dots, B_p$. |
| `(V : List (CoordBox n))` | `source` | Finite family of compact coordinate boxes $C_1, \dots, C_q$. |
| `(hU : U ≠ [])` | `source` | Nonemptiness of $U$ (genuinely necessary: if $U = \varnothing$ and $V \ne \varnothing$, $U + V = \varnothing$ has measure $0$ while the LHS is $\operatorname{vol}(V) > 0$). |
| `(hV : V ≠ [])` | `source` | Nonemptiness of $V$ (genuinely necessary for the same reason). |
| `(hUp : U.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int)` | `source` | Pairwise disjoint interiors of the boxes in $U$ (needed so `totalVol U` equals the volume of `boxUnion U`; since `Disjoint` is symmetric and each box interior is nonempty, `List.Pairwise` enforces disjoint interiors for all distinct list indices and rules out repeats). |
| `(hVp : V.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int)` | `source` | Pairwise disjoint interiors of the boxes in $V$ (needed so `totalVol V` equals the volume of `boxUnion V`). |
| `CoordBox.lo : Fin n → ℝ` | `source` | Lower corner $a = (a_1, \dots, a_n)$ of a coordinate box (`lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean:30`). |
| `CoordBox.hi : Fin n → ℝ` | `source` | Upper corner $b = (b_1, \dots, b_n)$ of a coordinate box (`lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean:32`). |
| `CoordBox.lt : ∀ i, lo i < hi i` | `source` | Nondegeneracy $a_i < b_i$ in every coordinate, giving positive box volume (`lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean:34`). |

## 3. Constants and Witnesses in the Conclusion

The conclusion is an explicit sharp inequality in `ℝ≥0∞` with no existential witnesses or unspecified constants.

## 4. Source vs. Note vs. Lean

- **Source against note:** The note states the finite-box-union Brunn–Minkowski inequality accurately and transparently records in Fidelity that this is the Hadwiger–Ohmann box-union case (not general compact or measurable sets), that $n = 0$ is excluded, and that it is a project lemma with no claimed bibliographic source in the project.
- **Note against Lean:** Every binder, hypothesis, and formula in `vault/AnalysisBase/GeometricMeasure/Brunn-Minkowski-Box-Unions.md` matches `AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion` in `lean/AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:740` and its box definitions in `lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean` verbatim. Pointwise set addition `+` comes from `open scoped Pointwise`, and `volume` on `Fin n → ℝ` is product Lebesgue measure in `ℝ≥0∞`.
- **Vacuity and junk values:** Non-vacuous ($n = 1$, $U = V = [\{[0, 1]\}]$ gives $(1 + 1)^1 = 2 \le \lambda^1([0, 2]) = 2$). `[NeZero n]` ensures `(1 : ℝ) / n` does not divide by `0`; `hU`, `hV`, and `CoordBox.lt` ensure `totalVol U > 0` and `totalVol V > 0`, so the real powers `^ ((1 : ℝ) / n)` have positive bases and `ENNReal.ofReal` is applied to a positive real number.

## 5. Mechanical Warnings

`mfg.py coherence` reports `coherence: 1099 notes, 0 problems` (the 9 missing-note items from before `[[Coordinate-Box]]` was added and moved to `Spec/` are resolved). There are no argumentless `Prop`s or mathematical fidelity warnings in the closure.
