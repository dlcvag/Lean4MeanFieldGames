# Fidelity Audit: `Coordinate-Box`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged (the definitions moved verbatim into `lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean`, resolving the module-placement coherence failure noted below).

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Lean)

- **Source / Context:** Project definition (`tags: ["project-lemma"]`) providing the nondegenerate compact coordinate boxes, open interiors, box volumes, finite box unions, and summed box volumes used in the Hadwiger–Ohmann proof of the Brunn–Minkowski inequality (`Brunn-Minkowski-Box-Unions`; no source in `bibliography/` or `literature/` prints these definitions).
- **Definitions:**
  - For $n \in \mathbb{N}$, a nondegenerate compact coordinate box in $\mathbb{R}^n$ (`Fin n → ℝ`) is specified by lower and upper corners $a, b : \mathrm{Fin}\,n \to \mathbb{R}$ with $a_i < b_i$ for every $i$.
  - Its closed set is $\prod_{i=1}^n [a_i, b_i]$, its open interior is $\prod_{i=1}^n (a_i, b_i)$, and its volume is $\prod_{i=1}^n (b_i - a_i) \in \mathbb{R}$ (strictly positive; equals $1$ when $n = 0$).
  - For a finite list $L = (B_1, \dots, B_p)$ of boxes, `boxUnion L` is $\bigcup_{B \in L} B.\mathrm{set}$ and `totalVol L` is $\sum_{B \in L} B.\mathrm{vol}$ (counting each list entry separately).

## 2. Table of Binders and Hypotheses

Target declarations in `lean/AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:40-63,278-283`: `CoordBox`, `CoordBox.mk`, `CoordBox.lo`, `CoordBox.hi`, `CoordBox.lt`, `CoordBox.set`, `CoordBox.int`, `CoordBox.vol`, `boxUnion`, and `totalVol`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(n : ℕ)` (`CoordBox`, `set`, `int`, `vol`, `boxUnion`, `totalVol`) | `source` | Spatial dimension $n$ of $\mathbb{R}^n$ (`Fin n → ℝ`, including $n = 0$ cleanly). |
| `CoordBox.lo : Fin n → ℝ` | `source` | Lower corner $a = (a_1, \dots, a_n)$ of the coordinate box. |
| `CoordBox.hi : Fin n → ℝ` | `source` | Upper corner $b = (b_1, \dots, b_n)$ of the coordinate box. |
| `CoordBox.lt : ∀ i, lo i < hi i` | `source` | Strict corner inequalities $a_i < b_i$ ensuring nonempty interior and positive volume. |
| `(B : CoordBox n)` (`set`, `int`, `vol`) | `source` | Coordinate box whose closed set, open interior, or volume is formed. |
| `(L : List (CoordBox n))` (`boxUnion`, `totalVol`) | `source` | Finite list of coordinate boxes. |

## 3. Definition Verdicts

1. **Body:** PASS. `CoordBox.set B = Set.univ.pi fun i => Icc (B.lo i) (B.hi i)`, `CoordBox.int B = Set.univ.pi fun i => Ioo (B.lo i) (B.hi i)`, `CoordBox.vol B = ∏ i : Fin n, (B.hi i - B.lo i)`, `boxUnion L = ⋃ B ∈ L, B.set`, and `totalVol L = (L.map CoordBox.vol).sum` match the prose Statement verbatim.
2. **Carrier or type:** PASS. `CoordBox n : Type`; `set`, `int`, `boxUnion : Set (Fin n → ℝ)`; `vol`, `totalVol : ℝ`.
3. **Well-definedness independently of representatives:** PASS. All definitions operate directly on explicit corner vectors and lists of boxes; no quotients or equivalence-class representatives appear. The note explicitly clarifies that `totalVol` sums over list entries and equals the Lebesgue measure of `boxUnion` only when interiors are pairwise disjoint.
4. **Characterization vs. consistency:** PASS. Exact characterization of nondegenerate compact coordinate boxes, their interiors, volumes, unions, and summed volumes.
5. **Arbitrary choice / junk values:** PASS. No `Classical.choose`, division, derivatives, or integrals appear. `CoordBox.lt` guarantees `B.vol > 0`, and for `n = 0` the empty product is `1`, matching the single-point box in `Fin 0 → ℝ`.

## 4. Source vs. Note vs. Lean

The prose Statement and Fidelity sections in `vault/AnalysisBase/GeometricMeasure/Coordinate-Box.md` match the ten Lean declarations in `lean/AnalysisBase/GeometricMeasure/BrunnMinkowski.lean` accurately, transparently documenting the `project-lemma` tag, the list representation, the exclusion of degenerate boxes, and the `n = 0` case.

## 5. Mechanical Warnings

`python3 tools/mfg.py coherence` reports `FAIL: Coordinate-Box: AnalysisBase.GeometricMeasure.CoordBox isn't in a Spec or Interface module` (a module-placement check, not a mathematical fidelity issue; there are no argumentless `Prop` definitions in the closure).
