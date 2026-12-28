# Fidelity comparison: Convex-Second-Derivative-Symmetric-Nonneg

Auditor: codex. Date: 2026-11-24. Independent comparison; no other system's comparison was read.

## Source premises reconstructed before reading the Lean

I located the source using citation metadata and source-locator lines only. The premises below were written before opening the complete note, the Lean statement, or its challenge.

The checked source is `literature/books/foundations/EvansGariepy2015.pdf`, Chapter 6, §6.3, Theorem 6.7, printed p. 267 (PDF p. 283), with its proof pp. 268–270. Bibliography key `evansgariepy2015` identifies this edition. The theorem assumes a finite, everywhere-defined convex function f : R^n → R; n is a fixed Euclidean dimension. Every center x ∈ R^n and radius r > 0 is universally quantified. The source uses closed balls B(x,r), Euclidean norms, Lebesgue measure, and normalized integral averages. Its constants depend on n only, never f, x, r, or the evaluation point.

Part (iii) adds f ∈ C²(R^n). For every x ∈ R^n the Hessian is a symmetric nonnegative definite matrix: for all vectors v,w, D²f(x)[v,w]=D²f(x)[w,v], and for all v, D²f(x)[v,v]≥0. The dimension and f are universal; there is no existential constant. Smoothness is global C², convexity is global, and the Hessian assertion is pointwise everywhere, not merely almost everywhere.

## Binder and hypothesis table

The production statement at `lean/AnalysisBase/Convex/ConvexGradientBound.lean:267` and challenge at `Challenges/AnalysisBase/Convex/ConvexGradientBound.lean:52` are identical in mathematical content. No project-defined bundle or structure is hidden in the signature.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ`, positive-dimensional case | source | Dimension of R^n in Theorem 6.7(iii). |
| `n = 0`, included by the same binder | ruled | plan.md section 14 permits explicit Euclidean settings; the vacuous-vector extension is proved below. |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` | source | A finite scalar-valued function on R^n. |
| `hf : ConvexOn ℝ univ f` | source | Theorem 6.7's standing convexity hypothesis, not merely pointwise convexity at x. |
| `hsmooth : ContDiff ℝ 2 f` | source | Part (iii)'s global C² regularity assumption. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Every point where the Hessian is evaluated. |
| `∀ v : EuclideanSpace ℝ (Fin n)` in symmetry | source | First arbitrary test vector for the bilinear Hessian. |
| `∀ w : EuclideanSpace ℝ (Fin n)` in symmetry | source | Second arbitrary test vector. |
| `∀ v : EuclideanSpace ℝ (Fin n)` in nonnegativity | source | Arbitrary vector for positive semidefiniteness. |

## Source against note; note against Lean

The source explicitly spells out both symmetry and nonnegative definiteness at every x. The note states both, and Lean concludes their conjunction with all test vectors universally quantified. It asserts positive semidefiniteness (≥0), not positive definiteness (>0), and makes no unjustified strictness or almost-everywhere weakening. The concrete Euclidean scalar setting, global convexity and global C² hypothesis all match. There is no constant or existential witness, so no hidden dependence issue arises.

The bilinear form `(fderiv ℝ (fderiv ℝ f) x) v w` is the Fréchet Hessian applied to the two directions. Symmetry of this bilinear form is precisely symmetry of its matrix in an orthonormal basis. Nonnegativity on the diagonal is exactly nonnegative definiteness of that matrix. Passing from matrices to bilinear maps changes representation only, not the assertion or its quantifiers.

## Independent proof sketch, vacuity, and junk-value checks

Schwarz's theorem for a C² function gives symmetry. For any fixed v, restrict f to t↦f(x+tv). This is a convex C² function of one real variable. Its first derivative is monotone, so its second derivative at 0 is nonnegative; the chain rule identifies it with D²f(x)[v,v]. This proves the full conclusion. For n=0, every vector is zero and the only bilinear form is zero, proving the degenerate extension in the table.

Both uses of `fderiv` are genuine: `ContDiff ℝ 2 f` implies differentiability of f everywhere and differentiability of the derivative map everywhere. Thus neither can acquire its zero value from failure of differentiability. The functions f=0 and f(x)=‖x‖² satisfy the assumptions; the latter has Hessian 2 times the Euclidean inner product, a nontrivial example in positive dimension. No new Lean witness was compiled. There are no integrals, normalized measures, divisions or representative choices in the conclusion.

## Definitions, readability, weak targets, and traps

`ConvexOn ℝ univ` expands to global convexity on the entire real vector space, and `ContDiff ℝ 2` is genuine C² regularity. Their bodies, carriers, and standard characterizations are correct, with no project-specific hidden fields or arbitrary choice. The note reads as ordinary multivariable calculus and is exactly part (iii), not a lemma offered in place of that result. There are no support restrictions, claims about (L∞)*, vector-valued integrability, or weak subsequence claims from L¹ boundedness.

The printed proof on p.270 labels its last step “assertion (ii)” although its content is the Hessian assertion (iii); the theorem itself and the note identify part (iii) correctly. This is a source numbering misprint, not a change to the mathematical statement. It is recorded here because this audit is authorized to edit comparison files only; the repository currently has no Evans–Gariepy misprint list to update within this scope.

Verdict: PASS — the formal statement exactly expresses the source's everywhere symmetric, positive semidefinite Hessian conclusion under genuine C² convexity.

## Mechanical warnings and audit scope

The root auditor ran `python3 tools/mfg.py coherence` read-only for this audit. It reported no warning attached to this declaration and no parameter-free `Prop` definition in its statement closure. The run did report repository-wide generated-book/status drift, unrelated GPSM task warnings, and an aggregate backlog of upstream declarations without notes. Those do not add a mathematical premise to this statement. No build was run, and this is a fidelity comparison, not a new claim of kernel verification. No other system's comparison or seeded-test answers were read.
