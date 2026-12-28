# Fidelity comparison: Periodic-C1-Poincare-Sharp

## Premises recorded before reading the statement or Lean

Only source metadata and source-disclaimer lines were inspected at this stage. The note lists `sources: []` and explicitly disclaims a printed source. Thus there are no cited passages or source standing assumptions to reconstruct from `literature/`. The accessible literature inventory was checked; no invented citation is substituted. Section 7 of `plan.md` permits project lemmas with an independent proof sketch. The following is the auditor's mathematical baseline, not an attribution to an external source.

For every real C¹ 1-periodic function f, subtract its cell mean m=integral_0^1 f and expect integral_0^1 (f-m)² <= (4 pi²)^(-1) integral_0^1 (f')². The constant is universal and sharp; the first sine and cosine modes give equality. All regularity and integrability should follow from C¹ on the compact cell. No assumption of zero mean should be needed in this centered version.

Verdict: PASS — the full d-dimensional mean-zero C¹ inequality, including d=0, matches the note and challenge with constant 4π² independent of dimension.

## Source against note; note against Lean

This is explicitly a project lemma, not a claim to have formalized a printed Sobolev theorem. The premise-first one-dimensional centered baseline was an independent starting point, not an inferred source statement. On opening the note, its actual scope is the mean-zero formulation in every finite dimension. The proof sketch below independently verifies that scope. The Fidelity section distinguishes classical C¹ regularity from the related weak-derivative theorem.

`lean/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean:583` and `Challenges/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean:36` have the same type. They quantify all natural dimensions and real functions on `Fin d → ℝ`, require C¹, coordinatewise periodicity and zero cell integral, and conclude the displayed squared estimate with a sum of coordinate derivative energies. `Function.update x i (x i+1)` is exactly x+eᵢ. Repeating shifts, including reversing a positive shift, gives all integer translations. The closed cell is exactly the product [0,1]ᵈ. The coefficient is `4 * Real.pi ^ 2`, not `(4π)²`.

`Fin d → ℝ` carries the usual finite product Lebesgue measure. Its default norm is immaterial to this statement: the displayed energy is explicitly the sum of the squares of the coordinate derivatives, hence the Euclidean gradient energy, not the square of a supremum norm. Existing challenge evidence records the target as passed.

## Binder and hypothesis classification

There is no printed source. Mathematical parameters below are admitted under the project-lemma ruling, supported by the independent proof sketch, rather than mislabeled as source premises.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, including zero | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `f : (Fin d → ℝ) → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hf : ContDiff ℝ 1 f` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hp : ∀ x i, f (Function.update x i (x i+1)) = f x` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `x : Fin d → ℝ` universally bound in `hp` | typing |
| `i : Fin d` universally bound in `hp` | typing |
| `hmean : ∫ x in [0,1]^d, f x = 0` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Cell coordinate indices, integration variables, and the summation index `i : Fin d` | typing |

## Independent proof sketch and dependence

In dimension one, Parseval and the coefficient identity cₙ(f′)=2πin cₙ(f) give the result since c₀(f)=0 and n²≥1 for n≠0. For the induction from d to d+1, write x=(t,y), set g(y)=∫₀¹ f(t,y)dt, and put r(t,y)=f(t,y)−g(y). The slice mean of r is zero. Orthogonality gives ∫ f²=∫ r²+∫ g². Applying the one-dimensional inequality to r controls its term by the first-coordinate derivative energy. The function g is C¹ and periodic, and has zero mean by Fubini. Differentiation under the integral gives ∂ⱼg=∫₀¹ ∂ⱼf; Cauchy–Schwarz on an interval of length one bounds (∂ⱼg)² by ∫₀¹(∂ⱼf)². Apply the induction hypothesis to g and sum. Continuous derivatives on the compact product neighborhoods supply all domination and Fubini hypotheses.

For d=0 the domain has one point and the empty product measure has mass one, not zero. Thus the mean condition forces f=0, the derivative sum is empty, and the inequality is 0≤0. The implementation's base case at `lean/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean:310` explicitly uses this mass-one fact.

The numerical constant 4π² depends on neither d nor f. There is no hidden existential witness. For every d≥1, f(x)=sin(2πx₁) is nonzero, mean-zero and periodic; its squared norm is 1/2 and total derivative energy is 2π², proving optimality of the displayed coefficient. At d=0 every coefficient works; “sharp” concerns positive dimensions and the family as a whole. The target establishes the sharp-coefficient inequality, not a separate Lean theorem quantifying over all possible constants, which is consistent with the Statement.

## Vacuity, junk values, definitions, and traps

The zero function satisfies the hypotheses for every d, and the sine example is nontrivial for d≥1. C¹ supplies actual Fréchet differentiability everywhere and continuity of `fderiv`; evaluation at `Pi.single i 1` is the classical coordinate derivative. All squared integrands are continuous on a compact, finite-measure cell and integrable. No integral or derivative fallback is used. Replacing the closed cell with the usual half-open one changes only a null set when d≥1; when d=0 both cells are the single point.

The target contains no project definition or bundle. The internal `IsZPeriodicFn`, `closedUnitCube`, and `coordPartial` wrappers occur only in its proof, not as opaque assumptions in its public type. Each has the explicit intended expansion, inspected at lines 176, 180 and 200. All hypotheses are ordinary real calculus conditions. The fixed L² exponent is intrinsic to this spectral statement; it is not an omitted endpoint in a claimed p-family. None of the compact-support, scalar-duality, vector-target or weak-L¹-compactness traps applies.

Coherence specifically warned that this result is proved while task `PERIODIC-C1-SHARP-WIRTINGER` is still claimed. That is task bookkeeping and does not supply or remove a mathematical premise; no task record was changed.

## Mechanical evidence and scope

`mfg.py coherence` was run without `--write`. It reported no argument-free `Prop` warning for these statements. It failed because `docs/ledger.csv` is out of date; that is a generated-record discrepancy, not a counterexample to the mathematics, and was left untouched. Its two note-specific task warnings are addressed below where applicable. The global summary also reports 378 upstream declarations without notes; that is documentation coverage, not an extra hypothesis. The inspected statement closure has no project-defined structure, bundled assumptions, or fixed proposition assumed as a theorem. Upstream typeclass instances supply the usual real analysis or finite sums, not an additional mathematical premise.

This is a fidelity review, not a new kernel replay. Existing current export/check records were read, and the solution and challenge signatures were inspected directly. No other auditor's comparison or seeded-test answer was read. Only the seven requested comparisons were written. The final form is checked with `mfg.py audit-form`.
