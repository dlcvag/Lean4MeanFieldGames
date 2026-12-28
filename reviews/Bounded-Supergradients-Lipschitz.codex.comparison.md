# Codex fidelity comparison — Bounded-Supergradients-Lipschitz

Audit date: 2026-12-04. Auditor: codex; not a statement author.

## Source premises and quantifiers

Process disclosure: the initial citation/Fidelity lookup accidentally also displayed the note's generated Lean signature. The following source reconstruction was written before opening the actual Lean implementation or challenge, but the requested completely blind premises-first ordering was therefore not fully achieved. No other auditor's comparison or seeded-test fixture was read.

Source checked directly: Tran, `literature/books/Tran2021/chapter1-HJ.tex`, Lemma 1.33, lines 1638–1641; preceding discussion 1631–1636 explicitly removes boundedness; Exercise 1.34, line 1657, requests the proof. For any finite dimension n, any continuous u: ℝⁿ → ℝ, and a fixed bound C₁, assume for every x ∈ ℝⁿ and every p ∈ D⁺u(x) that |p| ≤ C₁. Conclude |u(x)−u(y)| ≤ C₁|x−y| for every pair x,y. C₁ is uniform in x and p. There is no coercivity, PDE, boundedness of u, or assumption that D⁺u(x) is nonempty at every point. The preceding bounded viscosity-solution argument is not an additional premise of this lemma. D⁺ is Definition 1.7's punctured limsup superdifferential. C₁ may be taken nonnegative: continuity gives supergradients somewhere, so a negative bound cannot satisfy the premise (the zero-dimensional case has the zero supergradient).

Verdict: PASS

The source lemma, Statement, challenge and implementation have the same global continuity premise, universal supergradient bound, and Lipschitz conclusion with the supplied constant. This verdict concerns mathematical fidelity; the process-order limitation is disclosed above.

## Source → note → Lean

Read the complete note, `Challenges/AnalysisBase/Convex/SupergradientLipschitz.lean`, and the target at `lean/AnalysisBase/Convex/SupergradientLipschitz.lean:160`. The signatures agree. EuclideanSpace uses the Euclidean norm, and LipschitzWith C₁ means a bound by C₁, not that C₁ is the optimal Lipschitz constant. The Fidelity phrase “exactly that constant” is read as using the supplied bound; the displayed Statement correctly says an inequality. The preceding PDE hypotheses in Tran are not imported. The note's `sources: []` omits the existing bibliography key `tranHamiltonJacobiEquationsTheory2021`; the prose citation nevertheless resolves exactly to the inspected source. This is metadata incompleteness, not a different mathematical statement.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension, including n=0. |
| C₁ : ℝ≥0 | standing | Fixed finite nonnegative norm bound. |
| C₁.val : ℝ | standing | Real numerical bound, as in the source. |
| C₁.property : 0 ≤ C₁.val | standing | NNReal subtype field; nonnegativity is harmless for the reason in the source reconstruction. |
| u : EuclideanSpace ℝ (Fin n) → ℝ | source | The source whole-space real-valued function. |
| hu : Continuous u | source | Continuity everywhere; no boundedness. |
| hbound | source | All supergradients at every point have norm at most C₁. |
| x in hbound | source | Every point, independently of p. |
| p in hbound | source | Every vector, not an existentially selected one. |
| IsSupergradient u x p antecedent | source | The norm bound is required for each member of D⁺u(x). |
| ε : ℝ in IsSupergradient / IsSubgradient | standing | Arbitrary error tolerance in the ε formulation of the source limit. |
| 0 < ε | standing | Positive tolerances; no uniform neighborhood in ε required. |
| h : E, eventually in 𝓝 0 | standing | All sufficiently small increments, with the neighborhood depending on the preceding data. |
| x in LipschitzWith conclusion | source | Every first point. |
| y in LipschitzWith conclusion | source | Every second point, independently of the first. |

## Independent proof and quantifier check

If u(a)−u(b)>C₁‖a−b‖, choose A>C₁ with the same strict inequality and R>‖a−b‖. On B(b,R), subtract A‖z−b‖+η/(R²−‖z−b‖²) from u(z). Continuity bounds u on the closed ball. The barrier tends to +∞ at its boundary, so the difference attains an interior maximum. For sufficiently small η>0 its value at a exceeds its value at b; hence a maximizing point z is different from b. The penalty is smooth near z and its gradient is the positive radial vector of norm A+2η‖z−b‖/(R²−‖z−b‖²)²>C₁. Local touching makes this a supergradient, contradiction. Reverse a,b for the absolute-value bound. All auxiliary radii, maximizers and penalties can depend on u,a,b and the gap. The final constant is the original C₁ alone, without dimension factors or dependence on the point pair.

Vacuity and endpoints: u≡0 satisfies the hypotheses for every C₁≥0; affine u with slope norm ≤C₁ is a nonconstant example. C₁=0 forces a constant function. In dimension zero all distances vanish and D⁺ contains the unique zero vector. Empty superdifferentials at individual points do not make the global hypothesis useless: the barrier argument supplies a supergradient when a Lipschitz violation exists. This is the full unbounded-u lemma, not merely the bounded precursor or a local estimate.

Junk values: no derivative, integral or quotient occurs in the theorem's conclusion or assumptions after expanding IsSupergradient. The barrier in the proof is used only where its denominator is positive and its norm term is smooth. Readability matches standard viscosity-solution terminology.

## Definition audit

Inspected `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean` (lines 35–64). There are no project-defined structures or bundles, hence no hidden structure fields. The full local definitions are the predicates IsSupergradient and IsSubgradient, and the sets selecting their satisfying vectors.

Body: PASS. Supergradients require, for every real ε>0, eventually as h→0, u(x+h)≤u(x)+⟨p,h⟩+ε‖h‖; subgradients reverse the remainder bound with −ε‖h‖. Both differential sets are exactly their membership predicates. The sign and order of arguments are correct.

Carrier/type: PASS for the declared inner product setting. The sets consist of vectors representing linear functionals by the scalar product. They are local Fréchet differentials, not the global subdifferential of convex analysis. No convexity of u is built in.

Representatives: PASS. These are pointwise functions and vectors, not equivalence classes or quotient representatives. For a source function defined only on an open Ω, extend it arbitrarily outside Ω. At every x∈Ω, a ball lies in Ω, so the predicates, differentiability, and punctured limits are unchanged. Thus using a total function loses no source case.

Characterization: PASS. For h≠0 divide the remainder bound by ‖h‖>0; the condition for every positive ε is precisely the extended upper/lower-limit condition in Definition 1.7. Conversely multiply the eventual quotient bound; at h=0 the inequality is equality. No continuity or boundedness is smuggled into these definitions.

Choice: PASS. The definitions contain no Classical.choose, arbitrary extension selected by the formal theorem, derivative fallback, integral, supremum, or division. Neighborhoods may depend on ε,u,x,p, exactly as the source limits require.

## Mechanical warnings and validation limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for any declaration in this comparison, including no argument-free Prop warning. It exited 1 for an unrelated stale built book edition. It also warned about five unrelated open tasks (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and reported 421 upstream declarations without notes. These are not evidence of a defect in this statement; the whole-project coherence run is not claimed to have passed. No build, audit recording, approval, review command, or git write was performed.

The compact-support/restricted-measure, L∞-duality, and weak-L¹-compactness traps do not arise: there is no measure, integral, Sobolev density, or dual-space identification of that kind here. Scalar-valued functions are explicit. Space assumptions, derivative defaults, empty sets and dimension zero are checked specifically above. No other comparison was consulted.

## Form check

`python3 tools/mfg.py audit-form` accepted this comparison together with the other eight requested comparisons on 2026-12-04. The command reads comparison files only. Its acceptance checks form, not the mathematical verdict.
