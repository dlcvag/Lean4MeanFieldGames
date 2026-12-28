# Comparison: Hopf-Lax-Value-Function

Auditor: codex (OpenAI). Date: 2026-11-24.

Verdict: PASS

The mathematical Statement and Lean conclusion capture Evans §3.3.2 Theorem 4, pp.123–124: the value equals the attained minimum over C¹ trajectories, with integrability made explicit. Two stale provenance descriptions in Fidelity should be corrected; neither alters the true Statement or its scope.

## Audit order and evidence

This is an independent source-first audit dated 24 November 2026. I read `plan.md` §§7 and 14 and the PDF skill, inventoried local literature including ignored files, then read and visually inspected Evans, *Partial Differential Equations*, second edition, printed pp.120–130 (PDF pp.136–146). Before opening any requested note, including front matter, or its Lean/challenge, I wrote the source premises to the `/private/tmp/hopf-order-*-premises.md` drafts. Only afterwards did I read the notes, actual declarations, specification definitions and relevant proof steps. I did not read any existing comparison, another system's audit, or `tests/fixtures/audit/`. This comparison was completed in a temporary file before replacing the requested report. No audit record, approval, source file, challenge or note was changed; no build was performed by this auditor.

Source: `literature/books/foundations/Evans2010.pdf`, citation `evansPartialDifferentialEquations2010`. Source equations and inequalities were checked against page images, not OCR alone. The incidental bound-variable typo in p.120 (13), whose index is printed `q` while its integrand uses `v`, is read as a supremum over `v`, consistent with p.121. This does not change any theorem audited here; the task expressly permits only comparison files, so this source typo is recorded here with its intended reading and the misprint registry remains unmodified.

## Premises reconstructed before the note

At pp.120–121 Evans assumes a finite real convex superlinear Lagrangian on Euclidean space and establishes duality with `H=L*`. At p.123 the Hamilton–Jacobi discussion recalls smooth convex superlinear `H`, and fixes globally Lipschitz `g`. Equation (17) takes the infimum of `∫₀ᵗL(ẇ(s))ds+g(w(0))` over C¹ curves with `w(t)=x`, for arbitrary `x` and `t>0`. Theorem 4 identifies that value with the minimum over all `y` of `tL((x-y)/t)+g(y)`. Its proof uses the straight path in one direction and Jensen plus the fundamental theorem of calculus in the other; attainment of the finite-dimensional minimum is left as an exercise. No derivative of `L` is used in that argument. The source-first record is `/private/tmp/hopf-order-value-premises.md`.

## Binder and hypothesis inventory

The binders in the two repeated set comprehensions are listed explicitly as repeated occurrences. No project structure/bundle is used: `hopfLax`, `hopfLaxInf` and `Superlinear` are plain definitions.

| Binder or hypothesis | Classification |
|---|---|
| `{n : ℕ}`, including zero; `plan.md` section 14, “The setting” (explicit Euclidean differential calculus); singleton case proved below | ruled |
| `{L : EuclideanSpace ℝ (Fin n) → ℝ}` | source |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | standing |
| `{K : NNReal}`: specified nonnegative Lipschitz constant; its fields are a real value and a nonnegativity proof | standing |
| `hL : ConvexOn ℝ Set.univ L` | source |
| `hs : Superlinear L` | source |
| `hg : LipschitzWith K g` | standing |
| `(x : EuclideanSpace ℝ (Fin n))` | source |
| `{t : ℝ}` | source |
| `ht : 0 < t` | source |
| Universal curve `w : ℝ → EuclideanSpace ℝ (Fin n)` in the first conjunct | source |
| `ContDiffOn ℝ 1 w (Set.Icc 0 t)` in that conjunct | source |
| Integration variable `s : ℝ` in each occurrence of the action and integrability assertion | source |
| Set-builder variable `J : ℝ` in both action sets | typing |
| Existential curve `w : ℝ → EuclideanSpace ℝ (Fin n)` in each action set | source |
| `ContDiffOn ℝ 1 w (Set.Icc 0 t)` in each action set | source |
| `w t = x` in each action set | source |
| `J = (∫ s in 0..t, L (derivWithin w (Icc 0 t) s)) + g (w 0)` in each action set | source |
| `Superlinear`'s function argument `L` and universal growth variable `q` | source |
| `hopfLax`'s repeated `L,g,x,t` and `hopfLaxInf`'s `L,φ,x,τ` with `φ=g,τ=t` | source |
| Infimum index `y` in `hopfLaxInf` | source |
| Euclidean norm/linear-space instances and real/Lebesgue integration structures | typing |
| Extension of interval curves to functions on all ℝ, with only their restrictions used; `plan.md` section 14, “The setting” (explicit interval calculus); extension/independence argument below | ruled |
| Unused negative-time branch of `hopfLax`; `docs/SPEC_CHANGES.md`, “23 November 2026: definitions stated by 25 contract packets, moved unchanged into Spec/”, HopfLax entry; `plan.md` section 14, “The setting”; positive-time locality below | ruled |

## Source against note; note against Lean

The actual signature at `lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean:188` matches the note. It contains three conjuncts: interval integrability for every admissibly regular curve; least-element membership and lower-bound property for the endpoint-constrained action set; and equality of its real infimum to the Hopf–Lax value. The universal integrability conjunct intentionally does not require the endpoint condition, which is unnecessary for that fact. Both action sets do require the endpoint. Initial cost is evaluated at `w(0)`, and the derivative is within `[0,t]`, exactly as the Statement says.

The stronger explicit integrability and attainment conclusions are true details of the same theorem, not additional assumptions. C¹ curves on a compact interval have continuous one-sided derivatives at its endpoints and the usual derivative in its interior. Using an ambient function on ℝ adds no restriction: any interval function can be extended outside the interval, and `ContDiffOn` and `derivWithin` depend only on the interval restriction. For the standard C¹ interval notion a C¹ extension can also be formed by linear continuation at both endpoints. The interval `[0,t]` has unique within derivatives because `t>0`.

The note's source description says Evans p.122 assumes “L is smooth”; the directly inspected standing smoothness sentence is instead about `H` on p.123. The variational proof only uses convexity, superlinearity and continuity of `L`, so the audited nonsmooth-L theorem is correct and its relaxation is substantively disclosed, but that sentence/locator should be repaired. `plan.md` section 14, “The setting” and “Porting” authorize the readable weaker-assumption integration, justified independently below. The other stale sentence claims `hopfLax`/`Superlinear` have no notes and remain outside Spec. They now live in `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean`, with definition notes. These corrections do not require changing the mathematical target.

No zero-time conclusion is claimed, consistent with Evans's formula containing division by `t`. Negative times never enter. For dimension zero, all trajectories are constant, `Superlinear L` is vacuous at the bottom growth filter, and every action is `t L(0)+g(0)`; the minimum and value equality remain true rather than exploiting an invalid infinity value. The full variational representation and attainment are present, not merely the pointwise competitor bound.

## Definition checks (separate judgments)

- **Body — PASS:** `hopfLaxInf` is the infimum of the exact point action, `hopfLax` returns it for positive time, and `Superlinear` encodes the source's quotient growth. The action-set comprehension includes C¹ regularity, endpoint and action equality.
- **Carrier/type — PASS:** Both value and action lie in ℝ; hypotheses/conclusions ensure the relevant infima and integrals are finite and meaningful. Curves take values in Euclidean space, not an unsupported general normed target.
- **Representative independence — PASS:** The within derivative and action depend only on the curve's restriction to `[0,t]`; arbitrary changes outside do not change either. No quotient representative or selected minimizer is embedded.
- **Characterization — PASS:** `IsLeast` asserts both membership and the lower bound, so the value actually characterizes the attained optimum. The third conjunct records the same infimum. It is stronger than mere consistency with a lower bound and prevents an empty-set encoding.
- **Choice dependence — PASS:** The real minimum value is unique even if minimizers are not. The proof's choice of initial point and its straight trajectory is an existence witness only.

## Independent proof and dependencies

This also proves the generalization allowed by `plan.md` section 14 without smooth `H` or `L`. A finite convex `L` on all of finite-dimensional Euclidean space is continuous. A C¹ interval curve has continuous within derivative; composing with `L` proves interval integrability. Jensen for the normalized interval measure, together with the fundamental theorem of calculus, gives `tL((w(t)-w(0))/t) ≤ ∫₀ᵗL(ẇ)`. Add `g(w(0))` and use `w(t)=x` to obtain the Hopf–Lax lower bound on every admissible action.

Superlinearity of `L` gives a global bound `L(q) ≥ (K+1)‖q‖-M`. Lipschitz `g` then implies `tL((x-y)/t)+g(y) ≥ g(x)-tM+‖x-y‖`, which is coercive in `y`. This continuous function attains its minimum at `y₀`. The straight trajectory `w₀(s)=y₀+(s/t)(x-y₀)` has the endpoint, is C¹, and has constant derivative `(x-y₀)/t`; its action equals the minimum. Thus the action set has the asserted least element and its infimum equals that value.

The growth bound `M` may depend on `L,K`; the minimizer `y₀` and optimal trajectory may depend on `L,g,x,t`. No uniqueness of either is asserted, and no uniform trajectory is claimed. The conclusion contains no new free constant. In every dimension `L(q)=‖q‖²/2`, `g=0`, any `t>0` provides a concrete satisfiable case: the constant trajectory at `x` achieves action and value zero. This is a mathematical nonvacuity witness, not a new compiled test.

## Junk values, readability and strength

Positive time prevents zero division. C¹ regularity and unique interval derivatives prevent `derivWithin` from becoming a spurious zero. Interval integrability is proved in the conclusion for every C¹ curve, preventing the zero value of a nonintegrable Bochner integral. The finite-dimensional point minimum and `IsLeast` ensure the real `iInf` and action `sInf` are neither empty nor unbounded below. The legitimate zero value in the quadratic example is the actual action. The full target is Evans's variational theorem, with no endpoint or vector-space trap and no mathematical counterexample found.

## Mechanical warnings and scope

The supplied read-only coherence output `/private/tmp/lean4mfg-fidelity-coherence.txt` covers 986 notes. Its two failures concern stale generated book/status editions, its three task warnings concern GPSM notes, and its aggregate notice concerns missing upstream notes. It reports no zero-argument `Prop` warning for this statement. Direct inspection also found no such project predicate in this statement's closure. No corresponding Hopf–Lax challenge is named by the note or present in `Challenges/PDEBase/HamiltonJacobi/`; this comparison audits the actual theorem. This fidelity judgment does not certify a fresh build or challenge check.

The usual compact-support/domain-density, scalar L-infinity duality, unsupported vector-target and L1 weak-compactness traps are not used. The space is explicit finite-dimensional Euclidean space with real scalar output. No theorem conclusion is smuggled in through a project bundle; the relevant project declarations are plain functions/predicates, with no structure fields to hide extra assumptions.
