# Fidelity comparison (codex)

## Source premises and quantifiers

Source checked directly in `literature/books/Tran2021/` (the shared literature copy), with bibliography key `tranHamiltonJacobiEquationsTheory2021`. This reconstruction precedes reading the Lean and challenge.

`chapter-weakkam.tex:17–29`: throughout the chapter H is C^2 on T^n x R^n, and some theta>0 bounds its momentum Hessian below by theta I and above by theta^{-1} I, uniformly in position and momentum. L is its Legendre transform, C^2 with analogous bounds. We work at P=0, c=Hbar(0), with periodic Lipschitz functions, represented on R^n when convenient.

`chapter-weakkam.tex:215–234,2050–2097`: a backward characteristic is C^1 on (-infinity,0], and for every t2<t1<=0 the increment of v equals the integral of L+c. Remark 7.47 calls the corresponding two-sided minimizer a calibrated curve on R; for every critical Lipschitz subsolution u and every real t, its increment from y=gamma(0) equals the oriented action from 0 to t. Subtracting two such identities gives calibration on every ordered subinterval. The source's action class is absolutely continuous paths. A general predicate for an arbitrary time set, function, and real level is an abstraction of that identity, not an assertion that every such function is a subsolution.


## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning / source correspondence |
|---|---|---|
| `n : ℕ` | standing | Finite-dimensional real spatial coordinates. |
| `L : Euc n → Euc n → ℝ` | source | Position-velocity Lagrangian in the action identity. |
| `c : ℝ` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, 13 December 2026) | A parameterized calibration definition; theorems impose the desired level. |
| `u : Euc n → ℝ` | source | The function whose increment is calibrated. |
| `γ : ℝ → Euc n` | source | Curve represented on the whole time line; conditions only concern I. |
| `I : Set ℝ` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, 13 December 2026) | Time interval as a parameter; the body enforces interval convexity. |
| Calibration time `s₁ : ℝ` | source | Every first time. |
| Calibration membership `s₁ ∈ I` | source | First time lies in the calibration interval. |
| Calibration time `s₂ : ℝ` | source | Every second time. |
| Calibration membership `s₂ ∈ I` | source | Second time lies in the calibration interval. |
| Calibration ordering `s₁ ≤ s₂` | source | The source uses strict ordering; equality gives the tautological zero-length identity. |
| Calibration interval inclusion `[s₁,s₂] ⊆ I` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, IsCalibratedOn) | Makes the source interval convention explicit and excludes sets with gaps. |
| Calibration `AbsolutelyContinuousOnInterval γ s₁ s₂` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, IsCalibratedOn) | The source action class; automatic for the C¹ paths used in the theorems. |
| Calibration `IntervalIntegrable (L(γ, derivWithin γ I))` | standing | Finite action on each compact interval; no nonintegrable integral assigned zero. |
| Calibration increment/action equality | source | u(γ(s₂))-u(γ(s₁)) equals the integral of L+c, with this sign and orientation. |
| Action integration variable `s : ℝ` | typing | Lebesgue integration in time; endpoints have measure zero. |

## Comparison and definition verdicts

`lean/PDEBase/Spec/Control/EulerLagrangeFlow.lean:44–51` contains exactly the four clauses of the Statement, in the same order. The source `char` identity has t₂<t₁; allowing equality changes nothing, since the interval action and increment both vanish. Requiring all compact subintervals makes the definition local on unbounded time intervals. It does not demand an integrable action on the entire half-line or real line.

The book gives an identity, not a standalone definition for arbitrary u,L,c,I. The note says so, and owner decision 6 in `docs/proposals/TRAN-CH7-STATEMENTS.md:879–888` records this Spec definition. Its broader parameters make it usable for the finite-interval project lemma without claiming that an arbitrary calibrated u is a subsolution. In the source setting the predicate is precisely equality in the path domination inequality. On a two-sided curve, subtraction of the identities from 0 to each time gives the ordered-subinterval identity, including intervals crossing zero.

- **Body: PASS.** Universal endpoint quantifiers, inclusion, absolute continuity, integrability and oriented equality are all present.
- **Carrier/type: PASS.** It is a predicate on pointwise Euclidean paths and functions, not a definition on equivalence classes of velocities. Empty and singleton I impose only the expected empty/zero-length conditions.
- **Representative independence: PASS.** Changing the extension outside I cannot affect `derivWithin γ I` on I or the integral. Almost-everywhere derivatives suffice because the path itself is absolutely continuous on every compact subinterval. For periodic u,L, two continuous lifts of a torus path differ by a fixed lattice vector on the interval; the identity and action are invariant. No claim of such invariance is made for nonperiodic arbitrary parameters.
- **Characterization: PASS.** On an interval it is exactly local absolute continuity plus finite action and the calibration identity. Under the subsolution hypothesis used in applications, domination shows that every arc minimizes the action. For general u it deliberately says only the four clauses, not minimization. For a set with a gap, selecting endpoints on opposite sides violates inclusion, so isolated sample times cannot fake an interval curve.
- **Arbitrary choice/junk values: PASS.** No chosen witness enters the body. Derivative values can be default values on a null set of nondifferentiability, but absolute continuity gives the genuine derivative almost everywhere. At interior points of [a,b]⊆I the within derivative equals the ordinary derivative; endpoints do not affect the integral. The explicit interval-integrability clause, together with finite-interval integrability of c, prevents a nonintegrable action being assigned zero.

For a concrete adverse test, with L(v)=|v|²/2, c=0 and u=0, a step path and the Cantor path each have derivative zero almost everywhere. The equality alone would accept them. The current absolute-continuity clause rejects both on intervals containing their jump or singular variation. A smooth curve observed only at I={0,1} is rejected by the inclusion clause. Thus the new guards address both failure modes independently. No claim is made that equality alone supplies regularity.

Nonvacuity is immediate from a constant curve and constant u with L(v)=|v|²/2 and c=0 on any interval. A nonconstant finite arc also works: in dimension one, u(x)=dist(x,Z), c=1/2, L(v)=v²/2, γ(s)=1/8+s on [0,1/8]. Both sides of each calibration identity equal b-a. All parameters, time orientation and velocity sign are readable in ordinary variational language. There are no project structure fields hidden in this definition.

Verdict: PASS
The current predicate encodes the intended finite-action, absolutely continuous calibration identity and rules out the derivative/integral default-value counterexamples.

## Mechanical warnings and scope

Ran `mfg.py coherence` without `--write`. It printed no argument-free-Prop warning for this statement (indeed no `warning:` line), but reported the existing out-of-date `docs/ledger.csv` and 367 upstream declarations without notes project-wide. Those are not passing build results. The actual Spec bodies and challenge text above were inspected as well: their predicates have data parameters and no fixed, unproved proposition is smuggled into a hypothesis. No records or generated files were changed. This is a fidelity audit of statements, not a claim that the open targets have proofs; no build or kernel replay was performed.

The four listed traps about compact support on restricted measures, the dual of L-infinity, vector-valued compactness and weak compactness of bounded L-one families are not used here. The vector space is explicitly finite-dimensional real Euclidean space.

Form validation: `mfg.py audit-form` is run on this report with the other five comparisons. No other system's comparison was read.
