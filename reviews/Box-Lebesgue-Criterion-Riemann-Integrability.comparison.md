# Fidelity comparison: Box-Lebesgue-Criterion-Riemann-Integrability

Auditor: codex (OpenAI); 2026-11-24.

## Source premises reconstructed first

Source inspected before opening Lean or challenge: `literature/books/foundations/Friedman1982.pdf`, §2.11, printed pp.61–64 (PDF leaves 34–36), especially Theorem 2.11.1, p.62. Citation metadata and citation-bearing sentences were used to locate the passage. This is the one-dimensional source; it does not print a multidimensional theorem.

Standing setting: a finite closed real interval [a,b] with a<b, a real function f defined on the entire interval, and Lebesgue measure. Theorem 2.11.1 universally quantifies bounded f and says Riemann integrability iff continuity at almost every point. Riemann sums use tags in closed subintervals, so endpoint values are part of the bounded function and endpoint discontinuities are harmless null exceptions. No initial measurability of f is required. Boundedness is initially assumed by the source's definition and is part of the unrestricted characterization. The expected finite-dimensional extension quantifies a nondegenerate coordinate box and a real function on it, with ordinary volume and relative continuity a.e.; its truth needs a separate proof sketch rather than attribution as the printed theorem.

## Comparison and verdict

Verdict: PASS

The note discloses exactly how it goes beyond Friedman's one-dimensional Theorem 2.11.1 and does not attribute the box theorem as printed there. The extension to finite coordinate boxes is admissible under plan.md section 14, with an identified use in the interval corollaries and Euclidean integration and the independent proof below. It is a generalization of a checked printed theorem, not an unsupported source-free assertion. Keeping `sources: []` avoids inventing a canonical citation key; the human-readable citation is checkable in the local book.

The source initially quantifies bounded f. The note instead puts boundedness on the right of an iff; deriving boundedness from convergence of all tagged sums is essential for this strengthening and is checked below. Both `lean/AnalysisBase/Lp/RiemannLebesgue.lean:379` and `Challenges/AnalysisBase/Lp/RiemannLebesgue.lean:40` give exactly this iff. They use actual relative continuity of f, not existence of a continuous a.e. representative, and the closed box for both boundedness and continuity. Values outside the closed box do not matter. The title and Statement say box, not interval.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `ι` | typing | Does not impose mathematical data. |
| `ι : Type*` | ruled | Coordinate index for the finite-dimensional extension, plan.md section 14; proof below. |
| `[Fintype ι]` | ruled | Finite dimension of the Euclidean box, plan.md section 14; proof below. |
| `I : BoxIntegral.Box ι` | ruled | Nondegenerate coordinate box instead of an interval, plan.md section 14; proof below. |
| `I.lower : ι → ℝ` | ruled | Lower endpoints in each coordinate; same section 14 extension. |
| `I.upper : ι → ℝ` | ruled | Upper endpoints in each coordinate; same section 14 extension. |
| `I.lower_lt_upper : ∀ i, I.lower i < I.upper i` | standing | The source's strict interval ordering, coordinatewise; excludes zero-width boxes. |
| `i` in `I.lower_lt_upper` | typing | Coordinate index of that order condition. |
| `f : (ι → ℝ) → ℝ` | ruled | Real-valued function in the section 14 finite-dimensional extension; proof below. |
| Existential integral value in `BoxIntegral.Integrable` | source | Proper convergence of tagged sums to a finite real value. |
| Boundedness witness implicit in `Bornology.IsBounded` | source | Friedman's boundedness requirement, now part of the characterization. |
| `x` under the restricted-volume a.e. quantifier | source | Continuity is asserted at almost every point of the integration domain. |
| Points approaching `x` in `ContinuousWithinAt` | source | Continuity from within the closed domain, so endpoint/outside values are correctly handled. |

`Box` is upstream Mathlib, not a project bundle, but its three fields are included to expose nondegeneracy. There are no project-defined bundles or hidden hypothesis fields in the statement. `IntegrationParams.Riemann` is a fixed upstream value: `bRiemann=true` (uniform mesh), `bHenstock=true` (tags in closed subboxes), and `bDistortion=false` (no shape restriction). These are the source's tagged Riemann convention, not assumptions about f.

## Independent proof of the generalization

For necessity, convergence of all sufficiently fine tagged sums gives a partition P such that all its tag choices lie within 1 of the integral. Fix a subbox J and vary only its tag between y and z in its closed box. Then |J|·|f(y)−f(z)|≤2. Because |J|>0, f is bounded on each closed J, and their finite union is the entire closed I. For continuity, fix η>0. On every subbox meeting a point with relative oscillation >η in its interior, choose high and low tags whose values differ by >η. The difference of the resulting sums bounds η times the total volume of such boxes. Riemann convergence makes that total arbitrarily small. Partition faces have measure zero; taking η=1/k shows that the discontinuity set is null.

For sufficiency, boundedness controls the contribution of a small open cover of the null discontinuity set. On the compact complement, continuity yields uniformly small oscillations in sufficiently fine subboxes. Splitting an upper-minus-lower Darboux sum between the two regions gives an arbitrarily small difference, so the tagged sums converge in R. This argument works in every finite dimension, with compactness and the finite-volume box in exactly the roles played by a finite interval. In dimension zero there is one point and every tagged sum equals f at that point. This proves the allowed section 14 generalization without importing an unproved new premise.

No universal constant or extra witness is promised. The integral and a boundedness bound may depend on f and I; the source makes no narrower dependence claim.

## Definitions and adversarial checks

Definition body: PASS. Upstream `HasIntegral` is convergence of tagged sums along full partitions, `Integrable` is existence of a limit, and `Box.Icc` is the product of closed coordinate intervals. Carrier/type: PASS, finite real coordinate space and scalar real values. Representative independence: PASS in the relevant sense, dependence only on values on the closed box; pointwise Riemann integrability is deliberately not invariant under arbitrary null-set modifications. Characterization: PASS, both directions include all tags and actual continuity of f. Arbitrary choice: PASS; `Integrable` is existential and does not test the totalized value of `integral`.

For example, f=0 and constants satisfy both sides. On [0,1], the indicator of the rationals is bounded but discontinuous everywhere and is not Riemann-integrable; modifying zero on a null set therefore does not falsely make this test pass. A function with a jump at a single point is permitted. Unbounded f on the closed box fails the left as well as the right. The strict coordinate inequalities imply positive finite volume, avoiding a zero-volume loophole; the empty index set is correctly a mass-one singleton, not a zero-volume exceptional case.

No integral value, derivative, or division is in the theorem's conclusion, so totalization cannot prove this iff vacuously. Standard notions suffice for readability. It is the complete box criterion, not a one-direction substitute. The result is real-valued, avoiding an unjustified extension of the a.e.-continuity criterion to arbitrary infinite-dimensional Banach targets. The compact-support, L-infinity-duality and L¹-weak-compactness traps do not occur.

## Mechanical warnings and scope of verification

The parent auditor ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because generated book/status editions were stale, with three unrelated GPSM task warnings and a global notice concerning 388 undocumented upstream declarations. It printed no warning specific to this statement and no zero-argument `Prop` warning for its closure. This is not a claim that the whole coherence gate passed. The source, statement, challenge, relevant definitions, and proof text were inspected; this audit did not rebuild Lean or record an approval.
