# Fidelity audit: Mathlib-Continuous-Linear-Map-Lp-Pairing

## Source premises (recorded before reading the note body or Lean declarations)

The note metadata identifies upstream Mathlib and has `sources: []`. There is no paper citation to verify in `literature/`. The source is the pinned upstream documentation in `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/Holder.lean`, read separately from its declarations.

For a scalar field 𝕜, normed spaces E, F and G, a measure μ on α, conjugate extended exponents p and q, and continuous bilinear B : E × F → G, construct a continuous bilinear map on Lp E p μ × Lp F q μ by integrating B(f(x),g(x)). Both endpoints (1,∞) and (∞,1) belong to the conjugate range. This is a pairing, not a representation theorem for all bounded linear functionals. Exact scalar and completeness conventions must be checked in the declaration.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| α : Type | typing |
| 𝕜 : Type | typing |
| E : Type | typing |
| F : Type | typing |
| G : Type | typing |
| m : MeasurableSpace α | source |
| μ : Measure α | source |
| p : ENNReal | source |
| q : ENNReal | source |
| NontriviallyNormedField 𝕜 | standing |
| NormedAddCommGroup E | standing |
| NormedAddCommGroup F | standing |
| NormedAddCommGroup G | standing |
| NormedSpace 𝕜 E | source |
| NormedSpace 𝕜 F | source |
| NormedSpace 𝕜 G | source |
| Fact (1 ≤ p) | source |
| Fact (1 ≤ q) | source |
| p.HolderConjugate q | source |
| NormedSpace ℝ G | standing |
| SMulCommClass ℝ 𝕜 G | standing |
| CompleteSpace G | standing |
| B : E →L[𝕜] F →L[𝕜] G | source |
| f : Lp E p μ, argument of the resulting map | source |
| g : Lp F q μ, argument of the resulting map | source |

## Comparison and definition checks

Verdict: PASS

Source against note: both construct the integral pairing induced by a given bounded bilinear B. The note correctly includes the scalar and completeness conventions omitted from the abbreviated module overview. Those conventions occur in `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/Holder.lean:38` and line 138. There is no completeness assumption on E or F and none is needed.

Note against Lean: at upstream line 149, `lpPairing` composes `B.holderL μ p q 1` with postcomposition by `L1.integralCLM' 𝕜`. The integral identity is proved at line 152. The argument exponents are extended nonnegative reals with both lower-bound instances and the conjugacy class; no finite-exponent restriction appears.

Definition body: PASS, precisely the stated composition and integral. Carrier/type: PASS, the curried continuous bilinear type and all scalar actions agree. Representative independence: PASS; replacing either input by an a.e.-equal representative changes the bilinear integrand only on the union of two null sets, so its integral is unchanged. The upstream equality proof explicitly uses `integral_congr_ae`. Characterization: PASS, not just an unspecified bilinear map. Arbitrary choice: PASS; Lp representatives may use choice, but the resulting map does not depend on which representatives are used.

Vacuity and junk: zero functions witness both Lp domains. For arbitrary inputs, the bilinear bound and Hölder give an integrable G-valued product; completeness of G prevents the incomplete-target zero fallback. There is no theorem asserting that a zero-valued integral implies zero integrand. At (1,∞) and (∞,1) the same estimate works. The displayed bound follows by the integral norm inequality and Hölder, with constant exactly ‖B‖, depending only on B and the fixed norm structures, not on f or g. No measure-dependent finiteness constant is hidden.

The codomain is a space of bounded functionals only in the indicated scalar special case, and the note does not claim every functional is represented. In particular it does not assert (L∞)*=L1. This is the full advertised pairing definition, not a weak substitute for a duality theorem; its generality serves vector-valued pairing estimates.

## Mechanical checks and scope

All binders above are those of the pinned upstream declaration, with internal quantifiers listed where needed. Universe levels are typing parameters. No project-defined structure or bundle occurs, so there are no hidden project fields to classify; upstream Lp, continuous-linear-map, topology and measure bundles have their usual meanings described above. Default measure arguments are elaboration defaults, not extra hypotheses.

For mechanical warnings I ran the exact read-only `coherence.disguised_theorems` checker used by `mfg.py coherence`, restricted to these ten notes and the existing production export, without invoking its rebuild/record-loading wrapper. Each of the ten declarations is present and has an empty project-local closure; the checker returned no warnings. No argument-free project Prop is hidden in these definitions. I did not run a rebuild or read another auditor's comparison. These are upstream definitions with no challenge, not theorem proofs awaiting kernel validation.

The remaining known traps (compact support versus support inside an open domain, identification of the full L∞ dual, and weak subsequences from mere L1 boundedness) are not asserted here. Where relevant, vector-valued and representative issues are addressed explicitly above. No source misprint is being silently repaired, and no external paper correspondence is claimed.

Validation: `mfg.py audit-form` accepted this comparison. No audit record was written.
