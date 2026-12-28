# Fidelity comparison — Log-Density-Lp-Split-Bound

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

GomesPimentelVoskanyan2016.pdf, printed p. 84, Lemma 9.2: m:T^d→R_+ is integrable with integral one; for every real p>1 there is C>0 controlling integral |log m|^p by C+C times integral over {m≤1} of (log(1/m))^p. The proof bounds (log z)^p by C_p z on z>1, so C depends only on p and the high-density contribution uses mass one. Positive density and extended nonnegative integrals are the natural interpretation when the low-density integral diverges; the printed lemma assumes no log-integrability.

Verdict: FAIL

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| α : Type* | ruled | plan.md section 14, general measure Lp estimate; proof below |
| MeasurableSpace α | typing | Sigma algebra required to type the measure |
| p : ℝ | source | Real exponent |
| hp : 1 < p | source | Printed Lemma 9.2 range; endpoint omission discussed below |
| C : ℝ, existential before μ,m | source | Universal estimate constant |
| 0 < C | source | Positive constant |
| μ : Measure α | ruled | plan.md section 14, arbitrary measure rather than torus volume |
| m : α → ℝ | source | Density |
| Integrable m μ | source | Integrable density |
| a.e. x and 0 < m x | ruled | plan.md section 14, a.e. representative form of positive density |
| ∫ m = 1 | source | Unit mass |
| IntegrableOn (log(1/m))^p {m≤1} μ | excess | Absent from Lemma 9.2; Fidelity does not disclose this as a restricted finite-integral case |

## Comparison and adversarial checks

The declaration at `lean/AnalysisBase/Lp/RegularityInequalities.lean:58` and its challenge match the note’s conditional Statement. The actual mathematical conditional is true and avoids junk integrals: Integrable m and positivity protect mass and logarithms; the sublevel integrability assumption together with the high-density bound implies integrability of the whole conclusion. Positivity is only needed a.e.; arbitrary values on a null set do not affect either integral.

Independent proof for the general-measure formulation (plan.md section 14): on {m>1}, (log m)^p≤p^p m, so that integral is ≤p^p by unit mass. On {0<m≤1}, |log m|=log(1/m). Summing proves the estimate with C=p^p≥1 and also global integrability when the low-density term is integrable. The implemented witness is exactly p^p, independent even of α and its sigma algebra (although those are bound before the existential in Lean), as well as independent of μ,m and dimension.

Fidelity fails because the printed source assumes no sublevel log-integrability, whereas this statement requires it and the Fidelity section describes only the measure-space generalization. Plan.md section 7 permits a restricted case only when Fidelity plainly says it proves less. That disclosure is missing. The added premise is not merely typing: an extended nonnegative-integral statement covers strictly more densities.

Concrete counterexample to the added premise being implied by the source: on the unit torus represented by (0,1), let m(x)=c exp(-1/x), where c normalizes its positive finite integral to one; set a positive value at the identified endpoint. Then m is positive and integrable with mass one. For all sufficiently small x, m≤1 and log(1/m)=1/x-log c, so the sublevel p-th logarithmic moment diverges for every p>1. The source still applies as an extended-integral inequality (∞≤∞); this Lean contract cannot be applied. This does not refute the conditional Lean theorem.

There is a second endpoint issue under plan.md section 14: the same split estimate holds at p=1, with (log z)≤z on z≥1 and C=1. The note gives no reason for excluding that finite endpoint. The p=∞ integral-power formula needs a different formulation, but that does not justify omitting p=1. A constant density m=1 on a probability space witnesses satisfiability. No hidden project bundles or fixed propositions occur; the issue is loss of source coverage, not vacuity. No scalar-duality, support, or compactness trap applies.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
