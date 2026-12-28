# Fidelity audit: GU-Conjugate-Exponent

Auditor: codex (OpenAI), 28 November 2026. Independent comparison; no other auditor's comparison read.

## Source premises recorded before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, cited by `gomesExistenceStructureFirstOrder2026`. Checked the registry pin and bibliography. The local unpinned main.tex differs only editorially in the relevant mathematics (checked by a full diff).

Standing setting (Problem 1 and section 2.1): finite T > 0; spatial flat unit torus of dimension d; Q = (0,T) × torus, with Lebesgue product measure. Functions are real valued unless a spatial vector is specified. H is measurable, continuous in (p,m) and differentiable in p with continuous p-gradient, for almost every (t,x), on p in R^d and m >= 0. Initial m0 is continuous nonnegative; terminal uT is C1. BV means L1 with finite distributional derivative; the paper additionally works with an absolutely continuous spatial derivative Du in L1. The time derivative splits uniquely into an L1 density and a singular signed measure. Boundary values of BV functions are interior traces, not arbitrary point values.

Basic Power Growth, equation eq:alpha.beta and the text after eq:assH.lower.simple: alpha > 1 and beta > 1 are fixed real exponents, and beta-prime is exactly beta/(beta-1). Thus beta-prime > 1 and 1/beta + 1/beta-prime = 1. No endpoint beta=1 is used.

## Version and mechanical checks

Current exported fingerprint: `41cd1ea84066275a471d84d638e817eacc7e17168cdb9c8c89be72282cfa9342`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` ran against an already-current export, without rebuilding or writing the ledger. It emitted no warning for this note and no argument-free Prop warning in these fourteen closures. Its two failures concern stale generated book editions; its five task warnings concern other notes (including GPSM15-Lemma-Parameters and GPSM15-Remark-Threshold), and it reports 388 unnoted upstream declarations globally. These are not mathematical evidence against this definition. No other comparison or seeded-test fixture was read.

## Binder and hypothesis inventory

Each constructor repeats the parameters of its structure and takes exactly the fields listed below. Repeated binders are listed once with their scope. Upstream Mathlib structures are not project-defined bundles.

| Binder or hypothesis | Classification | Source or interpretation |
|---|---|---|
| beta : R | source | The source exponent is >1; the Statement explicitly extends the formula to all reals with division by zero set to zero. |

## Comparison and definition checks

The body beta/(beta-1) is exactly the source formula, and the note places the beta=1 fallback in the Statement itself. For beta>1 the denominator is positive, beta-prime>1 and elementary cancellation gives 1/beta+1/beta-prime=1. Example: beta=2 gives beta-prime=2. Neither beta>1 nor a positivity proof is concealed in a bundle here; callers wanting a Holder conjugate must supply that range, as the paper and the growth structure do.

- Body: PASS; division and subtraction in the correct order.
- Carrier/type: PASS; a total real function with its exceptional convention expressly printed.
- Representative independence: PASS; real numbers, no representatives.
- Characterization: PASS on beta>1; the declared extension at and below 1 is not claimed to be a Holder exponent in that range.
- Arbitrary choice: PASS; no witness selection. The beta=1 zero value is disclosed, not used as a Holder conjugate.

This definition alone does not justify using ENNReal.ofReal beta-prime at negative exponents: that is a separate caller issue. It makes no theorem, endpoint L-infinity, duality or compactness assertion. No integral or derivative can vanish by convention here.

Verdict: PASS — exact source formula and an explicit totalization in the Statement.
