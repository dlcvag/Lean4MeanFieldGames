# Fidelity comparison — Lipschitz-Flow-Stability

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

Brezis2011.pdf, printed pp. 184–185, Theorem 7.3: E is a Banach space, F:E→E satisfies ||Fu-Fv||≤L||u-v|| for every u,v. For each initial value there is a unique C^1 solution on [0,∞). The printed uniqueness proof uses the integral difference estimate and Gronwall for equal initial values; the explicit estimate for unequal initial values is a consequence, not a displayed theorem on these pages. Expected consequence: for any two given solutions and every t≥0, distance at t is bounded by exp(Lt) times initial distance.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| E : Type* | ruled | plan.md section 14: normed-space estimate for given trajectories; proof below |
| NormedAddCommGroup E | standing | Normed vector structure |
| NormedSpace ℝ E | standing | Real vector structure |
| F : E → E | source | Globally Lipschitz autonomous vector field |
| L : ℝ≥0, including its nonnegativity | standing | Nonnegative Lipschitz constant |
| hF : LipschitzWith L F | source | Uniform Lipschitz estimate for every pair of states |
| u : ℝ → E | source | First given trajectory |
| v : ℝ → E | source | Second given trajectory |
| hu; every s≥0 and its membership premise | source | u solves the ODE on the half-line |
| hv; every s≥0 and its membership premise | source | v solves the same ODE |
| t : ℝ | source | Arbitrary observation time |
| t ∈ Ici 0 | source | Nonnegative time interval |

## Comparison and adversarial checks

The source comparison is to the uniqueness/stability argument, not the existence conclusion of Theorem 7.3. The explicit unequal-initial-data bound is a consequence of that argument; the note accurately calls it the estimate accompanying that theorem and does not claim existence. The source gives C¹ solutions; here the derivatives are prescribed by continuous F, so the within-derivative hypotheses yield the corresponding one-sided C¹ regularity on the half-line. Values of u,v at negative times are immaterial.

The signature in `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean:83` equals the challenge, including t=0 and the order of the exponential bound. Independent proof justifying normed rather than Banach E (plan.md section 14): embed E isometrically in its completion. On [0,t] the difference of the embedded trajectories has continuous derivative equal to the embedded F(u)-F(v). The fundamental theorem and triangle inequality give w(t)≤w(0)+L∫₀ᵗw(s)ds. Scalar Gronwall yields w(t)≤exp(Lt)w(0). No existence theorem in incomplete E is invoked. This abstraction serves the usual functional-analysis ODE estimate.

The factor depends only on the supplied L and t, and the other factor only on initial distance. There is no new constant or witness. `HasDerivWithinAt` on the nonisolated half-line rules out arbitrary derivative defaults; continuity at zero follows too. F=0 and two constant trajectories supply examples, L=0 is valid, and t=0 gives equality. No project definitions or choice-dependent objects occur. This is the full claimed stability estimate, with no support, duality, or weak compactness trap.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
