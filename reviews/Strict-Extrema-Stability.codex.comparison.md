# Fidelity comparison: Strict-Extrema-Stability

Audit by codex, 2026-12-09. Source files were inspected under `literature/` in the shared main checkout;
this worktree has no literature directory. No other system comparison was read.
Citation discovery displayed source references and Fidelity excerpts from the notes
before this reconstruction; complete note reading followed the reconstruction.
This is a procedural limitation relative to the requested source-before-note order.

## Source premises reconstructed before opening implementation or challenge

Tran (2021), `books/Tran2021/chapter1-HJ.tex`, Lemma 1.12,
lines 624–652: fix finite-dimensional real Euclidean space, a continuous u,
a C¹ test function φ and a point x₀ with u(x₀)=φ(x₀) and a strict
local maximum (respectively minimum) of u−φ there. For every ε>0 there
is a continuous u^ε, and u^ε→u locally uniformly as ε↓0. For all
sufficiently small ε there is a nearby local extremum x_ε of u^ε−φ;
there exists a decreasing parameter subsequence ε_j→0 with x_{ε_j}→x₀.
The threshold and choices depend on the functions, touching point and
chosen neighborhood; no universal rate is asserted. The proof uses a
compact small closed ball, the strict boundary gap and uniform convergence.

Process disclosure: an initial citation lookup inadvertently displayed this note, including its first generated signature, before source reconstruction. The implementation and challenge have not yet been opened; this reconstruction is taken directly from the source, but the requested blind ordering was imperfect for this one note.

## Binder and hypothesis classification

Rows cover explicit and implicit parameters, nested hypotheses, and quantified conclusion witnesses. Repeated binders across the named targets have the same classification unless distinguished below. There are no additional project-defined structure fields hidden in these signatures.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ (finite Euclidean dimension) | standing |
| u : ℕ → ℝⁿ → ℝ | source |
| v : ℝⁿ → ℝ, limit | source |
| φ : ℝⁿ → ℝ, test | source |
| x₀ : ℝⁿ | source |
| hu_cont : ∀ k, Continuous (u k) | source |
| hφ_cont : Continuous φ (C¹ weakened to continuity) | ruled (plan.md section 14, The setting; proof sketch below) |
| htend : locally uniform convergence along atTop | source |
| hstrict : strict punctured-neighborhood inequality, with maximum/minimum sign | source |
| k : ℕ in continuity, convergence and eventual extrema | typing |
| y : ℝⁿ in the punctured-neighborhood condition | source |
| r : ℝ, in the two ball targets | source |
| hr : 0 < r, in the two ball targets | source |
| x : ℝⁿ, existential extremum in the ball targets | source |
| x : ℕ → ℝⁿ, existential chosen point family in the subsequence targets | source |
| σ : ℕ → ℕ, existential strictly increasing subsequence | source |
| j : ℕ, subsequence convergence index | typing |

## Source against note; note against Lean

All four claims are correctly distinguished: eventual extrema for every positive radius,
and a family of eventual extrema with a convergent strictly increasing subsequence;
the two minimum statements reverse the strict inequality and use IsLocalMin.
The note explicitly reports the sequence formulation, absent normalization, and
continuity rather than C¹ for φ. The source's continuous-parameter conclusion is
recovered sequentially if needed by choosing a sequence of parameters tending to zero;
these targets do not falsely claim to quantify over every real parameter.
The generalization serves the neighboring viscosity stability results.

Independent proof sketch: continuity of v follows from locally uniform convergence.
Choose a sufficiently small closed ball inside the strictness neighborhood and
inside the prescribed radius. On its boundary the continuous difference has a
strict positive gap below its central value. Uniform convergence on this compact
ball transfers that gap for all sufficiently large k. A maximizer is then interior,
hence an ambient local maximum. In dimension zero the single point is already a
local extremum; no nonempty sphere is needed. Pick increasing indices past the
thresholds for radii tending to zero. Fill the other sufficiently late indices
using a fixed ball. Negating the functions proves both minimum targets. This
proof uses no derivative and no equality of the central values, and justifies
the section 14 generalization without taking the implementation on trust.

## Definitions, dependence, vacuity and traps

The punctured filter condition says exactly strict local extremality; IsLocalMax
and IsLocalMin are non-strict local extrema. Their bodies and Euclidean carriers
match the prose. They apply to actual functions, not a.e. classes; changing a
representative can change a local extremum, as it should. There is no arbitrary
choice or junk-value branch in the predicates. Classical choices of maxima and
subsequences in a proof do not weaken their quantified conclusions.

Thresholds may depend on u,v,φ,x₀ and r; the selected points and subsequence may
depend on all input data. No uniform rate or uniqueness is asserted. The note
correctly leaves finitely many x_k unconstrained. Taking u_k=v=−‖x−x₀‖², φ=0
is a nontrivial maximum witness; use the positive square for minima.
No integral, derivative, division or false compactness inference enters the
statements. Scalar finite-dimensional targets avoid vector and duality traps.
The n=0 case is harmless rather than an assumption making all dimensions vacuous.
These are actual extremum-stability conclusions, not an assumed compactness lemma.
The source references and theorem locations agree; the source's subsequence proof
needs indices chosen sufficiently small to tend to zero, which is always possible.

The mathematical comparison passes; the initial ordering caveat above remains a
limitation of this audit's procedure, not a claim that the first signature was unseen.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` returned “1078 notes, 0 problems”. It printed no warning for this note or its statement closure, including no nullary Prop warning. The five unrelated warnings concern open tasks FGU-MAIN-CONGESTION, FGU-MAIN-SIMPLE-POWER, GPSM15-PARAMETER-LEMMA, GPSM15-PARAMETER-REMARK and GPSM16-PARAMETER-LEMMA; none concerns these declarations. The aggregate notice about 426 undocumented upstream declarations is not a statement-specific warning.

The production signatures and corresponding challenge signatures were compared as text and agree exactly. This is a fidelity audit, not a fresh kernel replay or build. No other comparison or seeded-test fixture was consulted.

Verdict: PASS

Reason: the stated mathematical conclusions match the note and challenge, with
source differences disclosed and justified above; no excess assumption, false
quantifier, or junk-value weakening was found. The procedural caveat above
limits the audit process, not this mathematical verdict.

Form validation: `mfg.py audit-form` was run on this comparison; its final result
is recorded with the batch validation.
