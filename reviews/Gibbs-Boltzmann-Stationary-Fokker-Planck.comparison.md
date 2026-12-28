# Fidelity comparison: Gibbs-Boltzmann-Stationary-Fokker-Planck

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises, recorded before opening the note body or Lean

Front matter was consulted to locate the citation; that preliminary output included its summary. The note body and all Lean were still unopened. The reconstruction below was written after reading the source, before opening the note body, implementation, or challenge. No other comparison or audit fixture was read.

Gomes–Pimentel–Voskanyan, Regularity Theory for Mean-Field Game Systems, bibliography key GPV, local PDF Chapter 2 §2.3, printed/PDF p. 16. The source works on ℝᵈ with integer d≥1, viscosity 1, and smooth classical functions. In the system −Δu+|Du|²/2+β|x|²=ln m+H̄ and −Δm−div(m Du)=0, the substitution m=μ exp(−u) solves the second equation. This substitution precedes the specialization u=α|x|². The full example assumes β<0, selects α>0 solving 2α²+α+β=0, and chooses μ so ∫m=1. The differential identity itself is local and independent of the first equation and normalization; it needs a constant μ and C² potential u. A positive-viscosity version follows by differentiating μ exp(−u/ν), ν>0; the source does not print that parameter. No claim that every C² potential has a normalizable exponential may be inferred.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Comparison |
|---|---|---|
| `d : ℕ` | ruled | The positive dimensions are from GPV; allowing zero is a concrete Euclidean generalization under plan.md section 14. The empty trace and unique zero-dimensional gradient make the identity true there. |
| `ν : ℝ` | ruled | Plan.md section 14, concrete MFG setting; the positive-viscosity generalization is disclosed in Fidelity and proved below by the chain rule. |
| `hν : 0 < ν` | ruled | Plan.md section 14; the source uses ν=1, and this is its nondegenerate positive-viscosity version. |
| `c : ℝ` | ruled | Plan.md section 14; the local differential identity is homogeneous in the arbitrary constant c. Signed c is allowed because the Statement calls m a function and asserts neither positivity nor normalization. Proof below. |
| `u : EuclideanSpace ℝ (Fin d) → ℝ` | source | The potential in the exponential substitution, before the Gaussian specialization. |
| `hu : ContDiff ℝ 2 u` | ruled | Plan.md section 14; the concrete classical differential identity needs only C², as checked below, rather than the source's smooth examples. |
| local `m x = c * exp (-u x / ν)` | source | The explicit substitution, with the disclosed viscosity rescaling. It is a definition, not a free witness. |
| `x` in the zero-flux conclusion | source | Every Euclidean point; the source substitution is pointwise. |
| `x` in the stationary Fokker–Planck conclusion | source | Every Euclidean point, with the same m and u. |

There are no project-defined structures or bundles in this signature. Euclidean inner products and traces are standard Mathlib constructions.

## Source against note; note against Lean

GPV §2.3 gives this substitution before choosing the quadratic potential, so isolating the differential identity does not silently substitute a Gaussian special case for a general existence theorem. The note states exactly which part of the example is being extracted, and discloses arbitrary positive viscosity, signed c, finite dimension including zero, and C² regularity. It asserts no mass condition or Hamilton–Jacobi equation. These choices serve the explicitly identified Gaussian, isotropic, and periodic MFG applications.

`lean/MFG/LinearQuadratic/StationaryIsotropic.lean:186` and `Challenges/MFG/LinearQuadratic/StationaryIsotropic.lean:26` have matching signatures: C² regularity of m, zero flux, and the stationary PDE with signs `−ν Δm − div(m∇u)`. The trace of the derivative of the gradient is the Euclidean Laplacian; the trace of the derivative of the vector field is its divergence. Scalar multiplication and multiplication of the trace have the correct types. The Statement's wording “function” is important: a negative c is not a probability density, even though the summary and code docstring use “density” informally.

## Independent proof of the generalization and definition checks

For every positive ν and real c, smooth composition gives m∈C² and
`∇m = −(m/ν)∇u`. Multiplying by ν yields `ν∇m+m∇u=0`. Both vector fields are C¹, so differentiating this identity and taking its trace yields the displayed PDE. This proves the generality allowed under plan.md section 14 directly, without any integrability or normalization assumption. For d=0 both vector fields and traces are zero. The case c=0 is an ordinary zero solution, not inconsistent premises.

For the local definition m: body PASS (the stated exponential); carrier PASS (a real-valued function, with no positivity claim); independence of representatives PASS (ordinary pointwise functions, no quotient); characterization PASS (exactly the prescribed Gibbs function, not an existential surrogate); arbitrary-choice check PASS (no `choose`, default branch, or unspecified normalization).

There are no existential constants or witnesses: m depends only on c,ν,u, as in the formula. In particular no claimed normalizing factor is allowed to depend on x. The assumptions are inhabited, for example by d=1, ν=1, c=1, u(x)=x². Positive viscosity rules out zero division. C² regularity ensures every gradient and Fréchet derivative in the conclusion is genuine. No integral can take a junk value. The theorem has the full declared differential conclusion and does not pretend to prove the source's full normalized Gaussian MFG example. None of the compact-support, duality, or weak-L¹-compactness traps is involved.

The read-only `python3 tools/mfg.py coherence` command emitted no note-specific or argument-free `Prop` warning here. Global stale-book failures do not concern this mathematical comparison. No build or audit record was run or changed.

Verdict: PASS

The note accurately separates the local Gibbs–Boltzmann identity from the larger example, states its generalization openly, and the elementary differentiation argument verifies every added parameter and boundary case.
