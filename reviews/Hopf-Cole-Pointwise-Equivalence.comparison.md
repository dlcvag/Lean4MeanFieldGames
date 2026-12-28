# Fidelity comparison: Hopf-Cole-Pointwise-Equivalence

Auditor: codex (OpenAI). Date: 2026-11-24. Independent source reconstruction was written before opening the Lean declaration or challenge. Only citation metadata was used to locate the sources; no other comparison or seeded-test expectations were read.

## Source premises and quantifiers (recorded first)

Source checked: Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems*, local `literature/books/GomesPimentelVoskanyan2016.pdf`, printed/PDF p. 58, Theorem 5.14, under heading **5.7. The Hopf-Cole transform**. Bibliography key `GPV` identifies the 2016 book, but this local copy has section numbering different from the note's locator. The source works with classical smooth functions on T^d×[0,T], T>0. It fixes a positive solution m of m_t+div(bm)=Δm with smooth initial m0>k0>0, bounded initial gradient and drift, div b in L^r for r>d, and an upper bound on ∫log m(x,T). It concludes a positive lower bound for m. Its proof introduces w(x,t)=-log m(x,T-t) and obtains -w_t+|Dw|²+b·Dw-div b=Δw (with b evaluated at the reversed time). The pointwise identity requires only m>0, two spatial derivatives and one temporal derivative at the chosen point and one spatial derivative of b. The remaining global bounds serve the final lower-bound estimate and do not enter that identity. Every spatial point and interior time is arbitrary. The source prints the terminal relation w_T=log m0; substitution gives -log m0, so the printed sign is erroneous. No estimate or terminal relation is silently included in the pointwise identity being assessed.

The source does not print a standalone theorem with arbitrary pointwise drift b and zeroth-order scalar c for the forward transform. Such a general identity must be justified as an explicitly identified consequence/project lemma or documented extension of the source calculation, rather than represented as the full source theorem.

## Comparison and verdict

Verdict: PASS

The mathematical Statement and the challenge/production signature agree. The note explicitly isolates the local algebraic Hopf–Cole identity and distinguishes it from GPV's global estimate. The identity is the reversible pointwise calculation in that proof, with the drift and zeroth-order coefficient exposed. It is not presented as establishing the source's lower bound on m. The source locator is inaccurate, as detailed below, but the indicated theorem and page identify the relevant calculation unambiguously.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | `plan.md` section 14 allows concrete Euclidean PDE settings; local passage from periodic coordinates and the d=0 case are justified below. |
| `w : R^d × R → ℝ` | source | The positive function whose negative logarithm is used in the printed calculation, with the local forward-time convention stated in the note. |
| `x : R^d` | source | Arbitrary point of the spatial slice. |
| `t : ℝ` | ruled | `plan.md` section 14, local Euclidean equation; the identity uses only the jet at the point and needs no finite time interval. |
| `wt : ℝ` | typing | Explicit value of the actual time derivative, fixed by `hw_t`; not a freely assumed PDE residual. |
| `b : R^d` | source | The drift coefficient frozen at the point in the source calculation. |
| `c : ℝ` | ruled | `plan.md` section 14, the same concrete local equation with its zeroth-order coefficient exposed; source c=−div b, and the calculation below is valid for every scalar c. |
| `hpos : 0 < w (x,t)` | source | Strict positivity required for the logarithm/reciprocal transformation. |
| `hw_x : ContDiffAt ℝ 2 (fun y => w (y,t)) x` | ruled | `plan.md` section 14: local Euclidean differentiability sufficient for the source's smooth spatial calculation; proved sufficient below. |
| `hw_t : HasDerivAt (fun s => w (x,s)) wt t` | ruled | `plan.md` section 14: local temporal differentiability sufficient for the source's smooth calculation; no mixed derivatives are used. |
| `y` in each spatial slice | typing | Dummy coordinate of the same spatial function. |
| `s` in each temporal slice | typing | Dummy coordinate of the same temporal function. |
| Canonical Euclidean norm, real inner product and Laplacian instances | typing | Upstream representation of the source differential operators; no extra user assumption. |

There are no project-defined structures or predicates in the target signature and no hidden bundle fields. In particular, `HasDerivAt` and `ContDiffAt` are genuine upstream regularity propositions; neither packages the desired PDE as a premise.

**Independent proof and justification of the setting/coefficient generalization.** Put a=w(x,t)>0, v=∇w(x,t), A=Δw(x,t), and u=−log w. The ordinary chain rule gives u_t=−wt/a and ∇u=−v/a. The second spatial chain rule gives Δu=−A/a+‖v‖²/a². The residual
u_t+‖∇u‖²+⟨b,∇u⟩+c−Δu
is exactly −(wt+⟨b,v⟩−ca−A)/a. Since a is nonzero, one residual vanishes if and only if the other does. This is the algebra of the printed source transformation before imposing the equation. Its c=−div b specialization, with time reversed, is precisely the displayed HJ/FP relation in GPV; no global estimate is being inferred from a pointwise identity. Allowing arbitrary frozen b,c is legitimate because the calculation has no derivatives of those coefficients. For positive dimension the local value and divergence of a smooth drift can also be prescribed independently. For d=0, gradients and Laplacians vanish and the equivalence reduces directly to −wt/a+c=0 iff wt−ca=0. Thus the explicit generalization stays in the concrete Euclidean differential setting allowed by `plan.md` section 14 and has an independent proof, rather than using that section as blanket permission for a new analytic theorem.

The spatial C² assumption supplies continuity near x and twice differentiability there; positivity at x gives a positive spatial neighborhood. The temporal derivative assumption similarly gives positivity near t on the temporal slice. Consequently separate slice regularity suffices for every operation in the calculation; no joint or mixed derivative is used. Taking arbitrary real t is appropriate for a local equation, and periodic lifts give the source's torus calculation.

**Source against note and citation check.** The note identifies this as the general pointwise equivalence underlying the source proof and explains that GPV Theorem5.14 instead concludes global a priori bounds. This meets `plan.md` section 7's requirement to disclose a limited statement: the title/Statement say pointwise, and Fidelity says what the source proves beyond it. A formula printed in a proof is source evidence; it need not be numbered as a standalone theorem. Here exposing its coefficients and reversing a nonzero scalar multiplication are the same printed calculation, not an unacknowledged new lower-bound theorem. The local PDF has heading **5.7**, not the note's **5.5**. Theorem5.14 and printed p.58 are correct. This locator should be corrected in a later authorized edit; it is not a counterexample to the mathematical correspondence.

The source also prints w_T=log m0 after setting w=−log m(x,T−t), which has the wrong sign. The source's defining substitution gives w_T=−log m0; for example m0=2 gives opposite nonzero values. The requested note neither asserts a terminal relation nor silently changes it. This source misprint is recorded here because the authorized output is limited to comparisons; no misprint registry file was changed.

**Note against Lean/challenge.** `lean/PDEBase/HamiltonJacobi/HopfCole.lean:121` and `Challenges/PDEBase/HamiltonJacobi/HopfCole.lean:38` have the same binders, hpos/hw_x/hw_t, first `HasDerivAt` conjunct, and biconditional. The c term has sign +c in HJ and −cw in the linear equation, and the drift sign is + on both sides. The note's newly named u_t is exactly −wt/w(x,t); the Lean theorem proves it is the derivative. This is a source-level signature comparison, not a newly run challenge checker or build.

**Definitions and operators.** Body: PASS—the displayed transformation is negative real logarithm and the upstream gradient/Laplacian are the ordinary Euclidean operators under these hypotheses. Carrier/type: PASS—scalar real functions on finite-dimensional Euclidean slices. Representatives: PASS—ordinary pointwise functions, not Lp equivalence classes. Characterization: PASS—nonvanishing w and the chain rules give an actual equivalence, not just consistency with some transform. Choice: PASS—no `Classical.choose` value or derivative selection changes u; `wt` is uniquely pinned by `HasDerivAt`. `Real.log`'s totalization at nonpositive values is unused locally.

**Vacuity, junk, dependence.** w≡1, wt=0, b=0, c=0 satisfy all assumptions and both equations. w(x,t)=exp(αt+⟨v,x⟩) supplies nonconstant positive tests and checks the signs in the residual identity. Strict positivity rules out division by zero. C² plus local positivity ensures genuine first/second spatial derivatives of −log w; temporal derivatives are explicitly certified. There are no integrals. No existential estimate constant is claimed: b,c are arbitrary coefficients, and the transformed derivative depends exactly on wt and w(x,t), as the source chain rule requires.

**Readability, strength and known traps.** Every premise is standard pointwise calculus; no compactness, support or normalization assumption is smuggled in. The target is the full named local equivalence and derivative assertion. It does not establish the source's separate global regularity/lower-bound theorem, which the note acknowledges. Compact-support-on-restricted-measure, L∞ duality, vector-valued integral and L¹ subsequence traps are inapplicable. The relevant derivative and logarithm junk traps are resolved above.

## Mechanical warnings

The coordinator ran read-only `python3 tools/mfg.py coherence`; I read the complete output in `/tmp/lean4mfg-audit-coherence.txt`. Exit status 1 is explained by stale built book and status editions. The three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; an aggregate note reports 388 upstream declarations without notes. None names this statement, and no nullary-`Prop` warning appears for it. This review does not claim global coherence passed, does not audit all upstream declarations, and performs no build or audit registration.
