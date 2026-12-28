# Fidelity comparison: Vanishing-Viscosity-Limit

## Source premises (recorded before reading Lean)

Source: `literature/books/Tran2021/chapter1-HJ.tex:613–701`. The source files were read from the shared literature collection; this worktree has no literature directory.

For every positive epsilon, assume a unique smooth solution of the viscous Cauchy problem with the same bounded uniformly continuous Lipschitz initial datum. Assume a single derivative bound C, independent of epsilon in (0,1), on all space and nonnegative time. There exists a sequence epsilon_j decreasing to zero and a continuous locally uniform limit on the closed half-cylinder, solving the inviscid equation and retaining the initial datum. The preceding discussion assumes a sufficiently smooth Hamiltonian H(p). The proof of the interior limit assertion uses only continuity of H, classical viscous equations, nonnegative vanishing viscosities, and locally uniform convergence.

## Comparison and independent mathematical check

Both targets in `lean/PDEBase/HamiltonJacobi/VanishingViscosity.lean:436` and `:652` agree with `Challenges/PDEBase/HamiltonJacobi/VanishingViscosity.lean`. Part 1 isolates the interior limit argument; part 2 includes compactness, continuity on the closed half-cylinder, the initial equality, and the interior PDE. Thus the main existence assertion has not been replaced by only a conditional limit lemma.

The note discloses removal of uniqueness, a full epsilon-indexed family, boundedness of u₀, and unnecessary smoothness. These are valid generalizations in the concrete cylinder setting of plan.md section 14: the proof only needs the given sequence. At a strict smooth test contact, compact-ball maxima for approximants approach the contact. Separate time differentiability equates time derivatives; spatial C² gives the Laplacian inequality. Multiplying by positive ε preserves its direction. Continuity of H and the smooth test's Laplacian give the limit inequality as ε→0. Negation gives the other side.

For existence, the mean value theorem in time and space bounds differences by C times the sum of the two distances. Continuity extends this bound to t=0. The common initial value at the spatial origin bounds the sequence on each compact cylinder by |u₀(0)| plus a fixed multiple of C and the radius. Arzelà–Ascoli and a diagonal subsequence give local uniform convergence on the closed half-cylinder. Hence no global bound on u₀ is necessary; in fact its Lipschitz regularity is forced. The arbitrary positive sequence need not be monotone: StrictMono σ ensures a genuine subsequence and ε∘σ still tends to zero. The source's family supplies such a sequence. C=0 is allowed and correct.

The existential σ and limit u may depend on H, ε, uk, u₀ and C. There is no claim of uniqueness, a rate, or independence from the chosen approximating sequence. This matches the source's existential compactness claim.

## Binder inventory

Rows apply to each occurrence of that binder in the targets covered here; variant-specific assumptions are marked. All outer parameters are universal unless explicitly listed as existential. Predicate expansions below include their quantifiers; no project-defined structure bundle is assumed.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| H : spatial covectors → ℝ | source |
| hH_cont : Continuous H | ruled (plan.md section 14; local Euclidean generalization justified below) |
| ε : ℕ → ℝ | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hε_pos : ∀ k, 0 < ε k | source |
| hε_tend : ε → 0 at infinity | source |
| uk : sequence of space-time functions | source |
| u : proposed limit (part 1) | source |
| huk_cont : continuity on open / closed half-cylinder respectively | ruled (plan.md section 14; local Euclidean generalization justified below) |
| huk_diff_t : separate time differentiability at each positive time | ruled (plan.md section 14; local Euclidean generalization justified below) |
| huk_c2_x : spatial C² near every point at positive time | ruled (plan.md section 14; local Euclidean generalization justified below) |
| huk_pde : viscous equality everywhere at positive time | source |
| hu_tend : local uniform convergence on the open half-cylinder (part 1) | source |
| u₀ : initial datum (part 2) | ruled (plan.md section 14; local Euclidean generalization justified below) |
| C : real common derivative bound (part 2) | source |
| hC : 0 ≤ C (part 2) | ruled (plan.md section 14; local Euclidean generalization justified below) |
| huk_init : common initial values for all k and x | source |
| huk_bound : sum of derivative norms ≤ C for every k,t>0,x | source |
| k : natural sequence index in each hypothesis | source |
| t : real time in derivative/PDE/bound hypotheses | source |
| t ∈ Ioi 0 in those hypotheses | source |
| x : arbitrary spatial point in PDE, bound and initial equality | source |
| σ : existential subsequence index map | source |
| u : existential limit function (part 2) | source |
| j : natural index in convergence along σ | typing |
| Definition test φ : space-time → ℝ, universally quantified | source |
| Definition hypothesis ContDiff ℝ 1 φ | ruled (docs/SPEC_CHANGES.md, 3 December 2026; C¹ convention and open-set bridge) |
| Definition contact time t₀ : ℝ | source |
| Definition membership t₀ ∈ I | source |
| Definition contact position x₀ : ℝᵈ | source |
| Definition local maximum hypothesis for subsolutions | source |
| Definition local minimum hypothesis for supersolutions | source |
| IsViscositySolution first conjunct: subsolution inequality for every test | source |
| IsViscositySolution second conjunct: supersolution inequality for every test | source |
| Dummy p in extrema, q in uncurried continuity, s/y in partial derivatives | typing |

## Definition checks

Body: PASS. `IsViscositySubsolution` and `IsViscositySupersolution` in `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56` and `:75` test the correct sign of Dφ(1,0)+H(t,x,Dφ∘inr); `IsViscositySolution` at line 92 is their conjunction. Carrier: PASS, real finite-dimensional space-time and real continuous linear spatial covectors, identified isometrically with gradients. Representative independence: PASS, relative extrema depend only on values on the cylinder, and all contact points are interior here. Characterization: PASS for the interior PDE predicate with regularity supplied separately; initial data are not part of this predicate. Smooth and C¹ tests are equivalent under the continuity assumptions where that equivalence is invoked. Arbitrary choice: PASS, no chosen witness or fallback enters these predicate bodies. No hidden structure fields add a premise.

## Vacuity, junk values, readability and mechanical checks

Nonempty example: H=0, uk=u=u₀=0, εk=1/(k+1), C=0. All derivatives and the spatial Laplacian are genuine by huk_diff_t and huk_c2_x; no joint C² regularity is silently required. The operator norm on covectors equals the Euclidean gradient norm. There are no integrals or divisions in the target signatures. Zero spatial dimension reduces to the time problem and remains valid. The endpoint t=0 is included for convergence and data, but correctly excluded from PDE testing. The Tran misprint register has no entry affecting this theorem.

The known compact-support/density, L∞ duality, vector-target and L¹ weak-compactness traps do not occur in these statements. Targets are concrete finite-dimensional real assertions. Where cutoffs enter the proof, their support is chosen inside an open neighbourhood; no restricted-measure support is substituted for this. No uniformity in an unstated parameter is claimed.

`mfg.py coherence` completed: 1097 notes, 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes, not a warning about any of these statements. In particular it reported no argument-free Prop definition in these closures. Challenge and production signatures were compared as text after removing whitespace and agree for every target in this comparison; this is a statement audit, not a new kernel replay. No other system’s comparison was read.

Verdict: PASS — the target statements match the note’s mathematical Statement and the cited source content, with the explicitly justified scope differences above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
