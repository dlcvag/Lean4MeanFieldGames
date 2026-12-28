# AG-Kernel-Geometry · Proposition 4.2

## Premises and quantifiers from the source

I used `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`
(the copy matching the registry SHA-256, beginning `c493b0e2`).

Lines 394–395, 698–703 and 835–860 describe the following space up to equality
almost everywhere. K₀ consists of the W¹,¹ functions of zero trace with
(2qₓᵧ, qₓₓ−qᵧᵧ) = 0 distributionally. Take any bounded connected Lipschitz
planar domain Ω. The proposition specifies connectedness in place of the
default simple connectivity at lines 362–364. There is no boundary flux or
chosen lifting.

If Ω is not an open disk then every member is zero. For every centre c and every
R > 0 with Ω = B_R(c), K₀ is exactly the real span of q₀(z) = (‖z−c‖²−R²)/2.
This requires the generator to belong and each member to equal one scalar
multiple on the whole disk. The scalar can depend on the member and disk,
never on z. The converse and the affine remainder are explicit at lines 895–900.

## Binder check

| Binder or hypothesis | Classification |
|---|---|
| Ω, a subset of the plane | source |
| hΩ, open as a domain | standing |
| hb, bounded | source |
| hc, connected and nonempty | source |
| hext, frontier Ω ⊆ closure (interior Ωᶜ) | ruled (plan.md section 14) |
| Off-disk premise excluding every positive-radius disk | source |
| Off disk — every planar centre c | source |
| Off disk — every real radius R | source |
| Off disk — 0 < R | source |
| Off disk — Ω ≠ euclDisk c R | source |
| Off disk — every real-valued function q | source |
| q ∈ zeroTraceKernel Ω as hypothesis | source |
| Off disk — almost every point in Ω for the zero conclusion | source |
| Disk — every planar centre c | source |
| Disk — every real radius R | source |
| Disk — 0 < R | source |
| Disk — Ω = euclDisk c R | source |
| Disk — every real-valued function q | source |
| q ∈ zeroTraceKernel Ω as left side of the equivalence | source |
| Some real scalar t on the right side | source |
| p, evaluation point for a.e. equality to the multiple on Ω | source |
| zeroTraceKernel — MemW110 Ω q | source |
| zeroTraceKernel — TD2VanishesOn Ω q | source |
| MemW110 — integrability of the input on Ω | standing |
| MemW110 — some first gradient component | standing |
| MemW110 — some second gradient component | standing |
| Integrability of the first component | standing |
| Integrability of the second component | standing |
| A sequence φ of smooth compactly supported approximants | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| Every natural index n | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| IsTestFn Ω (φ n) | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| Convergence of the sum of the three L¹ errors to zero | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| TD2VanishesOn — every scalar φ | source |
| IsTestFn Ω φ in the two kernel tests | source |
| Pairing of q with ∂xy φ is zero | source |
| Pairing of q with (∂xx − ∂yy)φ is zero | source |
| IsTestFn — smoothness on the plane | standing |
| IsTestFn — compact support | standing |
| IsTestFn — tsupport contained in Ω | standing |

## Source, note and Lean

`prop:dense_kernel_geometry` at 844–901 has both conclusions in the note.
The revised statement at 853–869 agrees. There is one wording error in
`vault/Papers/AshrafyanGomes2026/AG-Kernel-Geometry.md:33`. The paper's
**default** domain is simply connected, but the proposition itself says
bounded, **connected**, Lipschitz. For instance the annulus 1 < ‖z‖₂ < 2
already qualifies in the paper. This affects the description of the source
in Fidelity. The Statement at lines 15–19 and the formal target cover the
annulus. The actual extension is the weaker boundary assumption.

`CrowdCollision.zeroTraceKernel_geometry` has matching signatures at
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:400–406`
and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:71–80`.
The off-disk premise belongs only to the first conjunct. The second applies
to **every** representation of Ω as a disk and **every** q, with no membership
premise on the reverse implication. In particular it gives the generator by
taking t = 1. The hypotheses common to the two conjuncts hold for every
positive disk, as checked in `KernelDisk.lean:163–213`. The joined form is
recorded in `docs/SPEC_CHANGES.md:1688–1703`. There is no hidden bundle of
flux, lifting or simple-connectivity hypotheses.

## Why the broader boundary condition works

A local Lipschitz graph has an open lower side approaching each boundary
point. This proves `hext` in the source setting, also formalized by
`KernelProj.lean:35` in the solution. Here is a check for the broader class
allowed by section 14 of `plan.md`, using the same concrete kernel needed
for the projection.

1. The distributional lemma makes q a.e. a polynomial P with scalar Hessian.
   The zero extension of q is in W¹,¹ on the plane by extending its compact
   approximants by zero. Its gradient equals 𝟙_Ω DP a.e. by convergence of
   their gradients and uniqueness on Ω. On a ball where P is nonzero,
   division by P thus makes the indicator of Ω a function with zero weak gradient, constant
   a.e. on the ball. A ball about a boundary point meets both the open domain
   and, by `hext`, the open exterior in positive measure. Hence P must vanish
   at every boundary point.
2. An affine P with zero boundary data vanishes by maximizing P and −P on
   the compact closure. Otherwise divide through by its quadratic coefficient
   and complete the square. The resulting strictly convex quadratic has
   maximum zero on the boundary and is strictly negative inside. Its negative
   region is therefore a positive-radius disk containing Ω. No boundary
   point of Ω is inside that disk, so Ω is both open and relatively closed
   there. The disk is connected and Ω nonempty, proving equality.
3. On B_R(c), q₀ has identity Hessian and zero boundary values. A smooth
   cut-off removing a collar of width ε approximates it in W¹,¹, since q₀
   is O(ε) there, the cut-off gradient is O(1/ε) and the collar area tends
   to zero. Subtracting the quadratic coefficient times q₀ from any member
   leaves a zero-boundary affine polynomial. Thus t may depend on q and
   the disk, with no dependence on the evaluation point.

## Definitions and failure checks

- **Body and carrier.** Challenge lines 85–88, 104–105, 120–130 and 138–149
  agree with the corresponding definitions in `Spec/Definitions.lean`.
  `euclDisk` uses a strict sum-of-squares inequality, including the translated
  centre. `diskGenerator` subtracts R² before dividing by two. The R > 0
  guards exclude the empty disk and negative parameters. Boundedness and
  the topology are equivalent for the product and Euclidean norms.
- **Characterization.** `MemW110` uses the recorded closure convention, also
  explicit at revised lines 396–399. The three nonnegative errors enforce
  componentwise convergence, equivalent to Euclidean gradient convergence.
  Passing to the limit in integration by parts identifies the limiting
  gradient. On Lipschitz domains this space is the trace kernel. The second
  membership condition tests the two distributional components separately.
  The factor 2 cancels in a zero equation. The zero function belongs by
  zero approximants, so off-disk vanishing gives equality with the zero space.
- **Representatives, choice and junk.** All membership tests and conclusions
  respect a.e. equality on Ω. In particular representatives altered on a null
  set still satisfy the reverse implication. No value on the boundary is
  read from q. Both support conditions are present in `IsTestFn`. Derivatives
  are of smooth tests, and the inputs and limiting components are integrable.
  The products with bounded test derivatives and all three errors are
  integrable. There is no arbitrary chosen trace, division by a variable
  radius or fallback integral.
- **Nonvacuity and sharpness.** On the unit disk q₀ is negative inside,
  and `KernelDisk.lean:297` establishes its zero-trace membership. The
  annulus gives a genuine off-disk case. Removing just the centre from
  a disk would violate `hext` there and leave q₀ in the closure, since
  cutting off a ball of radius ε costs O(ε) in gradient L¹ in two dimensions.
  This explains the exterior condition. No weak L¹ subsequence or duality
  assumption occurs. The two geometric alternatives are directly readable.
  `mfg.py coherence` gave no warning for this target or its predicate closure.

Verdict: PASS

The two statements being compared give the entire dichotomy, including the
disk converse. The inaccurate description of simple connectivity in the
Fidelity paragraph does not restrict either statement.
