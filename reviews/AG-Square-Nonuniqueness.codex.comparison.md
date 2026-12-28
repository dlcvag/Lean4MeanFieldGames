# Proposition 6.3 · Non-uniqueness on the square

## Premises and quantifiers from the source

I checked `ashrafyanQuantifyingMinimizingCollision2026` in
`bibliography/mfgv10_nn.bib:16356–16363` against
`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`.
The file has the SHA-256 recorded in `paper_registry/AshrafyanGomes2026.toml`
(`c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2`).
Unqualified line references below are to the TeX file.

In the dense planar problem the density is one and the velocity is
$D^\perp u=(u_y,-u_x)$. Write $T u=(2u_{xy},u_{xx}-u_{yy})$ distributionally.
Both classes consist of $W^{1,1}(\Omega)$ streams differing from the fixed
lifting by a zero-trace function. In $A$, $Tu$ has an integrable vector
density and $J$ is its integrated Euclidean norm divided by $\pi$. In $B$,
$Tu$ is a finite vector Radon measure and $\mathcal J$ is its total
variation on the open domain divided by $\pi$. Equalities of Sobolev
functions are a.e. and traces are in boundary $L^1$ (362–404, 588–609,
698–711, 745–762, 1102–1169).

The standing domain is bounded, simply connected and Lipschitz.
Here the lifting itself fixes the primitive, including its constant.
Its weak derivative along the positively oriented boundary is the
signed flux, integrable with zero total, and the lifting has integrable
$Tb$ (611–635, 726–740). These data are specified in the example.

Fix the open unit square and the lifting $b(x,y)=xy$ (the scale here is
one). For **every** real $0\le a\le\pi^{-2}$, the stream
$u_a=xy+a\sin(\pi x)\sin(\pi y)$ attains both minima with common
value $2/\pi$. For **any two different** parameters in that closed
interval the streams are distinct and their local collision intensities
are distinct as functions. Neither pointwise separation everywhere nor
exhaustion of all minimizers is claimed (2392–2427). The proof gives the
intensity and its essential supremum at 2458–2471. Scaling the trace is
a subsequent observation at 2493–2495.

Verdict: PASS

The theorem establishes both minima for the entire closed parameter
interval and distinguishes both the streams and their actual local
intensities inside the domain. The distinction survives passage to
a.e. equivalence classes.

## Source against note

`vault/Papers/AshrafyanGomes2026/AG-Square-Nonuniqueness.md:13–17,27–34`
correctly cites `prop:nonuniqueness` at 2406–2472. The two parts of the
Statement cover 2411–2418 and 2419–2426, respectively. All members use
the one lifting $xy$. There is no claim to list all minimizers.
The proof's supremum formula is additional information. The note's
`IsLUB` reference is to the solution lemma `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Square.lean:139–142`, outside
the headline. For these continuous functions on an open set the ordinary
supremum agrees with the essential supremum printed at 2465–2468.

Two details of the Proof idea at note line 25 do not change the
Statement. Its “not attained” qualification for the supremum applies
only for $a>0$, as correctly stated at note line 34. For $a=0$ the
intensity is constant and attains $2/\pi$ everywhere. Also, the smooth
criterion of Proposition 5.8 (1942–1971) is `AG-Smooth-Optimality`.
The link to `AG-Dense-Duality` points to Proposition 5.7. The family
shows that total energy alone does not determine the peak. Its bounded
range of peaks would not by itself disprove every upper bound.

## Note against Lean

The declaration `CrowdCollision.squareFamily_nonuniqueness` in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:193–207`
matches
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:587–600`
through the statement. There is no external hypothesis. The first
universal quantifier supplies membership, comparison with every
admissible stream in each class and both numerical equalities. The
second quantifier starts afresh with two parameters. Its inequality
hypothesis applies only to the distinction claim.

| Binder or hypothesis | Classification |
| --- | --- |
| Minimality, every `a : ℝ` | source |
| $0\le a$ | source |
| $a\le(\pi^2)^{-1}$ | source |
| Every comparison stream `χ` for $J$ | source |
| `χ ∈ classA unitSquare (fun p => p.1 * p.2)` | source |
| Every comparison stream `χ` for $\mathcal J$ | source |
| `χ ∈ classB unitSquare (fun p => p.1 * p.2)` | source |
| $p$ in the lifting $xy$ for membership in $A$ | typing |
| $p$ in the lifting $xy$ for membership in $B$ | typing |
| $p$ in the lifting $xy$ for the comparison over $A$ | typing |
| $p$ in the lifting $xy$ for the comparison over $B$ | typing |
| Distinction, every `a : ℝ` | source |
| Distinction, every `b : ℝ` | source |
| $0\le a$ in the second clause | source |
| $a\le(\pi^2)^{-1}$ in the second clause | source |
| $0\le b$ | source |
| $b\le(\pi^2)^{-1}$ | source |
| $a\ne b$ | source |
| Existential point $p$ for the streams | source |
| $p\in$ `unitSquare` for the streams | source |
| Existential point $p$ for the intensities | source |
| $p\in$ `unitSquare` for the intensities | source |

## Endpoints, calibration and witnesses

`unitSquare` is the product of two open intervals. The formula for
`squareFamily` has the two separate sine factors. `intensity` uses
$\pi^{-1}$ times the Euclidean length of the actual twice-differentiated
stream (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:84–99,198–202`, `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:79–93,215–218`).
These are fixed smooth functions, so the pointwise derivatives cannot
fall back to zero. The perturbation vanishes on all four sides. Its
trace condition is proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SquareMin.lean:121` and used at 403–423.
Thus competitors share a single trace, independently of $a$.

Direct differentiation gives
$Tu_a=(2+2a\pi^2\cos(\pi x)\cos(\pi y),0)$.
The cosine product has absolute value strictly less than one in the
open square. The first component stays positive even at $a=\pi^{-2}$.
Possible zeros at the two opposite-sign corners do not enter this
claim. The constant field $(1,0)$ saturates the norm, solves the
adjoint equation and satisfies the natural boundary condition on
each side since $\nu_1\nu_2=0$ there. The corners have zero arclength.
Proposition 5.8 therefore compares against both full classes. The
cosine term integrates to zero on the square, giving $2/\pi$ in both.
Positivity of $\pi$ makes its reciprocal, the upper endpoint and the
conversion `ENNReal.ofReal (2 / π)` unambiguous. The result uses
`energyA` and `energyB` themselves, beyond the smooth calculation.

The points may depend on $a,b$ and may differ between the two
conclusions. In fact $(1/3,1/3)$ works for every pair. Subtraction gives
$3(a-b)/4$ for the streams and $\pi(a-b)/2$ for the intensities
(`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Square.lean:167–186`). Both are nonzero for different parameters,
including the pair $0,\pi^{-2}$. By continuity each inequality persists
on a nonempty open neighborhood of positive area. No choice of values
on a null set or outside the square can account for this difference.
The minima, family and lifting have no adjustable constants.

The two quantifier blocks are readable as optimality and injectivity.
Neither weak compactness in $L^1$ nor an identification of the dual of
$L^\infty$ enters. `mfg.py coherence` gave no warning for this note.
`unitSquare` is set-valued. Its membership predicate takes a point,
so it hides no argument-free proposition.

## Admissibility and distributional tests

The table expands the predicates once, including conditions shared
across occurrences. There is no project structure parameter in this target.

| Binder or hypothesis | Classification |
| --- | --- |
| `classA` requires `MemW11 Ω u` | source |
| `classA` requires a first density component | source |
| `classA` requires a second density component | source |
| The pair must satisfy `HasTD2Density` for $Tu$ | source |
| `classA` requires `MemW110 Ω (u − b)` | source |
| `classB` requires `MemW11 Ω u` | source |
| `classB` requires `TD2Variation Ω u < ⊤` | source |
| `classB` requires `MemW110 Ω (u − b)` | source |
| First variation test component $\Phi_1$ | standing |
| Second variation test component $\Phi_2$ | standing |
| `IsTestFn Ω Φ₁` in the supremum | standing |
| `IsTestFn Ω Φ₂` in the supremum | standing |
| Every point $p$ for the test bound | standing |
| $\Phi_1(p)^2+\Phi_2(p)^2\le 1$ | standing |
| `MemW11` requires $u$ integrable on $\Omega$ | standing |
| First weak derivative $v_1$ | standing |
| Second weak derivative $v_2$ | standing |
| Integrability of $v_1$ | standing |
| Integrability of $v_2$ | standing |
| `HasWeakGrad` tests every scalar $\phi$ | standing |
| `IsTestFn Ω φ` for the gradient test | standing |
| Weak integration by parts in $x$ | standing |
| Weak integration by parts in $y$ | standing |
| `IsTestFn` requires smoothness | source |
| Compact support | source |
| `tsupport φ ⊆ Ω` | source |
| `MemW110` uses the closure of interior test functions | ruled (owner decision, `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`, 29 November 2026) |
| The function in `MemW110` is integrable | standing |
| First limiting derivative | standing |
| Second limiting derivative | standing |
| Integrability of the first limiting derivative | standing |
| Integrability of the second limiting derivative | standing |
| Approximating sequence $\phi_n$ | ruled (same owner decision in `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`) |
| Every index $n\in\mathbb N$ | typing |
| `IsTestFn Ω (φ n)` for each $n$ | ruled (same owner decision in `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`) |
| Joint $L^1$ convergence of values and both derivatives | ruled (same owner decision in `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`) |
| `HasTD2Density` requires integrability of the first component | source |
| Integrability of the second component | source |
| Every first test component $\Phi_1$ | source |
| Every second test component $\Phi_2$ | source |
| `IsTestFn Ω Φ₁` | source |
| `IsTestFn Ω Φ₂` | source |
| Distributional pairing equals the integral against the density | source |
| Density pair $g$ in the existence test of `energyA` | source |
| Proof of density existence for the chosen branch of `energyA` | typing |
| $p$ in the integrals ranges over $\Omega$ with planar volume | standing |

**Body and carrier.** The definitions in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:84–124,153–173`
match `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:79–121,151–170` in the paper package.
They test against smooth functions with compact support **inside** the open
set. The two integrations by parts for $T$ give exactly the positive
mixed term with factor two and the difference of the pure derivatives.
Taking limits in the first-order test identities recovers the weak
gradient in `MemW110`. This closure agrees with zero trace on the paper's
Lipschitz domains (TeX 394–395).

**Representatives and choice.** All Sobolev and density tests are local
to $\Omega$ and unchanged by a.e. modification. Test derivatives are
bounded on compact support. Smoothness excludes the fallback value of
`fderiv`. Integrability of the streams and densities makes the products
in the tests integrable. Distributional
uniqueness fixes the density a.e. (`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/DualityDensity.lean:104–127`).
Thus `Classical.choose` in `energyA` gives the same integral for every
witness. Membership in $A$ excludes the fallback zero. The Euclidean
length is integrable by the sum of absolute components and $\pi>0$.

**Measure characterization.** In `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:175–187` and
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:172–184`, the test ball is Euclidean, even though
the ambient coordinate pair has a sup norm. Tests vanish off $\Omega$,
and both signs occur, so taking positive parts with `ofReal` preserves
the supremum. Density in $C_0$ and Riesz representation identify its
finiteness with a finite vector measure and its value with the full mass,
including singular parts. This equivalence and agreement of the two
energies on $A$ are explicit in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedEnergy.lean:34–37,94–95`.

I checked this comparison with `mfg.py audit-form`.
