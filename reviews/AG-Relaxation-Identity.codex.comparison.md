# Theorem 5.6 · Relaxation identity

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

Fix any bounded simply connected Lipschitz domain in the plane. Assume
signed arclength-integrable boundary flux of integral zero. Fix a
$W^{1,1}$ boundary primitive with this weak tangential derivative, including
its additive constant. Fix any $W^{1,1}$ lifting $b$ with this trace and
$Tb$ in $L^1$ (Assumptions 2 and 3, 611–635 and 726–740). The nonsmooth
flux condition means precisely the prescribed trace.

For **every** $u$ in $W^{1,1}$, take the infimum of the lower limits
of $J(u_k)$ over **all** sequences in $A$ converging strongly in
$W^{1,1}$ to $u$. The empty infimum is $+\infty$. The answer is
$\mathcal J(u)$ on $B$ and $+\infty$ everywhere else. Also, for each
fixed problem a relaxed minimizer exists and its value is the infimum
on $A$ (1664–1708, 1763–1782). Neither a normalization of $u$ nor
attainment in $A$ is required.

Verdict: PASS

The two identities have the stated strong topology, admissible classes
and extended values. Under the paper's assumptions the separate existence
theorem supplies exactly the minimum printed in the second identity.

## Source against note

`vault/Papers/AshrafyanGomes2026/AG-Relaxation-Identity.md:13–34` cites
`thm:relaxed_dense_relaxation_identity` and both displayed equations at
the correct location (1692–1783). The Statement calls $b$ a lifting.
Fidelity explicitly allows any function as the reference for the
zero-trace difference, even when it fails Assumption 3. It also removes
boundedness, boundary regularity and topology. The last paragraph of the
recovery argument (1647–1652) still says **bounded** open set, so the
unbounded case needs justification beyond that sentence.

The note separates equality of the infima from attainment. I checked
`relaxed_existence` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:447–451`
and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedExistence.lean:26–27`.
For the same domain and lifting it produces a member of $B$ with energy
no greater than that of any competitor in $B$. Each field of its separate `DenseAssumptions`
(238–244 in the challenge) follows from the source.

| Binder or hypothesis | Classification |
| --- | --- |
| Existence theorem only, `isOpen` | standing |
| `bounded` | source |
| `connected` | standing |
| `simplyConnected` | source |
| `lipschitz` | source |
| `lifting`, namely $b\in A(b)$ since $b-b=0$ | source |

Consequently no attainment is lost on the source domain. There is no
claim of attainment for arbitrary data on arbitrary open sets.

## Note against Lean

The signature of `CrowdCollision.relaxation_identity_min` in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:119–122`
matches `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:473–476` verbatim through the statement.
The two infima have separate indices. The universal stream in the first
conjunct need only be Sobolev. No bounded-energy sequence is supplied
as a hypothesis. The generality is recorded at `docs/SPEC_CHANGES.md:771–786`
and the conjunction at `docs/SPEC_CHANGES.md:1688–1703`.

| Binder or hypothesis | Classification |
| --- | --- |
| `Ω : Set (ℝ × ℝ)` | source |
| `hΩ : IsOpen Ω` as the only domain requirement | ruled (`docs/SPEC_CHANGES.md:771–786`, plan.md section 14) |
| `ψb : ℝ × ℝ → ℝ` arbitrary reference function | ruled (`docs/SPEC_CHANGES.md:771–786`, plan.md section 14) |
| Every `ψ` in the first identity | source |
| `MemW11 Ω ψ` | source |
| Left infimum index `ψ` | source |
| `ψ ∈ classB Ω ψb` | source |
| Right infimum index `ψ` | source |
| `ψ ∈ classA Ω ψb` | source |
| `relaxEnergy` ranges over sequences `ψs` | source |
| Every sequence index $k$ | source |
| `ψs k ∈ classA Ω ψb` for each $k$ | source |
| `TendstoW11 Ω ψs ψ` | source |
| $k$ tending to infinity in the lower limit | source |
| `TendstoW11` first gradient sequence `g₁` | standing |
| Second gradient sequence `g₂` | standing |
| First limit derivative `h₁` | standing |
| Second limit derivative `h₂` | standing |
| Limit function integrable | standing |
| `h₁` integrable | standing |
| `h₂` integrable | standing |
| Weak gradient identity for the limit | standing |
| Every index $n$ in the convergence test | typing |
| `ψs n` integrable | standing |
| `g₁ n` integrable | standing |
| `g₂ n` integrable | standing |
| Weak gradient identity at $n$ | standing |
| Integral of the sum of three absolute errors tends to zero | source |
| `extEnergyB` tests membership in $B$ | source |

At challenge lines 254–263 and 292–301, `TendstoW11` uses the sum of
the component errors, equivalent to Euclidean gradient convergence.
Weak gradients are unique a.e. All three errors are integrable.
`relaxEnergy` takes the lower limit **before** the infimum.
`extEnergyB` uses an actual membership test with value $\top$ outside
$B$. In `ENNReal`, the empty infimum is $\top$, and `ofReal` preserves
the nonnegative energies. These definitions characterize the two sides
of 1664–1686 independently of representatives.

## Check of the generalization and witnesses

For a strongly convergent admissible sequence, the zero-trace differences
stay in the closed subspace at the limit. Even with initially arbitrary
$b$, a single admissible term implies $b\in W^{1,1}$ by subtraction.
Each fixed test pairing is continuous in $L^1$, so taking their supremum
gives the lower bound. A finite lower limit forces membership in $B$.
For the reverse inequality the only case to treat is $u\in B$.
Cover any open set by a countable locally
finite family of relatively compact patches with smooth partition $\eta_i$.
Mollify $u$ on each enlarged patch at its own sufficiently small scale.
Choose the scales so the $W^{1,1}$ errors after multiplication by $\eta_i$
and the product-rule errors involving $D\eta_i,D^2\eta_i$ cost at most
$\varepsilon 2^{-i}$ per patch. The difference from $u$ is a summable
series of compactly supported Sobolev differences, hence has zero trace
in the closure sense. For the leading terms integrate $\eta_i$ against
the mollified variation measure. Uniform approximation of each $\eta_i$
by its mollification keeps the summed excess below $O(\varepsilon)$
since the measure is finite and $\sum_i\eta_i=1$. This gives recovery
without a global size bound. Inclusion $A\subseteq B$ and recovery for
each member of $B$ give both infimum inequalities, even if a class is
empty. `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedFinal.lean:25–40` actually obtains the recovery hypothesis
from the proved theorem. It is absent from the audited inputs.

The identities have no free constants or existential minimizer.
Approximants may depend on the stream and domain. The separate minimizer
depends only on the fixed problem. For $b=0$ on the unit square the zero
sequence gives value zero at zero. At $u=1$ the trace prevents any
approximating sequence, giving infinity despite $Tu=0$. A compactly
supported smooth cutoff of $\lvert x-1/2\rvert$ equal to that function
near the center gives a finite singular example in $B$ outside $A$.
These tests distinguish the result from mere agreement on $A$.

The statement is readable as strong sequential relaxation. It needs no
weak subsequence from boundedness in $L^1$ and no identification of the
dual of $L^\infty$. `mfg.py coherence` gave no warning for this note.
There is no argument-free proposition in the statement dependencies.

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
