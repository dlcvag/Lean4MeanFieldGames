# Corollary 6.2 · Zero-energy minimizers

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

For every bounded **simply connected** planar Lipschitz domain and every
four real coefficients let $q=\alpha(x^2+y^2)/2+\beta x+\gamma y+\delta$.
Use $q$ as lifting. Both minima are attained and zero. In either class the
entire set of minimizers is $q+K_0$, where $K_0$ consists of all zero-trace
$W^{1,1}$ functions killed by $T$. Off disks only $q$ minimizes. For every
open disk of center $c$ and radius $R>0$ the family is exactly
$q+t(\lVert x-c\rVert^2-R^2)/2$ for arbitrary real $t$ (775–783, 835–860,
2325–2369). In particular line 2345 of the checked file says “simply
connected”, while Proposition 4.2 at 846 asks only for connectedness.

Verdict: PASS

The joined theorem gives the minimum and both directions of the
classification in each class. Its exterior condition follows from the
paper's hypotheses. The argument below verifies the broader setting.

## Source against note

`vault/Papers/AshrafyanGomes2026/AG-Zero-Energy-Minimizers.md:13–21,29–37`
cites `cor:zero_collision_minimizers` correctly (2343–2370). Its Statement
keeps all four coefficients, both classes and the two geometric cases.
The checked TeX agrees with the note about simple connectivity, despite
the revision summary at `paper_registry/AshrafyanGomes2026.toml:12,203`.
I used the file matching the recorded hash. Every Lipschitz graph chart
has exterior open points approaching its center, so the change to `hext`
and ordinary connectedness admits all source domains. The wider setting
uses the closure definition of zero trace.

The note's summary should be read with the displayed form of $q$.
An arbitrary polynomial such as $xy$ need not have zero energy.
The velocity here is precisely $(\alpha y+\gamma,-\alpha x-\beta)$,
a rotation term and a translation (2332–2336). This is more precise
than the description in “Why it matters” at line 25 of the note.

## Note against Lean

`CrowdCollision.zeroCollision_minimizers` in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:159–186`
has the same statement as
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:556–581`.
The joined declaration takes `hc` and `hext` before **all** three parts,
as the note's Statement does. Its Fidelity discussion of smaller
hypothesis sets describes the component results at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/ZeroEnergy.lean:295,349,371`. The common hypotheses on the disk
branch follow automatically for every positive-radius disk.

| Binder or hypothesis | Classification |
| --- | --- |
| `Ω : Set (ℝ × ℝ)` | source |
| `hΩ : IsOpen Ω` | standing |
| `hb : Bornology.IsBounded Ω` | source |
| `hc : IsConnected Ω` in place of simple connectivity | ruled (`docs/SPEC_CHANGES.md:1698–1703`, plan.md section 14) |
| `hext : frontier Ω ⊆ closure (interior Ωᶜ)` | ruled (`docs/SPEC_CHANGES.md:1698–1703`, plan.md section 14) |
| `α : ℝ`, isotropic quadratic coefficient | source |
| `β : ℝ`, horizontal linear coefficient | source |
| `γ : ℝ`, vertical linear coefficient | source |
| `δ : ℝ`, constant | source |
| (i) Every `ψ` for nonnegativity | source |
| (i) `ψ ∈ classA Ω q` for nonnegativity | source |
| (i) Every `ψ` in the first kernel equivalence | source |
| (i) `ψ ∈ classA Ω q` | source |
| (i) Every `ψ` in the second kernel equivalence | source |
| (i) `ψ ∈ classB Ω q` | source |
| (i) Every `ψ` in the converse membership claim | source |
| (i) `ψ − q ∈ zeroTraceKernel Ω` in that implication | source |
| (ii) Non-disk hypothesis, excluding every positive-radius open Euclidean disk | source |
| (ii) Every center `c : ℝ × ℝ` | source |
| (ii) Every radius `R : ℝ` | source |
| (ii) `0 < R` | source |
| (ii) `Ω ≠ euclDisk c R` | source |
| (ii) Every `ψ` for uniqueness in $A$ | source |
| (ii) `ψ ∈ classA Ω q` | source |
| (ii) Every `ψ` for uniqueness in $B$ | source |
| (ii) `ψ ∈ classB Ω q` | source |
| (iii) Every center `c : ℝ × ℝ` | source |
| (iii) Every radius `R : ℝ` | source |
| (iii) `0 < R` | source |
| (iii) `Ω = euclDisk c R` | source |
| (iii) Every `ψ` to classify in $A$ | source |
| (iii) `ψ ∈ classA Ω q` | source |
| (iii) Existential real `t` for $A$ | source |
| (iii) Every `ψ` to classify in $B$ | source |
| (iii) `ψ ∈ classB Ω q` | source |
| (iii) Existential real `t` for $B$ | source |
| $p$ in the kernel difference for $A$ | typing |
| $p$ in the kernel difference for $B$ | typing |
| $p$ in the converse membership implication | typing |
| $p$ in the disk family for $A$ | typing |
| $p$ in the disk family for $B$ | typing |
| `zeroTraceKernel` member $w$ | source |
| `MemW110 Ω w` | source |
| `TD2VanishesOn Ω w` | source |
| Every scalar test $\phi$ in this vanishing criterion | source |
| `IsTestFn Ω φ` | source |
| Mixed derivative pairing vanishes | source |
| Difference of pure second derivative pairings vanishes | source |

## Exact classification and generality

Challenge lines 126–149 and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:125–146` implement the
kernel, polynomial, disk and generator. Dropping the factor two in a
test for vanishing is equivalent over the reals. The disk uses a strict
sum-of-squares inequality and $R>0$, with the correct center and factor
$1/2$ in $q_0$. All comparisons of functions use restricted a.e. equality.
The real parameter may depend on the stream, lifting and disk. It is
unique for a fixed representative class because $q_0$ is nonzero inside.
There is no uniform parameter or hidden normalization.

On a bounded open set the polynomial and its gradient are integrable
and $Tq=0$. Thus $q$ is a witness in both classes. Real nonnegativity
is explicit for $J$ and built into the extended nonnegative range of
$\mathcal J$. Zero energy means zero density or zero variation, hence
$T(\psi-q)=0$. Conversely a kernel difference gives the right trace and
a zero density for the sum, so the sum belongs to $A$, hence to $B$
(`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorSign.lean:114–116`). This last implication matters because the
two equivalences alone range only over admissible streams.

Here is an independent check of the extension to rougher domains.
On a connected open set $w_{xy}=0$ and $w_{xx}=w_{yy}$ imply that
both distributional derivatives of $w_{xx}$ vanish. Subtract the
corresponding isotropic quadratic, then an affine function, to obtain
$w=P$ a.e. for a polynomial of the stated form. The zero extension of
$w$ is in $W^{1,1}$ by the closure condition. If $P$ were nonzero at a
boundary point, divide the extension by $P$ on a small ball there.
The result is the indicator of $\Omega$ in $W^{1,1}$ on that ball.
Differentiating its square shows its gradient vanishes a.e., so it is
constant a.e. Both the domain and, by `hext`, its open exterior meet
the ball in positive area, a contradiction.

Thus $P$ vanishes on the whole boundary. A nonzero affine polynomial
cannot do so on a bounded nonempty open set, by its extrema. For a
nonzero quadratic coefficient normalize it to one. Strict convexity
and the boundary values force negativity inside. Completing the square
gives a disk containing $\Omega$ and meeting no boundary point in its
interior. Connectedness of that disk forces equality. On the disk,
subtracting the matching multiple of $q_0$ leaves an affine polynomial
vanishing on the circle. Conversely every multiple has zero trace and
zero $T$ (`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/KernelGeometry.lean:97–123`). This proves sufficiency for **all**
real $t$ as well as necessity, without a Lipschitz trace theorem on the
larger class.

The unit square realizes (ii). The unit disk realizes (iii) with $t=0$
and $t=1$ giving distinct minimizers. A punctured disk illustrates why
one cannot simply delete `hext`. A cutoff in a ball of radius $\epsilon$
around the puncture costs $O(\epsilon)$ in $W^{1,1}$ for the bounded
generator, so it remains in the zero-trace kernel there. The puncture
fails `hext`. This is a genuine generalization with a readable geometric
hypothesis. There is no weak $L^1$ compactness or scalar duality step.
`mfg.py coherence` gave no warning for this note and no fixed claim is
hidden in a definition.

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
