# Proposition 6.1 · Radial flow in a sector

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

For all real $0<\rho<R$, $0<\alpha<2\pi$ and $\kappa>0$, take the
open sector $\rho<r<R$, $0<\theta<\alpha$ in polar coordinates. Fix
$b=\kappa\theta$. Its flux is $-\kappa/\rho$ on the inner arc,
$\kappa/R$ on the outer arc and zero on the sides (2091–2101, 2167–2189).
The very same stream $b$ attains both minima, each equal to
$2\kappa\alpha\log(R/\rho)/\pi$, against every competitor of the
respective class, including nonradial streams (2191–2217). The paragraph
at 2285–2295 extends this to negative $\kappa$ with absolute value.
The proposition does not claim uniqueness among all competitors.

Verdict: PASS

The stream with the prescribed trace is exhibited as a minimizer of
both full variational problems. The choice of angle also works for
openings greater than $\pi$.

## Source against note

`vault/Papers/AshrafyanGomes2026/AG-Sector-Radial-Flow.md:13–17,29–37`
cites `prop:radial_sector_minimum` at 2197–2283. The two memberships,
two universal inequalities and two values give precisely the attained
minima in the display at 2210–2216. The prescribed stream is the lifting
itself. There is no assumption of radial symmetry on the comparison
streams. The positive sign is exactly the scope of the proposition.
The inward-flow paragraph is covered separately by
`sectorStream_isMin_of_ne` in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorSign.lean:121`.

Two comments in the note need care. Its Proof idea links the label
“Proposition 5.8” to `AG-Dense-Duality`, which is 5.7. The smooth
criterion used here is `AG-Smooth-Optimality` (TeX 1942–1971).
The paper itself specifies the boundary condition a.e. at 1954.
An algebraic identity for each of the listed normal directions does
not assign a unique normal at a corner. Also, the Fidelity remark about
$\rho<R$ being needed only for the energy cannot describe the scope
of the joined target. The hypothesis applies to the whole statement,
and the proof also passes it to the boundary lemmas at `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorMin.lean:159,181,186`.
These comments do not alter the correct Statement or introduce a premise.

## Note against Lean

The signature of `CrowdCollision.sectorStream_isMin` in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorMin.lean:136–146`
is identical to
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:535–545`.
The polar definitions at challenge lines 204–214 agree with
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:232–241`. The image of two open intervals gives
exactly the announced set. Every binder in the comparison clauses is
local to that clause.

| Binder or hypothesis | Classification |
| --- | --- |
| `ρ : ℝ`, inner radius | source |
| `R : ℝ`, outer radius | source |
| `α : ℝ`, opening | source |
| `κ : ℝ`, flow coefficient | source |
| `hρ : 0 < ρ` | source |
| `hρR : ρ < R` | source |
| `hα : 0 < α` | source |
| `hα' : α < 2 * π` | source |
| `hκ : 0 < κ` | source |
| Arbitrary `χ` for $J$ | source |
| `χ ∈ classA (annularSector ρ R α) (sectorStream κ α)` | source |
| Arbitrary `χ` for $\mathcal J$ | source |
| `χ ∈ classB (annularSector ρ R α) (sectorStream κ α)` | source |
| Polar parameter $r$ in the image | source |
| $\rho<r<R$ | source |
| Polar parameter $\theta$ in the image | source |
| $0<\theta<\alpha$ | source |
| Evaluation point $p$ of the stream and angle | standing |

## Branch, value and witnesses

For $z=r e^{i\theta}$ in the closed sector, the argument after rotation
by $-\alpha/2$ lies in $[-\alpha/2,\alpha/2]\subset(-\pi,\pi)$.
Also $r\ge\rho>0$. Thus adding back $\alpha/2$ gives exactly $\theta$
and the branch is smooth on a neighborhood of the closure
(`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorFlow.lean:363–366`). For instance $\alpha=3\pi/2$ and
$\theta=5\pi/4$ would give $-3\pi/4$ with the unrotated principal argument. The selected branch is smooth throughout the sector.
Values assigned at zero or across the cut elsewhere have no effect.

Differentiation gives $D^\perp b=(\kappa/r)e(\theta)$, so the two
signed arc fluxes cancel and the sides have zero flux. The trace
difference is zero. The Euclidean length of $Tb$ is $2\kappa/r^2$.
The polar Jacobian contributes $r$, giving
$2\kappa\alpha\log(R/\rho)/\pi$ exactly (2236–2251).
The strict bounds give $R/\rho>1$ and a positive finite value, so the
division, logarithm and `ENNReal.ofReal` conversion are safe. Smoothness
on the bounded closed sector ensures genuine integrability.

The field $(-\cos 2\theta,\sin 2\theta)$ has unit length and saturates
the norm. Its adjoint equation and natural boundary condition on the
arcs and sides give the full comparison by Proposition 5.8 (2256–2282).
The proof establishes the geometry and calibration internally
(`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorMin.lean:147–188`). The conclusion specifies the minimizer and
value entirely through the four inputs. It assumes neither calibration
nor optimality. For $\rho=1,R=2,\alpha=\pi/2,\kappa=1$ the result gives
$\log 2$, consistent with 2294–2311. Adding a nonradial smooth compactly
supported perturbation gives other admissible competitors.

The expanded comparisons read directly as the two minima. No derivative
of a rough competitor is evaluated pointwise. There is no appeal to
the dual of $L^\infty$ or weak compactness of bounded $L^1$ sets. `mfg.py coherence` gave no
warning for this note. There is no hidden fixed proposition.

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
