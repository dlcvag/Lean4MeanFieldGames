# Fidelity comparison: Parabolic-Mean-Value-Inequality

Auditor: codex (OpenAI). Date: 2026-12-19.

## Premises first: source reconstruction

Recorded before opening the target Lean or challenge. Citation metadata gives
`sources: []` and explicitly identifies this as a project lemma harvested from
an unnamed private formalization, not a printed theorem. There is therefore no
external source statement whose precise premises can honestly be reconstructed.
The private original is not identified by a retrievable path or version. I apply
plan.md section 7, "Restricted statements and project lemmas": evaluate the
stated mathematics independently and supply a proof sketch, without claiming
fidelity to an unavailable original. The shared checkout's literature directory
was inspected; this worktree has no local literature directory.

The contextual citation Evans, section 2.3, was checked in
`literature/books/foundations/Evans2010.pdf`, printed pages 51--54, including
visual inspection of page 53. Its premises are: a positive spatial dimension n;
an open bounded U in Euclidean n-space; T > 0; U_T = U times (0,T]; and an
arbitrary classical C_1^2 function u satisfying u_t - Delta u = 0 on U_T.
For every center (x,t) and radius r > 0 whose closed heat ball is contained
in U_T, Theorem 3 gives u(x,t) = (4 r^n)^(-1) times the integral over the
heat ball of u(y,s)|x-y|^2/(t-s)^2. The heat ball uses the standard diffusivity-one
fundamental solution and earlier times s < t. It is not a cylinder average,
allows signed u, assumes no switching time, and has no arbitrary source C.
Thus this citation supplies context, not the asserted project lemma. The
unspecified Lieberman reference has no edition, theorem, or page and cannot
serve as a verifiable source for this particular formulation.

Independent pre-Lean reconstruction of the project claim: for each integer
n >= 1 and positive d,r,rho there exists C > 0, uniform over centers x0,
top times t0, split times ts in [t0-rho,t0], and both functions. Each piece
is nonnegative and continuous on its closed space-time slab, spatially C2
in the open ball, with a continuous extension of its time derivative to the
closed slab and the subsolution inequality in its interior. The right trace
at ts is no greater than the left trace. Both zero-length slab cases are
allowed. The conclusion bounds the right top-center value by C times the
sum of the two unnormalized space-time integrals. There is no assumed bound
on w, no boundary condition, and no constant depending on its derivatives.

## Binder classification

Since this is an explicitly tagged project lemma, `ruled` below refers to
plan.md section 7's permission for independently justified project lemmas,
not to a claim that Evans states these assumptions. The independent proof
sketch below is the justification. Total ambient function types and lambda
variables used to form slices are representation choices; substantive
regularity outside the named cylinder is not merely typing. Local variables
and membership guards in quantified hypotheses are expanded below.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hn : 0 < n` | ruled (plan.md section 7, project-lemma ruling) |
| `d : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `r : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `ρ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hd : 0 < d` | ruled (plan.md section 7, project-lemma ruling) |
| `hr : 0 < r` | ruled (plan.md section 7, project-lemma ruling) |
| `hρ : 0 < ρ` | ruled (plan.md section 7, project-lemma ruling) |
| existential `C : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `0 < C` | ruled (plan.md section 7, project-lemma ruling) |
| `x₀ : EuclideanSpace ℝ (Fin n)` | ruled (plan.md section 7, project-lemma ruling) |
| `t₀ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `t_s : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `t_s ∈ Icc (t₀-ρ) t₀` | ruled (plan.md section 7, project-lemma ruling) |
| `wL` (values on its slab) | ruled (plan.md section 7, project-lemma ruling) |
| `wR` (values on its slab) | ruled (plan.md section 7, project-lemma ruling) |
| `wtL` (values on its slab) | ruled (plan.md section 7, project-lemma ruling) |
| `wtR` (values on its slab) | ruled (plan.md section 7, project-lemma ruling) |
| Ambient total-function extensions of `wL,wR,wtL,wtR` beyond their slabs | typing |
| `ContinuousOn (uncurry wL)` on its closed slab (`hcont`) | ruled (plan.md section 7, project-lemma ruling) |
| Nonnegativity of `wL` on its closed slab (`hnonneg`) | ruled (plan.md section 7, project-lemma ruling) |
| Spatial `ContDiffOn ℝ 2` on the open ball at each closed-slab time (`hcd2`, L) | ruled (plan.md section 7, project-lemma ruling) |
| `ContinuousOn (uncurry wtL)` on its closed slab (`hcont_wt`) | ruled (plan.md section 7, project-lemma ruling) |
| `HasDerivAt (wL y) (wtL y t) t` on the open time interval (`hderiv`) | ruled (plan.md section 7, project-lemma ruling) |
| `wtL y t - d * laplacian (wL · t) y ≤ 0` (`hsub`) | ruled (plan.md section 7, project-lemma ruling) |
| `y` in L nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ closedBall x₀ r` in L nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `t` in L nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc (t₀-ρ) t_s` in L nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `y` in L time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ closedBall x₀ r` in L time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `t` in L time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Ioo (t₀-ρ) t_s` in L time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `y` in L PDE | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ ball x₀ r` in L PDE | ruled (plan.md section 7, project-lemma ruling) |
| `t` in L PDE | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Ioo (t₀-ρ) t_s` in L PDE | ruled (plan.md section 7, project-lemma ruling) |
| `t` in L spatial C2 | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc (t₀-ρ) t_s` in L spatial C2 | ruled (plan.md section 7, project-lemma ruling) |
| `ContinuousOn (uncurry wR)` on its closed slab (`hcont`) | ruled (plan.md section 7, project-lemma ruling) |
| Nonnegativity of `wR` on its closed slab (`hnonneg`) | ruled (plan.md section 7, project-lemma ruling) |
| Spatial `ContDiffOn ℝ 2` on the open ball at each closed-slab time (`hcd2`, R) | ruled (plan.md section 7, project-lemma ruling) |
| `ContinuousOn (uncurry wtR)` on its closed slab (`hcont_wt`) | ruled (plan.md section 7, project-lemma ruling) |
| `HasDerivAt (wR y) (wtR y t) t` on the open time interval (`hderiv`) | ruled (plan.md section 7, project-lemma ruling) |
| `wtR y t - d * laplacian (wR · t) y ≤ 0` (`hsub`) | ruled (plan.md section 7, project-lemma ruling) |
| `y` in R nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ closedBall x₀ r` in R nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `t` in R nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc t_s t₀` in R nonnegativity | ruled (plan.md section 7, project-lemma ruling) |
| `y` in R time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ closedBall x₀ r` in R time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `t` in R time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Ioo t_s t₀` in R time derivative | ruled (plan.md section 7, project-lemma ruling) |
| `y` in R PDE | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ ball x₀ r` in R PDE | ruled (plan.md section 7, project-lemma ruling) |
| `t` in R PDE | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Ioo t_s t₀` in R PDE | ruled (plan.md section 7, project-lemma ruling) |
| `t` in R spatial C2 | ruled (plan.md section 7, project-lemma ruling) |
| `t ∈ Icc t_s t₀` in R spatial C2 | ruled (plan.md section 7, project-lemma ruling) |
| Downward trace inequality `∀ y ∈ closedBall x₀ r, wR y t_s ≤ wL y t_s` | ruled (plan.md section 7, project-lemma ruling) |
| `y` in trace inequality | ruled (plan.md section 7, project-lemma ruling) |
| `y ∈ closedBall x₀ r` in trace inequality | ruled (plan.md section 7, project-lemma ruling) |
| Dummy spatial slice variables `y,z`, uncurrying product coordinates, and integral variables `s,y` | typing |

The public signature has no project-defined bundle. In the proof it constructs
`ParabolicSubsolPiece` twice. Its seven fields are exactly `wt`, `hcont`,
`hnonneg`, `hcd2`, `hcont_wt`, `hderiv`, `hsub`, individually covered above
for each side; its parameters n,d,x₀,r,t_a,t_b,w are the already listed
parameters with the displayed slab endpoints. Inspection of
`lean/PDEBase/Parabolic/LocalSubsolutionEstimates/MeanValue.lean:32` found no
extra bundled hypothesis.

## Independent proof sketch and constant dependence

Set a=t₀-ρ. Choose a smooth nonnegative spatial cutoff χ supported strictly
inside B_r(x₀), equal to one near x₀, and a smooth time cutoff ψ that vanishes
near a and equals one near t₀. Test each subsolution against
χ(y)ψ(s)K_d(x₀-y,t₀+ε-s), with ε>0 and the positive heat kernel K_d.
Spatial integration by parts is legitimate on compact subsets of the open
ball, where each slice is C2. Time integration by parts follows from the
continuous time-derivative extensions and joint continuity. One can first
form the spatially integrated identity at each time, so joint continuity
of the Hessian is not an additional premise.

The interior adjoint-heat terms cancel. The split contributes the nonnegative
trace term (wL-wR)χψK, which can be discarded in the upper bound. At the
bottom ψ=0. The remaining cutoff errors have uniformly bounded coefficients:
spatial cutoff derivatives are separated from x₀, where the kernel and its
spatial derivatives stay bounded even as ε tends to zero; ψ' is separated
from t₀. Nonnegativity lets their absolute values be bounded by a fixed
constant times the two cylinder integrals. The top kernel convolution
converges to wR(x₀,t₀). Enlarge the coefficient to make it strictly positive.
All choices use n,d,r,ρ only, and translation removes x₀,t₀. No estimate
depends on t_s, either function, or either derivative extension.

If t_s=t₀, the left-piece top value bounds the right value by the trace
inequality; its right integral is zero. If t_s=a, the right piece supplies
the entire argument and the left integral is zero. Thus both allowed
endpoint cases really hold; an "empty cylinder" here means zero duration,
not absence of a trace.

## Source against note; note against Lean

The project-lemma status is explicit in the tags and Fidelity section. Evans
is only an analogy; its weighted heat-ball equality is not represented as
this theorem. No unsupported printed-source coverage is being claimed.

`lean/PDEBase/Parabolic/LocalSubsolutionEstimates.lean:32` and
`Challenges/PDEBase/Parabolic/LocalSubsolutionEstimates.lean:27` have identical
signatures after whitespace normalization. Both place C before the center,
times and functions; enforce nonnegativity and joint continuity on closed
slabs; use spatial C2 only on the open ball; tie the time derivatives by
HasDerivAt; enforce the PDE in open space-time slabs; and impose the downward
trace inequality on the closed ball. The unnormalized iterated integrals,
closed spatial ball, split orientation and top-center evaluation all match
the note. The note's phrase "extend continuously" is read jointly on its
specified product slab, as its displayed assumptions and Lean both require.

## Vacuity, junk values, definitions and traps

The data wL=wR=c>=0 and wtL=wtR=0 satisfy all assumptions for every admissible
split, including endpoints. For c>0 the inequality forces
C ρ volume(B_r)>=1, so it is a substantive bound, not a tautology or a
zero-integral trick. A strict downward jump between nonnegative constants
also supplies a nontrivial split example.

Each slab is compact and its spatial measure is finite. Joint continuity
gives boundedness, measurability, integrability of every spatial slice and
continuity of the spatial integral in time. Thus the iterated interval
integrals are genuine integrals; their endpoints are correctly ordered.
The spatial C2 assumption on the open ball ensures the Laplacian there is
the classical one, without a zero derivative fallback. HasDerivAt prevents
an arbitrary time-derivative value in the PDE. Values of wt on a degenerate
slab are immaterial because no PDE uses its empty interior.

Definition-body check: the sole proof bundle is exactly the seven listed
conditions (pass). Carrier/type check: finite-dimensional real Euclidean
space and real-valued functions are appropriate (pass). Representative
independence: no quotient is used, and ambient extensions cannot change
an interior derivative or a restricted integral (pass). Characterization:
the bundle characterizes the described regularity and subsolution property
(pass). Choice dependence: no Classical.choose or arbitrary fallback
appears in the target; C is an existential uniform bound (pass).

The assumptions are readable classical PDE conditions; the target is the
actual local estimate, not an assumed estimate or a weaker surrogate.
No compact-support density, L-infinity duality, vector-valued integration,
or L1 weak compactness claim is involved. The auxiliary cutoff in the proof
is supported strictly inside the open ball, so the support trap is avoided.

## Mechanical check and verdict

`mfg.py coherence` exited 1 solely because docs/ledger.csv is out of date.
It warned: "Parabolic-Mean-Value-Inequality is proved, but task
PARABOLIC-MEAN-VALUE-DENSITY-DROP is claimed". This is a task-record mismatch,
not a mathematical premise. Its aggregate notice counted 430 upstream
statement declarations without notes. No argument-free Prop warning was
printed for this statement; inspection found no such project predicate in
the public signature or the seven-field proof bundle. Records were not edited.

Verdict: PASS

The note and challenge state the same nonvacuous project lemma, with the
correct uniformity and endpoint behavior; the independent proof sketch
justifies the project-lemma ruling. This is a fidelity review, not a new
kernel replay or a verification of the unidentified private original.
