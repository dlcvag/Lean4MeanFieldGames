# Fidelity comparison: Subsolution-Control-Bound

Auditor: codex. Date: 2026-12-12.

## Source premises and quantifiers

Source reconstructed before opening the target Lean or challenge: `literature/books/GomesPimentelVoskanyan2016.pdf`, §3.4, Proposition 3.12 and (3.28)–(3.30), pp. 27–28. For the unit torus, T>0, γ>1 (the conjugate exponent and Legendre-transform convention in the proof), continuous V(x,t), finite p>d+1, and every nonnegative C² subsolution −u_t+|Du|^γ/γ+V≤0 with continuous terminal value u_T, the printed claim is ‖u‖∞≤C+C‖V‖_p^{γ′p/(d+γ′p)}. C may depend only on ‖u_T‖∞,γ,p,T,d, not on V or u otherwise. The printed formula has no linear term. Independently, the source claim is false for d>0: take u=K(T−t), V=−K, u_T=0, and let K→∞; the left side grows linearly while the displayed power is strictly less than one. At p=∞ the constant-path argument gives u(x,t)≤‖u_T‖∞+(T−t)‖V‖∞.

## Comparison and verdict

Verdict: PASS

The three statements correctly separate a corrected estimate, a genuine refutation of the printed estimate, and an endpoint estimate. The source error is documented in `paper_registry/misprints/GomesPimentelVoskanyan2016.md`, row 4, and the finding `GPV-3-12-TORUS` in `paper_registry/GomesPimentelVoskanyan2016.toml`. I independently verified the error from the printed proposition before reading the target statements. The `GPV` citation identifies the inspected book.

The mathematical Statement matches `lean/PDEBase/HamiltonJacobi/SubsolutionControlBound/ControlBound.lean:168`, its endpoint at line 799, and `lean/PDEBase/HamiltonJacobi/SubsolutionControlBound/GaussianBounds.lean:46`. They agree with all three targets in `Challenges/PDEBase/HamiltonJacobi/SubsolutionControlBound.lean`. The endpoint addition is logged in `docs/SPEC_CHANGES.md`, 12 December 2026. No unproved proposition is smuggled into an admissibility bundle: the note's word “admissible” expands to the explicit assumptions below.

## Binder and hypothesis table

Rows naming finite/refutation/endpoint identify their occurrences. Common rows apply separately to all specified targets. The existential witness conditions in the refutation are also accounted for; they are not assumptions on an input solution.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, all targets | standing |
| refutation `hd : 1 ≤ d` | ruled (plan.md section 14, concrete counterexample in positive dimension; proof below) |
| `T : ℝ`, all targets | standing |
| `γ : ℝ`, all targets | source |
| finite/refutation `p : ℝ` | source |
| finite/refutation `hT : 0 < T` | standing |
| `hγ : 1 < γ`, all targets | standing |
| finite/refutation `hp : d+1 < p` | source |
| finite/endpoint `M_T : ℝ` | source |
| finite `hMT : 0 ≤ M_T` | source |
| finite/refutation local definition `γ′=γ/(γ−1)` | source |
| refutation local definition `θ=γ′p/(d+γ′p)` | source |
| finite existential `C : ℝ` and `0 < C` | source |
| refutation arbitrary candidate `C : ℝ` | source |
| finite universal `u` | source |
| finite universal `V` | source |
| finite `ContDiff ℝ 2 u` on ambient space | ruled (plan.md section 7, Restricted statements and project lemmas; ambient C² formulation disclosed) |
| finite `ContinuousOn V` on the closed slab | source |
| finite spatial periodicity of u | standing |
| finite spatial periodicity of V | standing |
| finite nonnegativity of u | source |
| finite terminal bound u(T,x)≤M_T | source |
| finite subsolution inequality with coefficient 1/γ | source |
| finite universal evaluation time t and t∈[0,T] | source |
| finite universal evaluation point x | source |
| finite local definition `NV`, the space-time Lp norm | source |
| refutation existential u | source |
| refutation existential V | source |
| witness global C² regularity of u | ruled (plan.md section 14, explicit smooth counterexample below) |
| witness global continuity of V | source |
| witness periodicity of u at every real t | standing |
| witness periodicity of V at every real t | standing |
| witness u≥0 on the whole closed slab | source |
| witness u(T,x)=0 for every x | source |
| witness subsolution inequality on the whole closed slab | source |
| endpoint `M : ℝ` and pointwise bound `hV` on abs V | ruled (plan.md section 14, endpoint extension; direct proof below) |
| endpoint input u | source |
| endpoint input V | source |
| endpoint `hu : ContDiff ℝ 2 u` | ruled (plan.md section 7, disclosed ambient C² formulation) |
| endpoint `huT`, terminal upper bound | source |
| endpoint `hsub`, subsolution inequality | source |
| endpoint evaluation t and t∈[0,T] | source |
| endpoint evaluation x | source |
| every time binder and its [0,T] membership inside slab hypotheses above | source |
| every spatial binder x inside those hypotheses and terminal conditions | source |
| `IsPeriodic` dimension and target type arguments | typing |
| `IsPeriodic` function argument for u or V | standing |
| expanded periodicity: every integer vector k | standing |
| expanded periodicity: every x and f(x+k)=f(x) | standing |
| `euclideanCell` dimension argument | typing |
| expanded cell: x, coordinate i and 0<x_i≤1 | standing |
| integration variables s,y and derivative dummy variables | typing |

The endpoint has no hT hypothesis: for T<0 its conclusion has no eligible t; for T=0 it is the terminal bound. Thus it includes, rather than loses, the positive-time statement. Its arbitrary M_T can be negative because it does not assume u≥0.

## Independent proof and dependence of constants

Let τ=T−t>0 and γ′=γ/(γ−1). Along a straight path, Fenchel's inequality gives the terminal upper bound plus kinetic cost |y|^{γ′}/(γ′τ^{γ′−1}) minus the potential integral. Averaging with a Gaussian of width σ yields a kinetic term of size σ^{γ′}τ^{1−γ′}. Periodization gives a potential bound

`C N(V) [τ^{1−1/p} + σ^{−d/p}τ^{1−1/p}]`.

The time integral is finite precisely under the used sufficient condition p>d+1. Balancing the σ terms gives N(V) to the power θ=γ′p/(d+γ′p); the remaining τ power is

`[γ′(p−1)−d(γ′−1)]/(γ′p+d) > 0`.

It is therefore bounded uniformly for 0≤t≤T. The constant-mode contribution gives the additional linear term C N(V). At t=T use the terminal bound directly. For N(V)=0 the potential vanishes on the slab by continuity and periodicity, and the constant-path estimate suffices. In dimension zero this reduces to time integration and Hölder. This proof establishes the general statement without requiring any property of u or V outside the listed slab assumptions, beyond the disclosed smooth extension used for ordinary derivatives.

C is chosen before u and V, so its only allowed dependence is d,T,γ,p,M_T. Using an upper bound on u_T instead of its exact supremum is valid since u≥0. There is no conclusion constant allowed to depend on V covertly through a supplied bundle.

The printed refutation is uniform in every candidate C: choose K>0 large, u(t,x)=K(T−t), V=−K. Then u is smooth, periodic and nonnegative on [0,T], its terminal value is exactly zero, and −u_t+|Du|^γ/γ+V=0 throughout the slab. Since volume(Q)=1, N(V)=KT^{1/p}. For d≥1, 0<θ<1, so KT>C+C(KT^{1/p})^θ for sufficiently large K. The witness may depend on C,d,T,γ,p, which is exactly the order needed to refute a uniform constant. This is not a pointwise-in-time pseudo-counterexample. No added premise excludes the source's candidate constants.

For the endpoint, the PDE gives u_t≥V≥−M since the Hamiltonian is nonnegative. Integrating at fixed x gives u(t,x)≤u(T,x)+(T−t)M. Periodicity, positivity of u and continuity of V are unnecessary for this implication. For the continuous periodic potentials in the finite-exponent setting, the pointwise supremum over the slab equals the essential supremum over (0,T]×Q when T>0: a strict excess at any point persists on a set of positive measure, using periodicity at cell boundaries and continuity at time endpoints. Thus the endpoint really supplies the stated L∞ bound; it is not merely a differently normalized finite-p result. With u=M_T+K(T−t), V=−K and M=K, equality holds.

## Definitions and failure modes

Definition bodies: PASS. `IsPeriodic` and `euclideanCell` at `lean/AnalysisBase/Spec/Domains/Torus.lean:27` and line 43 have the full integer-lattice and unit-cell meanings. Carrier/type: PASS; the time-first product order is used consistently. The operator norm of the real-valued spatial fderiv equals the Euclidean gradient norm by the Riesz identification, with no dimension-dependent discrepancy. Representative independence: PASS; smooth periodic lifts and cell integration represent the torus functions and their norms. Characterization: PASS; the source PDE is stated explicitly, and `NV` is the actual Lp norm. Arbitrary choice: PASS; no choice-dependent object is part of the statement.

Vacuity: the constant-potential family above satisfies the finite and endpoint assumptions and demonstrates why the estimate must grow with the potential. Ordinary derivatives are genuine because u is globally C². For finite p, continuity of V on the compact slab-cell closure makes the iterated integrals finite and validates the Bochner/Fubini interpretation. All real powers have nonnegative bases; p,γ,γ−1,d+γ′p are positive. There is no ∞.toReal conversion in this theorem. No terminal singularity is asserted: the result covers t=T directly.

Readability and weak targets: the corrected conclusion still controls u pointwise uniformly, and nonnegativity makes this an L∞ bound. It is not replaced by a representation lemma alone. The refutation negates the actual dependence claim in Proposition 3.12. The smooth ambient formulation is expressly disclosed in the Statement and Fidelity; under `plan.md` §7 it is an acceptable stated restriction rather than an undisclosed one. The known traps involving compact support, L∞ duality, vector-valued generality and weak L¹ subsequences do not enter.

Mechanical check: the existing export, examined using `tools/coherence.py`'s read-only `disguised_theorems` detector, reports no warning for any of the three declarations. The finite/refutation closures contain only the theorem, `IsPeriodic`, its proved helper and `euclideanCell`; the endpoint has no local definition dependency. There is no zero-argument Prop assumed. No fresh build or kernel replay is claimed.

Validation: `mfg.py audit-form` accepts this comparison. No other system's comparison was read, no expected-verdict fixture was opened, and no audit record was written.
