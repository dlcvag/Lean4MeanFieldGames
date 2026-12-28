# Fidelity comparison (codex)

## Source premises and quantifiers

Source checked directly in `literature/books/Tran2021/` (the shared literature copy), with bibliography key `tranHamiltonJacobiEquationsTheory2021`. This reconstruction precedes reading the Lean and challenge.

`chapter2-HJ.tex:1463–1469,1910–1956`: the ambient space is R^n; H is bounded and uniformly continuous on each bounded momentum strip, convex in momentum at every x, and uniformly coercive in momentum. K is a given closed set. The equation is H(x,Du)=mu on its complement, with u<=0 on K. The critical level is the infimum over real mu admitting a globally Lipschitz subsolution. For each mu at least that infimum, the displayed envelope is the pointwise supremum over continuous functions that are C^{0,1} off K and are viscosity subsolutions there with the boundary inequality. These are universal choices of H,K,mu,x, not existentially selected data. Theorem 2.52 claims that this envelope is C^{0,1} off K and solves the equation there. A Lipschitz bound may depend on H and mu; no uniform numerical bound is printed. The source does not explicitly exclude empty K or require attainment of the infimum. Those boundary issues require separate checking, rather than silently treating them as assumptions.


## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning / source correspondence |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension, including the harmless singleton case. |
| `H` | source | The Hamiltonian of Theorem 2.52. |
| `hH : IsCoerciveStaticHamiltonian H` | standing | Standing assumption con:H-maximal-sub-coercive; fields below. |
| `hH.bdd_ball : ∀ R>0, ...` | standing | H is bounded on every spatially unbounded momentum strip; R universally quantified. |
| `hH.uc_ball : ∀ R>0, ...` | standing | Uniform continuity on each such strip. |
| `hH.coercive` | standing | inf over all x of H(x,p) tends to +infinity as p leaves bounded sets. |
| `hH_conv : ∀ x, ConvexOn ℝ univ (H x)` | standing | Momentum convexity at every position. |
| `K` | source | The target set. |
| `hK : IsClosed K` | source | K is closed in the source problem. |
| `hK_ne : K.Nonempty` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicitly disclosed restriction in Statement and Fidelity; excludes an infinite envelope. |
| `μ : ℝ` | source | Universal real level. |
| `hμ : criticalSubsolutionLevelOn H K ≤ μ` | source | The printed level range, retaining equality. |
| `hne : (constrainedSubsolutions H μ K).Nonempty` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, Theorem 2.52) | Recorded correction for nonattainment at the critical level. |
| Nonempty-class witness `u` | source | A candidate in the corrected theorem; its properties are expanded below. |
| Candidate field `Continuous u` | source | Continuous across K. |
| Candidate field `LocallyLipschitzOn Kᶜ u` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, misprint 46) | The recorded local interpretation. |
| Candidate field `IsStaticViscositySubsolution Kᶜ (H-μ) u` | source | Subsolution only off K. |
| Candidate boundary field `∀ x ∈ K, u x ≤ 0` | source | Universal boundary inequality. |
| Critical-level candidate `v` | source | Existential globally Lipschitz subsolution at a level in the infimum. |
| Critical-level witness `C₀ : NNReal` | source | Existential global Lipschitz constant. |
| Critical-level hypothesis `LipschitzWith C₀ v` | source | Global, not merely local, regularity. |
| Critical-level PDE field for `v` | source | Static viscosity subsolution off K. |
| Critical-level boundary field for `v` | source | v(x)≤0 for every x∈K. |
| Conclusion witness `C : NNReal` | source | One constant for all points off K, representing the source uniform slope estimate. |
| Conclusion point `x` | source | Every point off K. |
| Conclusion membership `x ∈ Kᶜ` | source | Local regularity is claimed precisely on the PDE domain. |
| Conclusion neighborhood `t : Set (Euc n)` | typing | Existential neighborhood realizing local regularity; this t is not a time. |
| Conclusion `t ∈ 𝓝 x` | typing | An actual neighborhood, not an arbitrary singleton. |
| Conclusion `LipschitzOnWith C m t` | source | Bound with the same C on the whole chosen neighborhood. |
| Conclusion solution conjunction | source | Both viscosity inequalities, expanded below. |
| Conclusion boundary point `x` | source | Every ambient point. |
| Conclusion boundary membership `x ∈ K` | source | Restricts the boundary assertion to K. |
| Conclusion boundary inequality `m x ≤ 0` | source | Nonpositive boundary condition. |
| Viscosity test point `x` | source | Every spatial test point. |
| Viscosity domain hypothesis `x ∈ Ω` | source | Tests occur only on the PDE domain. |
| Viscosity upper test slope `p` | source | Every Euclidean slope. |
| Upper test hypothesis `p ∈ frechetSuperdiffWithin Ω u x` | source | The source upper Fréchet differential; H(x,p)-c ≤ 0 is required. |
| Superdifferential tolerance `ε : ℝ` | typing | Every real error tolerance. |
| Superdifferential hypothesis `0 < ε` | typing | Positive tolerance in the equivalent epsilon definition of limsup. |
| Superdifferential nearby point `z`, eventually in `𝓝[Ω] x` | typing | u(z) ≤ u(x)+p·(z-x)+ε‖z-x‖; on open Ω this is precisely the ambient test. |
| Viscosity lower test slope `p` | source | Every Euclidean slope. |
| Lower test hypothesis `p ∈ frechetSubdiffWithin Ω u x` | source | The source lower Fréchet differential; H(x,p)-c ≥ 0 is required. |
| Subdifferential tolerance `ε : ℝ` | typing | Every real error tolerance. |
| Subdifferential hypothesis `0 < ε` | typing | Positive tolerance in the equivalent epsilon definition of liminf. |
| Subdifferential nearby point `z`, eventually in `𝓝[Ω] x` | typing | u(x)+p·(z-x)-ε‖z-x‖ ≤ u(z). |

## Comparison and corrected source scope

The actual target is `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:95–105`. Its three conclusions exactly match the Statement, and it includes `hne`. The generated excerpt in the note is stale: it omits `hne` and prints only `LocallyLipschitzOn`. It is not the current Lean target and must not be used to record an audit of that older statement. No solution theorem was found or claimed; this is an open challenge.

The changes are expressly disclosed: K must be nonempty, the class at μ must be nonempty, and the source's C^{0,1} is read as a single local Lipschitz bound off K. The last two are recorded in `docs/SPEC_CHANGES.md` (13 December), with misprints 46–47 in `paper_registry/misprints/Tran2021.md` and finding `TRAN-THM-2-52-ATTAINED` in `paper_registry/Tran2021.toml`. The binding classification does not pretend that `hne` was printed in the source. The restricted/corrected statement passes; the unrestricted printed theorem does not.

Independently checking the critical-level counterexample: in one dimension let K=Z, b(x)=(1+x²)^(-1/2), and H(x,p)=(p-b(x))². It is convex, uniformly coercive, bounded and uniformly continuous on each momentum strip. For δ>0, asinh(x)-δ|x|-Mδ is globally Lipschitz and nonpositive after a finite shift; off Z its Hamiltonian is δ². No negative level is possible, so μ*(K)=0. At level zero every locally Lipschitz candidate has derivative b almost everywhere on each complementary interval. Integrating and using continuity at successive integers yields u=asinh+C globally, which cannot stay nonpositive at all positive integers. Thus the class is empty; the Lean envelope is zero and H(1/2,0)=4/5, violating the subsolution test. The added `hne` excludes exactly this failure. For K=empty, H(p)=|p| and μ=1, constants already give an infinite envelope; the real default zero is not a solution of |Du|=1. These are counterexamples to the removed versions, not to the present target.

The local/global C^{0,1} distinction is genuine (minus the Cantor function supplies the class counterexample described in the companion definition audit). Its recorded reading is used consistently. No assertion of boundedness, a cross-K Lipschitz estimate or continuity across all K is silently added to the conclusion.

## Truth, witnesses, and nonvacuity

For the corrected target, coercivity gives a slope bound C(H,μ) for every candidate on every ball contained in Kᶜ. A nearest-point segment to K and continuity give the uniform pointwise upper bound C(H,μ)dist(x,K). The supplied member gives a finite lower bound locally. Supremizing therefore yields a finite function with the same local Lipschitz constant. Stability of viscosity subsolutions gives the upper test inequality. If the lower test inequality failed inside Kᶜ, a sufficiently small smooth strict subsolution bump, glued by maximum to finitely many candidates approximating the envelope on a surrounding compact boundary, would belong to the same class and exceed the supremum. This is the standard Perron contradiction. At a point of K all candidate values are nonpositive, hence so is the genuine supremum.

This also checks constant order: C is chosen before x, and the neighborhood may depend on x. The type allows C to depend on H,K,μ and their proofs; the source prints no sharper dependency restriction. The proof actually supplies C from H and μ only. No conclusion is assumed in a bundle. Convexity is a source assumption even though this Perron part needs less.

For H(p)=|p|, K={0}, μ=1, zero belongs to the class and m=|x|, so the premises are satisfiable. For K=univ (including the nonempty case in dimension zero), the PDE/regularity domains are empty and m=0; the real critical infimum is the documented zero default and the remaining boundary inequality holds. This legitimate degenerate case does not make the general theorem vacuous. For proper K the critical infimum is bounded and genuine. The pointwise supremum is genuine whenever `hne` and nonempty closed K hold.

`IsCoerciveStaticHamiltonian.coercive` contains an infimum over x: boundedness on momentum strips bounds that nonempty set below, so it is not a junk infimum. Viscosity uses Fréchet test inequalities, not a default derivative. Continuity on the open PDE domain follows from the first conclusion. No action integral or division by zero is used. Every project bundle field is included in the inventory.

Verdict: PASS
The current target matches the corrected Statement, retains a uniform local constant and avoids the empty-class critical-level failure. The stale generated excerpt and ledger should be regenerated by the recording workflow; they were not edited here.

## Mechanical warnings and scope

Ran `mfg.py coherence` without `--write`. It printed no argument-free-Prop warning for this statement (indeed no `warning:` line), but reported the existing out-of-date `docs/ledger.csv` and 367 upstream declarations without notes project-wide. Those are not passing build results. The actual Spec bodies and challenge text above were inspected as well: their predicates have data parameters and no fixed, unproved proposition is smuggled into a hypothesis. No records or generated files were changed. This is a fidelity audit of statements, not a claim that the open targets have proofs; no build or kernel replay was performed.

The four listed traps about compact support on restricted measures, the dual of L-infinity, vector-valued compactness and weak compactness of bounded L-one families are not used here. The vector space is explicitly finite-dimensional real Euclidean space.

Form validation: `mfg.py audit-form` is run on this report with the other five comparisons. No other system's comparison was read.
