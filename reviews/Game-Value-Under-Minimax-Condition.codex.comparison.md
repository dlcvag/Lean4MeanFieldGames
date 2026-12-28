# Fidelity comparison: Game-Value-Under-Minimax-Condition

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Section 3.1 Settings fixes T>0, nonempty compact metric control spaces A,B, continuous f:R^n×A×B→R^n and h:R^n×A×B→R, uniformly bounded and uniformly Lipschitz in x, and bounded Lipschitz g:R^n→R. Bounds are uniform over every x,a,b and every pair x,y, with some positive constant depending on the data. Controls on [t,T] are measurable and identified a.e.; strategies are nonanticipating for a.e. agreement on each prefix [t,s). The unique absolutely continuous trajectory solves y'=f(y,a,b), y(t)=x. Payoff is the genuine integral of h plus g(y(T)). V=inf_beta sup_a payoff; U=sup_alpha inf_b payoff. All x and relevant t are quantified, with terminal values supplied by continuity.

The corollary following the minimax definition assumes H^-(x,p)=H^+(x,p) for every x,p and concludes U=V and that this common value solves the terminal equation. The equality is global in space and on the time strip, not just for one initial state.

## Binder and hypothesis inventory

The table includes every project-defined data-bundle field; quantifiers inside the shared predicates are expanded below as well. No field is treated as an opaque certificate.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| Universe level for A | typing |
| Universe level for B | typing |
| `A : Type*` | source |
| `B : Type*` | source |
| `[MetricSpace A]` | source |
| `[CompactSpace A]` | source |
| `[Nonempty A]` | standing |
| `[MeasurableSpace A]` | typing |
| `[BorelSpace A]` | standing |
| `[MetricSpace B]` | source |
| `[CompactSpace B]` | source |
| `[Nonempty B]` | standing |
| `[MeasurableSpace B]` | typing |
| `[BorelSpace B]` | standing |
| `f : ℝⁿ → A → B → ℝⁿ` | source |
| `h : ℝⁿ → A → B → ℝ` | source |
| `g : ℝⁿ → ℝ` | source |
| `C : ℝ` | standing |
| `T : ℝ` | source |
| `hdata : IsGameData f h g C` (fields below) | standing |
| `hT : 0 < T` | source |
| `IsGameData.C_nonneg`: 0 ≤ C | standing |
| `IsGameData.f_cont`: joint continuity of f | standing |
| Universal `z : ℝⁿ × (A × B)` in `IsGameData.f_cont` | standing |
| `IsGameData.f_bound`: norm(f(x,a,b)) ≤ C | standing |
| Universal `x` in `IsGameData.f_bound` | standing |
| Universal `a` in `IsGameData.f_bound` | standing |
| Universal `b` in `IsGameData.f_bound` | standing |
| `IsGameData.f_lip`: norm(f(x₁,a,b)-f(x₂,a,b)) ≤ C norm(x₁-x₂) | standing |
| Universal `x₁` in `IsGameData.f_lip` | standing |
| Universal `x₂` in `IsGameData.f_lip` | standing |
| Universal `a` in `IsGameData.f_lip` | standing |
| Universal `b` in `IsGameData.f_lip` | standing |
| `IsGameData.h_cont`: joint continuity of h | standing |
| Universal `z : ℝⁿ × (A × B)` in `IsGameData.h_cont` | standing |
| `IsGameData.h_bound`: abs(h(x,a,b)) ≤ C | standing |
| Universal `x` in `IsGameData.h_bound` | standing |
| Universal `a` in `IsGameData.h_bound` | standing |
| Universal `b` in `IsGameData.h_bound` | standing |
| `IsGameData.h_lip`: abs(h(x₁,a,b)-h(x₂,a,b)) ≤ C norm(x₁-x₂) | standing |
| Universal `x₁` in `IsGameData.h_lip` | standing |
| Universal `x₂` in `IsGameData.h_lip` | standing |
| Universal `a` in `IsGameData.h_lip` | standing |
| Universal `b` in `IsGameData.h_lip` | standing |
| `IsGameData.g_bound`: abs(g(x)) ≤ C | standing |
| Universal `x` in `IsGameData.g_bound` | standing |
| `IsGameData.g_lip`: abs(g(x₁)-g(x₂)) ≤ C norm(x₁-x₂) | standing |
| Universal `x₁` in `IsGameData.g_lip` | standing |
| Universal `x₂` in `IsGameData.g_lip` | standing |
| `hminimax : IsaacsMinimaxCondition f h` | source |
| Universal `x : ℝⁿ` in hminimax | source |
| Universal `p : ℝⁿ` in hminimax | source |
| Equality H^-(x,p)=H^+(x,p) inside hminimax | source |
| Closed-strip point `p : ℝ × ℝⁿ` in value equality | source |
| `p ∈ [0,T] × ℝⁿ` | source |
| `φ : ℝ × ℝⁿ → ℝ` in each viscosity test | source |
| `ContDiff ℝ 1 φ` | source |
| Contact `t₀ : ℝ` | source |
| `t₀ ∈ (0,T)` | source |
| Contact `x₀ : ℝⁿ` | source |
| Upper contact: `IsLocalMax (u-φ) (t₀,x₀)` | source |
| Lower contact: `IsLocalMin (u-φ) (t₀,x₀)` | source |
| Subsolution component of `IsTerminalViscositySolution` | source |
| Supersolution component of `IsTerminalViscositySolution` | source |
| Riesz identification of test covectors with vectors | typing |
| Control `a : ℝ → A` in lower value | standing |
| `Measurable a` in lower value | standing |
| Strategy `β : (ℝ → A) → (ℝ → B)` in lower value | source |
| Control `b : ℝ → B` in upper value | standing |
| `Measurable b` in upper value | standing |
| Strategy `α : (ℝ → B) → (ℝ → A)` in upper value | source |
| `IsNonAnticipating`: sends every measurable input to a measurable output | source |
| Input control `b` in the measurability clause (or a for β) | source |
| Measurability hypothesis on that input | standing |
| First input `b₁` (or a₁ for β) in the causality clause | source |
| Second input `b₂` (or a₂ for β) in the causality clause | source |
| Measurability of the first input | standing |
| Measurability of the second input | standing |
| Prefix endpoint `s : ℝ` | source |
| `s ∈ [t,T]` | source |
| Inputs equal a.e. on `[t,s)` imply outputs equal a.e. there | standing |
| Trajectory candidate `y : ℝ → ℝⁿ` | source |
| `IsGameTrajectory`: y continuous on `[t,T]` | standing |
| `IsGameTrajectory`: RHS interval-integrable from t to every s | standing |
| `IsGameTrajectory`: y(s)=x+integral from t to s of f(y,a,b) | source |
| Universal `s` in trajectory integrability | source |
| `s ∈ [t,T]` in trajectory integrability | source |
| Universal `s` in trajectory identity | source |
| `s ∈ [t,T]` in trajectory identity | source |
| Integration time `τ` in trajectory RHS | source |
| Integration time `s` in payoff | source |
| Inner extremum control `a` for H^- and H^+ | source |
| Inner extremum control `b` for H^- and H^+ | source |

Verdict: PASS — the target is the source’s value equality and common interior equation, with the remaining boundary-value properties explicitly attributed to the separate existence/uniqueness result.

## Source against note; note against Lean

Corollary 3.6 (`chapter3-HJ.tex:218`) assumes universal minimax and concludes U=V solving the common terminal problem. The note’s Statement carefully distinguishes this theorem’s two conclusions from BUC, terminal data and uniqueness already supplied by `Game-Values-Solve-Isaacs-Equations`. That attribution prevents a claim that a conjunction absent from the target was proved here.

`lean/PDEBase/HamiltonJacobi/IsaacsEquation.lean:923` and its target in `Challenges/PDEBase/HamiltonJacobi/IsaacsEquation.lean` have the same binders and conclusion: equality for every point of [0,T]×ℝⁿ and terminal-viscosity solution status for U with H^-. `IsaacsMinimaxCondition` expands at `lean/PDEBase/Spec/HamiltonJacobi/IsaacsHamiltonians.lean:57` to equality for every x,p. It is not equality at one tested gradient, nor a premise that U=V. No boundary or time restriction is lost; the PDE is tested only in (0,T).

Independent argument: both values are BUC terminal solutions by Theorem 3.4. Replace H^+ by H^- using the minimax identity, and apply uniqueness with v=U to obtain U=V throughout the closed strip. The solution property of U survives the replacement. The proof in the production file follows that argument. There are no new constants or optimizer witnesses in the conclusion; the value depends only on f,h,g,T,t,x as in the source.

The premises are satisfiable by singleton controls with f=h=g=0,C=0,T=1, or by the nonconvex absolute-difference example with C=√2 and g=0. Minimax is not automatic: A=B={-1,1}, f=0,h=ab yields -1 versus +1, so the premise has mathematical content. Neither the bound C nor its quantification depends on x,p. This is the actual corollary, not a substitute inequality or weak local result.

## Definitions, representative independence and junk-value checks

I read `lean/PDEBase/Spec/Control/DifferentialGame.lean:39` through `:124`. `IsGameData` contains exactly the nine fields enumerated in the table; it contains neither a PDE conclusion nor an unproved DPP. Its C≥0 convention adds the harmless zero endpoint to the source’s positive bound: zero bounds force f=h=g=0. The Euclidean dimension may be zero, where the trajectory is constant and the same formulas hold.

`IsNonAnticipating` includes both measurability preservation and a.e. prefix causality. Taking the prefix endpoint T enforces invariance under a.e. changes on the whole interval; changing a control outside [t,T] cannot affect the value. Globally defined Borel controls are a representative presentation of the interval controls: extend a Borel interval control by a fixed element of the nonempty control space; a Lebesgue-measurable control into a compact metric space has an a.e. Borel version. Extending or choosing such representatives leaves the value unchanged because strategies respect a.e. equality. `gameTrajectory_congr_ae` and `gamePayoff_congr_ae` at `lean/PDEBase/Control/DifferentialGame.lean:212` and `:284` provide the corresponding invariance in the library.

`gameTrajectory` does use `Classical.choose` with a constant fallback. This is safe here: existence follows from the bounded continuous, uniformly spatially Lipschitz ODE with measurable controls; `exists_gameTrajectory` at `lean/PDEBase/Control/DifferentialGame.lean:74` constructs it. `IsGameTrajectory` explicitly includes interval integrability, so its integral identity cannot be satisfied using a junk integral. Gronwall uniqueness fixes the trajectory on [t,T] independently of the choice; only that restriction is used by the payoff. Values outside that interval may be arbitrary and are immaterial.

The running payoff is measurable along the trajectory and uniformly bounded on a finite interval. The proof `intervalIntegrable_gamePayoff` at `lean/PDEBase/Control/DifferentialGame.lean:263` verifies actual interval integrability. Its absolute payoff is ≤C(T-t)+C. Constant controls and constant strategies supply nonempty ranges; this common bound supplies bounded inner and outer ranges for both value functions. Thus real sSup/sInf never fall back to zero here. Likewise, at fixed x,p the static affine payoff has absolute value ≤C‖p‖+C, and compactness/continuity give genuine attained Isaacs extrema.

The terminal predicates at `lean/PDEBase/Spec/HamiltonJacobi/TerminalViscosity.lean:43`, `:61`, `:76` have reversed test signs. Every test is globally C1, so `fderiv` is genuine, and Riesz duality converts its spatial linear functional to the gradient vector. Strict normalized local tests from the source are equivalent: shift by a constant, perturb by ±ε times squared distance, and localize with a cutoff. Since (0,T) is open, ambient versus relative contact makes no difference. BUC and the terminal value are explicitly supplied, so splitting them from the PDE predicate loses none of the source solution concept. The source’s test-gradient misprint is already recorded in row 8 of `paper_registry/misprints/Tran2021.md`.

These are finite-dimensional vector statements. No compact-support density, L∞ dual representation or weak-L1 compactness principle is used; no zero division occurs. All hypotheses have their usual readable mathematical meanings.


## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems, and no mechanical warnings, including no nullary Prop warning. It reported 448 upstream declarations lacking notes project-wide, without a warning for these statements. No other system’s comparison was read. Source, definitions and challenge signatures were inspected; this audit does not claim a new build or kernel replay. The final comparison is checked with `mfg.py audit-form`.
