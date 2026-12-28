# Fidelity comparison: Initial-Solution-Game-Representation

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Section 3.2 assumes a common C>0: |H(x,0)|≤C and |H(x,p)-H(y,q)|≤C(|x-y|+|p-q|) for every x,y,p,q; H is uniformly coercive in p. Terminal g (or initial u0) is bounded Lipschitz with sup norm plus gradient bound ≤C. The unique solution u is Lipschitz on the closed time strip. Choose any R>0 bounding its spatial gradient throughout that strip, and let A be the closed radius-R ball and B the closed unit ball. The game has f=Cb. Terminal running payoff is H(x,a)-C a·b; initial running payoff is -H(x,a)-C a·b, evaluated at starting time T-t. The source states the formulas for all x and 0<t<T. No optimal strategy is asserted to exist.

Theorem `thm: rep u initial` applies to every solution with the stated spatial bound, and every x,0<t<T. Time reversal v(x,s)=u(x,T-s) changes H to -H; it does not reflect p.

## Binder and hypothesis inventory

Every top-level binder and every project predicate component used by the conclusion is listed. There is no project structure assumed as an opaque bundle.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `C : ℝ` | source |
| `R : ℝ` | source |
| `T : ℝ` | source |
| `hC : 0 ≤ C` | source |
| `hR : 0 ≤ R` | source |
| `hT : 0 < T` | source |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `hH0`: uniform origin bound by C | source |
| Universal `x` in hH0 | source |
| `hHLip`: joint Lipschitz estimate with C | source |
| Universal `x` in hHLip | source |
| Universal `y` in hHLip | source |
| Universal `p` in hHLip | source |
| Universal `q` in hHLip | source |
| `u₀ : ℝⁿ → ℝ` | source |
| `hu₀_bdd`: absolute value bounded by C | source |
| Universal `x` in the data bound | source |
| `hu₀_lip`: spatial Lipschitz bound by C | source |
| Universal `x` in the data Lipschitz bound | source |
| Universal `y` in the data Lipschitz bound | source |
| `u : ℝ × ℝⁿ → ℝ` | source |
| `hu_bdd`: bounded image on the closed strip | source |
| `hu_uc`: uniform continuity on the closed strip | source |
| `hu_sol`: the interior viscosity solution predicate | source |
| `hu_init`: u(0,x)=u₀(x) | source |
| Universal `x` in the boundary equality | source |
| `hu_lip`: R-Lipschitz in x at every interior time | source |
| Universal `t` in hu_lip | source |
| `t ∈ (0,T)` in hu_lip | source |
| Universal `x` in hu_lip | source |
| Universal `y` in hu_lip | source |
| Query `t : ℝ` in the conclusion | source |
| `t ∈ [0,T]` in the conclusion | source |
| Query `x : ℝⁿ` in the conclusion | source |
| Test function `φ` | source |
| `ContDiff ℝ 1 φ` | source |
| Contact time `t₀` | source |
| `t₀ ∈ (0,T)` | source |
| Contact point `x₀` | source |
| Relative upper contact on the open strip | source |
| Relative lower contact on the open strip | source |
| Subsolution component of hu_sol | source |
| Supersolution component of hu_sol | source |
| Riesz representation of the spatial test derivative | typing |
| Control subtype A: value `a : ℝⁿ` | source |
| A membership: `‖a‖ ≤ R` | source |
| Control subtype B: value `b : ℝⁿ` | source |
| B membership: `‖b‖ ≤ 1` | source |
| Measurable control `a : ℝ → A` in the value | standing |
| `Measurable a` in the value | standing |
| Strategy `β : (ℝ → A) → (ℝ → B)` in the value | source |
| `IsNonAnticipating`: measurability preservation | source |
| Universal input control in measurability preservation | source |
| Measurability hypothesis on that input | standing |
| First input control in prefix causality | source |
| Second input control in prefix causality | source |
| Measurability of the first input | standing |
| Measurability of the second input | standing |
| Prefix endpoint `s` | source |
| Membership of s in the game time interval | source |
| A.e. equality of inputs on the prefix | standing |
| A.e. equality of outputs on the prefix | standing |
| Trajectory candidate `y : ℝ → ℝⁿ` | source |
| `IsGameTrajectory`: continuity on the game interval | standing |
| `IsGameTrajectory`: interval integrability of RHS | standing |
| `IsGameTrajectory`: integral ODE identity from the starting state | source |
| Universal endpoint `s` in trajectory integrability | source |
| Membership of s in the game interval in integrability | source |
| Universal endpoint `s` in the integral identity | source |
| Membership of s in the game interval in the identity | source |
| Integration variable `τ` in the trajectory identity | source |
| Integration variable `s` in the payoff | source |

Verdict: PASS — the formula has the correct time reversal, Hamiltonian sign and time interval, and its disclosed extension beyond coercive Hamiltonians is valid.

## Source against note; note against Lean

Theorem 3.13 (`chapter3-HJ.tex:632`) uses lower-value strategies on [T-t,T], terminal data u₀ and running payoff -H(y,a)-C a·β[a]. The note has exactly that formula. The target `lean/PDEBase/HamiltonJacobi/GameRepresentation.lean:359` matches `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.lean`: dynamics are +C b, the payoff uses -H (not H(x,-a)), and the final arguments are `u₀ T (T-t) x`. In particular the control horizon is t, not T-t, even though its starting time is T-t.

The source assumes uniform coercivity, positive R,C and a sum bound on u₀. The note openly omits coercivity, assumes an actual BUC solution with its spatial Lipschitz constant, allows R=C=0, splits the sum bound into two individual bounds, and includes both time endpoints. These are genuine strengthenings of the conditional representation statement, not additional hypotheses that exclude a source solution. The source supplies existence and Lipschitz regularity; this target does not claim to prove existence from the data alone. Every source solution satisfies the stated premises. No uniqueness or game representation is assumed in hu_sol.

## Independent proof sketch and dependence of constants

Set v(s,x)=u(T-s,x) and K(x,p)=-H(x,p). For an upper test of v, the reversed test of u has the same spatial derivative and opposite time derivative. Negating u’s initial-value residual inequality gives precisely the terminal subsolution sign; the lower-test sign is analogous. Hence v is a terminal viscosity solution of v_s+K=0, with terminal datum u₀. Composition with time reversal preserves BUC, boundedness and the spatial R-Lipschitz bound. K has the same origin and joint Lipschitz bounds; its lack of coercivity is irrelevant to this conditional argument.

For the game with payoff K(x,a)-C a·b, the inner ball infimum is K(x,a)-C‖p-a‖; maximizing over a gives K(x,p) whenever ‖p‖≤R. A C1 test touching an R-Lipschitz spatial slice has spatial derivative norm ≤R: directional difference quotients and their opposites bound its action on every unit vector. Consequently v solves the equation for the game’s lower Hamiltonian at every test contact. The game satisfies the data assumptions, and uniqueness of the BUC terminal problem identifies v with its lower value. Evaluating at s=T-t gives the claimed formula. Equality includes t=0 and T because uniqueness is on the closed strip; alternatively use continuity from the interior.

No existence witness or optimization strategy is asserted. C is the given uniform data constant, R is any supplied spatial bound for u, and both are fixed before querying x,t. The auxiliary game bound is the explicit K₀=C(1+2R), independent of x,t and controls. The source’s positive-constant case is included with its actual chosen C, rather than silently changing the coefficient of the dynamics.

## Expanded game data and definition checks

No `IsGameData` structure is a binder of this theorem. Nevertheless the conclusion’s game meets all nine fields of `lean/PDEBase/Spec/Control/DifferentialGame.lean:39`, with K₀=C(1+2R): `C_nonneg` follows from C,R≥0; `f_cont` from the linear map Cb; `f_bound` from ‖b‖≤1 and C≤K₀; `f_lip` from independence of x; `h_cont` from joint Lipschitz continuity of H and the inner product; `h_bound` from C+2CR=K₀; `h_lip` from the C spatial bound of H; `g_bound` and `g_lip` (with u₀ in the initial theorem) from their supplied C bounds. This checks every field rather than importing an opaque game-validity assumption. No additional measurable selection, minimax condition, trajectory bound or conclusion is hidden in the data.

The value at `lean/PDEBase/Spec/Control/DifferentialGame.lean:101` is genuinely inf_β sup_a of the trajectory payoff. The strategy predicate at line 88 quantifies all measurable inputs, preserves measurability and respects a.e. equality on every time prefix. This matches the source’s a.e. convention. Globally Borel controls merely extend interval controls by a fixed point; compact metric targets admit a.e. Borel versions of Lebesgue controls. Prefix causality and `gamePayoff_congr_ae` ensure the value does not depend on representatives or extensions outside the game interval.

The ball contains zero even at R=0, and the unit ball is nonempty. Constant controls and strategies make both optimization ranges nonempty. Every payoff has absolute value ≤K₀(T-start+1), so the inner supremum and outer infimum are finite genuine extrema in the order-completeness sense; attainment over strategies is not claimed. The running payoff is measurable and bounded on a finite interval, hence integrable. `IsGameTrajectory` requires integrability explicitly. `gameTrajectory` chooses an existing trajectory, with uniqueness on the game interval; its constant fallback is unreachable under these data. The canonical function’s unconstrained values outside the interval are never used.

The solution predicates test only C1 functions, so their Fréchet derivatives are genuine. Riesz duality is an isometric identification with the Euclidean gradient. Interior local and relative contacts agree, strict contacts can be produced by adding a squared-distance perturbation, and locally C1 tests can be cut off to global tests. The separate BUC and boundary hypotheses restore the full solution notion of the source. The terminal test-gradient misprint is the already recorded row 8 of `paper_registry/misprints/Tran2021.md`; the initial definition has the analogous recorded row 1. Neither is silently propagated into the target.

## Vacuity, endpoints, readability and weak targets

H=0, boundary data zero, u=0, C=R=0,T=1 satisfies all premises. A nonzero check is H≡c, with C≥|c|, zero boundary data and R=0: the terminal solution is c(T-t), and the initial solution is -ct. The game has the corresponding constant running payoff ±c, so the formula produces precisely those values even though dynamics Cb need not vanish. This checks time orientation and sign without relying on an all-zero instance. The closed time endpoints and radius-zero case are included. Dimension zero causes no defect.

The conclusion is the actual trajectory-payoff representation via the expanded lower value, not a Hamiltonian identity standing in for it. It does not assert construction of u, an optimal strategy, or equality outside the closed time strip. All hypotheses have ordinary mathematical readings. No unsupported vector-target generality, compact-support convention, L∞ duality or weak-L1 compactness claim occurs. Division only appears in a possible elementary proof of the unit-ball minimum and is separated from the p=a case; neither statement uses division.

## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems and no mechanical warnings, including no nullary Prop warning. Its 448 missing-upstream-note summary is project-wide, not a warning for these declarations. Source and actual definitions were inspected, and the challenge signature was compared with production; no fresh build or kernel replay is claimed. No other system’s comparison was read. The final comparison is checked with `mfg.py audit-form`.
