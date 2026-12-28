# Fidelity comparison: Discounted-Value-Regularity

Auditor: codex. Independent comparison; no other system’s comparison consulted.

## Source premises and quantifiers (written before opening Lean)

Source: `literature/books/Tran2021/chapter2-HJ.tex:43–137,322–333` and `appendix-HJ-problems.tex:330–467`, Theorem 2.9 and its exercise solution. Use the same compact nonempty metric controls, bounded jointly continuous drift/cost, uniform spatial Lipschitz bounds, positive λ, measurable controls and integral trajectories as Theorem 2.6. Let λ₀ be the uniform spatial Lipschitz constant of b (printed as the L∞ norm of Dₓb). Uniformly for all x, |u(x)|≤C/λ where C bounds |f|. If λ>λ₀, u is globally Lipschitz; the proof gives Lip(f)/(λ-λ₀). If λ=λ₀, for EACH α∈(0,1) there exists a finite global Hölder constant. If 0<λ<λ₀, there exists a finite global Hölder constant with exponent λ/λ₀. Every regime gives bounded uniform continuity. Constants may depend on the global cost bounds, λ, λ₀, and α in the critical regime, never on x,z or controls. The appendix proof compares trajectories, then splits a discounted integral at a time depending on distance; it needs no smooth drift beyond its Lipschitz bound.

Verdict: PASS

All five conclusions of Theorem 2.9 are present, each with a compact-control version discharging trajectory existence and a clearly stated generalized version. The quantitative constants depend only on the indicated global bounds and discount parameters. The critical exponent is quantified universally over 0<α<1.

## Binder and hypothesis inventory

This inventory covers `abs_discountedValue_le`, `discountedValue_lipschitz_of_gt`, `discountedValue_holder_of_eq`, `discountedValue_holder_of_lt`, `discountedValue_uniformContinuous`, and each of their five `_of_compact` counterparts. Common rows apply in every theorem where the parameter occurs; the critical case uses `lam₀` as the discount and has no separate lam. The bound theorem has no lam₀, α, hC, or hf_lip.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `V : Type*` | source |
| Universe level of V | typing |
| `[Nonempty V]` | standing |
| `[MetricSpace V]` | source |
| `[CompactSpace V]` in the compact versions | source |
| `[MeasurableSpace V]` | typing |
| `[BorelSpace V]`, identifying the measurable sets with the Borel sets | standing |
| `b : ℝⁿ → V → ℝⁿ` | source |
| `lam : ℝ`, where present | source |
| `C : ℝ` | standing |
| `f : ℝⁿ → V → ℝ` | source |
| `hf_cont : Continuous (Function.uncurry f)` | standing |
| `hf_bound`, the uniform absolute bound by C | standing |
| `z : ℝⁿ` in the uniform bounds | standing |
| `a : V` in the uniform bounds and Lipschitz conditions | standing |
| `z₁ : ℝⁿ` in the Lipschitz conditions | standing |
| `z₂ : ℝⁿ` in the Lipschitz conditions | standing |
| `hb_cont` in the compact versions | standing |
| `hb_bound` in the compact versions | standing |
| `hex`, every measurable control admits a trajectory from every point, in the noncompact versions | ruled (plan.md section 14; generalization checked below) |
| `x : ℝⁿ` universally quantified inside hex | standing |
| `v : ℝ → V` universally quantified inside hex | source |
| `Measurable v` inside hex and the admissible cost set | source |
| `y : ℝ → ℝⁿ` existential inside hex and the admissible cost set | source |
| `IsControlledTrajectory b x v y` inside hex and the cost set | source |
| Trajectory conjunct 1: `ContinuousOn y (Ici 0)` | standing |
| Trajectory conjunct 2: interval integrability of b(y(s),v(s)) on every [0,t] | source |
| Trajectory conjunct 3: `y t = x + ∫₀ᵗ b(y(s),v(s)) ds` | source |
| `t : ℝ` quantified in trajectory conjuncts 2 and 3 | source |
| `0 ≤ t` in trajectory conjuncts 2 and 3 | source |
| `τ : ℝ` in the trajectory integrals | source |
| `s : ℝ` in the discounted integrals | source |
| `r : ℝ` in the set defining discountedValue | typing |
| Equality of r to the cost inside the defining set | typing |
| External `x : ℝⁿ` in the two bound theorems | source |
| `hlam : 0 < lam` in the bound, subcritical and uniform-continuity theorems | source |
| `lam₀ : ℝ` in regularity theorems | source |
| `hlam₀ : 0 ≤ lam₀` in the Lipschitz and uniform-continuity theorems | source |
| `hlam : lam₀ < lam` in the Lipschitz theorems | source |
| `hlam₀ : 0 < lam₀` in the critical theorems | source |
| `hlt : lam < lam₀` in the subcritical theorems | source |
| `hC : 0 ≤ C` in regularity theorems | standing |
| `hb_lip` with constant C in the compact bound theorem | standing |
| `hb_lip` with constant lam₀ in all regularity theorems | source |
| `hf_lip`, uniform spatial Lipschitz bound C | standing |
| `α : ℝ≥0` in both critical theorems | source |
| `hα0 : 0 < (α : ℝ)` | source |
| `hα1 : (α : ℝ) < 1` | source |
| Nonnegative proof component of each constructed NNReal Hölder or Lipschitz constant | typing |
| Nonnegative proof component of the constructed exponent lam/lam₀ | typing |
| First arbitrary point in LipschitzWith and HolderWith | source |
| Second arbitrary point in LipschitzWith and HolderWith | source |
| Arbitrary tolerance ε in UniformContinuous | source |
| Hypothesis ε>0 in UniformContinuous | source |
| Existential positive radius δ in UniformContinuous | source |
| Positivity of δ and the uniform implication at all pairs of points | source |

The source writes λ₀ as the uniform norm of Dₓb. Since it only assumes spatial Lipschitz regularity, this is the weak/a.e. derivative norm for the Lipschitz representative, uniform in controls, equivalently the optimal uniform Lipschitz bound. There is no measure on V chosen by the source, and Lean does not invent an a.e.-in-control interpretation. Allowing any larger Lipschitz bound is justified by the same Grönwall argument below; choosing the optimal one recovers the source's three regimes.

## Source against note; note against Lean

The note's five numbered items match the ten signatures. The bound is pointwise for every x, stronger than just an a.e. L∞ bound. The Lipschitz conclusion has constant C/(λ-λ₀), not C/λ. At equality the function is `discountedValue b lam₀ f`, so equality of the two parameters is imposed by substitution, not omitted. The critical constant is (2C/λ₀)(1+1/(1-α)). In the subcritical case the exponent is exactly λ/λ₀ and the constant is 2C(1/(λ₀-λ)+1/λ). Uniform continuity is explicitly proved; boundedness comes from the first pair of theorems, so the source's BUC conclusion is not lost.

The four compact regularity wrappers in `lean/PDEBase/Control/DiscountedValueRegularity.lean:635–714` supply `isControlledTrajectory_exists` using hb_cont, hb_bound and hb_lip. The compact absolute bound is in `lean/PDEBase/Control/DiscountedValue.lean:538`. The generic targets are in the same modules. I checked the signatures and the wrapper bodies: no trajectory-existence premise remains hidden in the compact forms. A single C for the drift bound, cost bound and cost Lipschitz bound is available by taking the maximum of the source constants. This does not tie λ₀ to that maximum or destroy the sharp regime split.

## Independent quantitative check and dependencies of constants

For the same measurable control, integral trajectories satisfy
‖yₓ(s)-y_z(s)‖≤exp(λ₀s)‖x-z‖ by Grönwall. Their running costs differ by at most C exp(λ₀s)‖x-z‖. Integrating against the discount gives the Lipschitz constant C/(λ-λ₀) when λ>λ₀. Uniform estimates pass to the nonempty bounded infima. In the other cases the DPP gives, with r=‖x-z‖,

abs(u(x)-u(z)) ≤ C r ∫₀ᵀ exp((λ₀-λ)s) ds + (2C/λ)exp(-λT).

At λ=λ₀>0 and 0<r<1, take T=log(1/r)/λ₀. The bound is at most (2C/λ₀)r(1-log r). For β=1-α>0, r^β≤1 and r^β log(1/r)≤1/β; hence the stated critical constant works. At r≥1, the absolute bound gives 2C/λ₀≤the stated constant times r^α. At r=0 the claim is equality.

For 0<λ<λ₀, taking T=log(1/r)/λ₀ for 0<r<1 gives at most [C/(λ₀-λ)+2C/λ]r^(λ/λ₀), bounded by Lean's stated constant. For r≥1 use 2C/λ; for r=0 use equality. Thus both explicit constants are valid (not claimed optimal). Every denominator is strictly positive in its own regime, and the Hölder exponents are positive; the subcritical exponent is strictly less than one. At λ₀=0 only the λ>λ₀ case is needed. α=1 is deliberately not asserted in the critical case, just as in the source.

This proof uses only existence of trajectories, their integral equation, the uniform spatial Lipschitz bound of b, and the cost assumptions; it proves the generalized versions in the same Euclidean setting under plan.md section 14. The constants are chosen before evaluation points or controls. They depend on C, λ, λ₀ and (only in the critical case) α. The uniform-continuity radius may depend on the tolerance and these global constants, never on x. The proof takes no weakly convergent subsequence of L¹ trajectories.

Nonvacuity holds in every regime: singleton controls and b=f=0, C=0, with λ₀=0<λ for the first regime; λ=λ₀=1 and any α∈(0,1) for the critical regime; λ=1, λ₀=2 for the subcritical regime. A zero drift satisfies any nonnegative Lipschitz bound. Nonzero bounded Lipschitz costs and zero drift also fit after enlarging C. No theorem is merely an estimate assuming the desired regularity: all bounds are derived from drift and cost data. The explicit constants and the use of Euclidean norms keep the statements readable.

## Definition closure and safeguards

I opened `lean/PDEBase/Spec/Control/DiscountedValue.lean`, not just the theorem signatures. `IsControlledTrajectory` has exactly the three conjuncts enumerated in the table: continuity, local integrability, and the integral equation. The equation at zero forces y(0)=x. Local integrability makes the primitive absolutely continuous; it is not a meaningless identity using a nonintegrable drift's zero integral. The predicate has no fixed Prop assumption and does not contain DPP or a regularity conclusion.

`discountedCost` integrates exp(-λs) f(y(s),v(s)) on `Ici 0`; `discountedValue` takes a real infimum over all measurable-control/trajectory pairs. Bodies, carriers and characterization PASS on the hypotheses in this note. The controls live on ℝ for convenient shifts and gluing: every measurable half-line control extends measurably by a fixed control for negative time, and every trajectory can be extended there arbitrarily. No negative-time value enters an integral or ODE constraint. Pointwise trajectories are appropriate; if two continuous trajectories agree a.e. on the half-line, they agree everywhere there. Changing the control a.e. does not change the integral equation or cost. Consequently representative independence PASS on the actual domain; arbitrary choice PASS, since neither value definition chooses a control or trajectory.

The estimate abs(exp(-λs) f(y(s),v(s)))≤C exp(-λs), with λ>0, supplies a genuine integrable majorant. The cost composition is measurable by joint continuity of f, continuity of y and measurability of v. `integrableOn_discountedCost` (`lean/PDEBase/Control/DiscountedValue.lean:232`) establishes this explicitly. C≥0 follows from `hf_bound` by choosing a control value and a state even where not separately assumed. Every cost belongs to [-C/λ,C/λ]. A constant control and hex (or the compact-control ODE existence theorem) give a competitor. Thus no empty or unbounded real infimum, no junk integral, and no division by zero occurs. The finite-dimensional vector trajectory takes values in a complete Euclidean space. None of the compact-support, L∞-duality or L¹ weak-compactness traps is used.

## Mechanical checks and scope

`mfg.py coherence` produced no statement-specific warnings for this note, including no nullary-Prop warning. Its exit status 1 was for stale `docs/ledger.csv`; it also printed the global count of 457 upstream declarations lacking notes. I left all records unchanged. The local definition closure was inspected as text; no bare fixed proposition occurs. The challenge imports only Mathlib and the specification. The requested production and challenge signatures match after whitespace normalization, with no solution import in the challenge. This is a fidelity audit, not a fresh build or challenge-check receipt. Source labels and bibliography key were checked locally. The final form check is `mfg.py audit-form`.

Validation result: `mfg.py audit-form` accepted this comparison (PASS). Only the six requested comparison files were modified; no audit record or git write was made.
