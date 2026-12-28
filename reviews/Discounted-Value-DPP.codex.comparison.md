# Fidelity comparison: Discounted-Value-DPP

Auditor: codex. Independent comparison; no other system’s comparison consulted.

## Source premises and quantifiers (written before opening Lean)

Source: `literature/books/Tran2021/chapter2-HJ.tex:43–137,222–301`, Theorem 2.6. Fix n, a nonempty compact metric control space V, continuous b and f on ℝⁿ×V, both globally bounded and uniformly Lipschitz in x, and λ>0. Controls are all measurable maps [0,∞)→V. For every initial x and control v, y is the unique absolutely continuous integral-ODE trajectory. Set J(x,v)=∫₀∞ exp(-λs)f(y(s),v(s)) ds and u(x)=inf_v J(x,v). For every x and every t>0, u(x)=inf_v [∫₀ᵗ exp(-λs)f(y(s),v(s)) ds + exp(-λt)u(y(t))]. The same identity at t=0 follows immediately. The source proof shifts controls and concatenates an arbitrary prefix with an epsilon-optimal continuation; it assumes neither existence of an optimal control nor continuity of controls. No constants or trajectory axioms should be silently added.

Verdict: PASS

`discountedValue_dpp_of_compact` supplies the source's actual DPP under its control/drift assumptions. `discountedValue_dpp` is a valid, explicitly described generalization to all trajectories when uniqueness is not required. Neither assumes DPP as a bundle field.

## Binder and hypothesis inventory

The common rows cover both targets and every occurrence in their definition closure. Predicate conjuncts are unpacked even though they are definitions rather than Lean structures.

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
| `hlam : 0 < lam` | source |
| `hb_lip`, bound C in the compact target | standing |
| External `x : ℝⁿ` in each theorem | source |
| External `t : ℝ` in each theorem | source |
| `ht : 0 ≤ t`, extending the source's t>0 to t=0 | ruled (plan.md section 14; immediate zero-time identity checked below) |
| `v` existential in the DPP right-hand infimum | source |
| `y` existential in the DPP right-hand infimum | source |
| Right-hand `Measurable v` | source |
| Right-hand `IsControlledTrajectory b x v y` | source |
| Right-hand set element `r : ℝ` | typing |
| Its equality to prefix cost plus continuation value | typing |

## Comparison and independent proof sketch

The note states exactly the all-pairs infimum in `lean/PDEBase/Control/DiscountedValue.lean:393` and its compact specialization at line 560. Discount, signs, terminal state and integration interval match Theorem 2.6. Under the book's uniformly Lipschitz drift there is a unique half-line trajectory for each control, so infimizing over pairs gives the same set of costs as infimizing over controls. `isControlledTrajectory_exists` at line 518 discharges hex in the compact theorem using the ODE existence result; it is not left as an extra hypothesis. Dropping the unused spatial Lipschitz condition on f strengthens the theorem and does not remove source instances.

For the generalized form, use the same concrete Euclidean state space and the same measurable-control model, but minimize over all integral trajectories of b. This serves the existing controlled-ODE interface, consistent with plan.md section 14. Fix an admissible pair (v,y) and split its absolutely convergent discounted cost at t. The shifted pair is admissible from y(t), so its tail cost is at least u(y(t)); taking infima gives one inequality. Conversely, for every prefix pair, choose an epsilon-optimal continuation pair from y(t), which exists because the cost set is nonempty and bounded below. Glue controls and trajectories at t. Both pieces satisfy the integral equation and local integrability, so the glued pair is admissible without needing uniqueness. Its total cost is at most the prefix plus discounted continuation value plus exp(-λt)ε. Let ε decrease to zero and take the prefix infimum. This proves the more general statement without compactness, boundedness or continuity assumptions on b once hex and the integral-trajectory definition hold. No new abstract geometric setting is introduced.

At t=0 every admissible trajectory starts at x and the finite integral is zero. The right-hand set is the nonempty singleton {u(x)}, proving the added endpoint. The conclusion introduces no constant or uniform optimizer; epsilon-optimal continuations may depend on λ,f,b, the prefix endpoint, and epsilon, exactly as in the source proof. No measurable selection of continuations indexed by all states is assumed or needed.

Vacuity check: take V a singleton, b=0, f=0 and any λ>0, C=0. The constant trajectory verifies every condition and both infima equal zero. A nonzero constant running cost c gives u=c/λ and prefix c(1-exp(-λt))/λ, verifying the discount and sign convention. These are ordinary mathematical witnesses; I did not add Lean files to instantiate them. The source theorem is present, not just a cost-splitting lemma; both inequalities and all t≥0 are in the target. All hypotheses are standard control-theoretic statements and readable.

## Definition closure and safeguards

I opened `lean/PDEBase/Spec/Control/DiscountedValue.lean`, not just the theorem signatures. `IsControlledTrajectory` has exactly the three conjuncts enumerated in the table: continuity, local integrability, and the integral equation. The equation at zero forces y(0)=x. Local integrability makes the primitive absolutely continuous; it is not a meaningless identity using a nonintegrable drift's zero integral. The predicate has no fixed Prop assumption and does not contain DPP or a regularity conclusion.

`discountedCost` integrates exp(-λs) f(y(s),v(s)) on `Ici 0`; `discountedValue` takes a real infimum over all measurable-control/trajectory pairs. Bodies, carriers and characterization PASS on the hypotheses in this note. The controls live on ℝ for convenient shifts and gluing: every measurable half-line control extends measurably by a fixed control for negative time, and every trajectory can be extended there arbitrarily. No negative-time value enters an integral or ODE constraint. Pointwise trajectories are appropriate; if two continuous trajectories agree a.e. on the half-line, they agree everywhere there. Changing the control a.e. does not change the integral equation or cost. Consequently representative independence PASS on the actual domain; arbitrary choice PASS, since neither value definition chooses a control or trajectory.

The estimate abs(exp(-λs) f(y(s),v(s)))≤C exp(-λs), with λ>0, supplies a genuine integrable majorant. The cost composition is measurable by joint continuity of f, continuity of y and measurability of v. `integrableOn_discountedCost` (`lean/PDEBase/Control/DiscountedValue.lean:232`) establishes this explicitly. C≥0 follows from `hf_bound` by choosing a control value and a state even where not separately assumed. Every cost belongs to [-C/λ,C/λ]. A constant control and hex (or the compact-control ODE existence theorem) give a competitor. Thus no empty or unbounded real infimum, no junk integral, and no division by zero occurs. The finite-dimensional vector trajectory takes values in a complete Euclidean space. None of the compact-support, L∞-duality or L¹ weak-compactness traps is used.

## Mechanical checks and scope

`mfg.py coherence` produced no statement-specific warnings for this note, including no nullary-Prop warning. Its exit status 1 was for stale `docs/ledger.csv`; it also printed the global count of 457 upstream declarations lacking notes. I left all records unchanged. The local definition closure was inspected as text; no bare fixed proposition occurs. The challenge imports only Mathlib and the specification. The requested production and challenge signatures match after whitespace normalization, with no solution import in the challenge. This is a fidelity audit, not a fresh build or challenge-check receipt. Source labels and bibliography key were checked locally. The final form check is `mfg.py audit-form`.

Validation result: `mfg.py audit-form` accepted this comparison (PASS). Only the six requested comparison files were modified; no audit record or git write was made.
