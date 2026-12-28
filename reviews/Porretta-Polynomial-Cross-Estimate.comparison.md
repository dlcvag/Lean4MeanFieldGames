# Fidelity comparison: Porretta-Polynomial-Cross-Estimate

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: GPV pp. 61,68-69, Corollary 6.16 in Section 6.8. Fix the periodic unit torus, T>0, viscosity one, V=0, smooth positive classical solution of (6.2)-(6.3), probability initial density m0. The source assumes m0 C1 bounded below by kappa0>0, terminal uT C2 with uT>=1, and F nondecreasing and nonnegative. For every r>=1 it bounds integral m F(m) u^(r-1)+integral u^(r-1)|Du|^2(m+m0) by C integral u^(r-1)+c_r. The displayed text says the constants depend only on r,F and the C1/C2 data norms; the proof separates an r-independent coefficient from r-dependent remainder. They cannot depend on the particular solution. No infinite exponent is asserted: this is a real-power moment bound, not an Lp-norm endpoint theorem.

Verdict: FAIL

The estimate is true and the note matches Lean/challenge, but global monotonicity of the supplied real extension F is an excess hypothesis relative to the source. The note does not identify this as a restricted source result in the manner required by section 7.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d | standing | Finite periodic dimension. |
| T | source | Finite horizon. |
| κ₀ | source | Strict positive lower-density bound. |
| M₁ | source | Uniform C1 data bound, coordinate form. |
| M₂ | source | Uniform C2 terminal-data bound, coordinate form. |
| hT | source | T>0. |
| hκ₀ | source | κ₀>0. |
| F : ℝ→ℝ | typing | Total real function extends the source coupling on nonnegative densities. |
| hF_mono : Monotone F | excess | Requires monotonicity also on negative densities; GPV p.61 defines F only on positive/nonnegative densities, and no ruling authorizes this restriction. |
| hF_nonneg | source | Nonnegativity at every nonnegative z. |
| z and 0≤z in hF_nonneg | source | All physically relevant densities. |
| C and C>0 | source | Uniform coefficient of the moment integral. |
| r : ℝ | source | Any finite real exponent. |
| 1≤r | source | Exponent range. |
| c_r and c_r>0 | source | Exponent-dependent remainder. |
| u | source | Every classical solution value function. |
| m | source | Every classical solution density. |
| m₀ | source | Every admissible initial datum. |
| u_T | source | Every admissible terminal datum. |
| ContDiff ℝ ∞ u | standing | Chapter 6 smoothness, global lift model. |
| ContDiff ℝ ∞ m | standing | Chapter 6 smoothness, global lift model. |
| periodicity of u | standing | Torus model. |
| periodicity of m | standing | Torus model. |
| m≥0 on the cylinder | source | Nonnegative density. |
| m(0)=m₀ | source | Initial condition. |
| u(T)=u_T | source | Terminal condition. |
| integral m₀=1 | standing | Probability density in (6.3). |
| κ₀≤m₀ pointwise | source | Positive lower bound in Corollary 6.16. |
| C1 bound: abs(m₀)≤M₁ | source | Zeroth part of the source C1 norm bound. |
| C1 bound: abs(∂ᵢm₀)≤M₁ | source | First derivatives, every coordinate. |
| u_T≥1 | source | Source normalization. |
| C2 bound: abs(u_T)≤M₂ | source | Zeroth part of source terminal norm. |
| C2 bound: abs(∂ᵢu_T)≤M₂ | source | First-order part. |
| C2 bound: abs(∂ᵢ∂ⱼu_T)≤M₂ | source | Second-order part. |
| HJB equation | source | Equation (6.2), epsilon=1,V=0. |
| FP equation | source | Equation (6.2), epsilon=1,V=0. |
| t and interval membership in inner hypotheses | source | Every time in [0,T]. |
| x in inner hypotheses | source | Every spatial point. |
| i and j in derivative bounds | typing | All Euclidean coordinate indices. |
| IsPeriodic: k and x | standing | Every lattice translation and spatial point. |
| t and x under integrals | standing | Lebesgue cell integrals; endpoints are null sets. |

## Source → note → Lean and counterexample

GPV p.61 takes F on positive or nonnegative densities; Corollary 6.16 asks that coupling to be nondecreasing. Lean requires `Monotone F` on all of ℝ. Values at negative densities are not used anywhere in this estimate because m≥0. Merely totalizing a source function does not justify restricting its irrelevant values. The Fidelity section mentions global monotonicity, but does not say the source only requires monotonicity on its nonnegative domain or identify the result as proving less. No recorded ruling for this extra premise was found. The restricted-result decision of plan.md section 7 requires those disclosures.

**Concrete counterexample to coverage:** take d=1,T=1,κ₀=M₁=M₂=1,F(z)=z² for all real z, m=m₀=1, u_T=1, and u(t,x)=2-t. All functions are smooth and periodic in x. The initial/terminal conditions, data bounds, mass, HJB (-u_t=1=F(1)) and FP hold. The restriction of F to nonnegative densities is smooth, nonnegative and nondecreasing, hence is admissible source data. But F(-2)=4>1=F(-1), so `Monotone F` fails. The actual inequality remains true; this counterexample demonstrates a rejected source instance, not a false Lean theorem. A monotone replacement of F on negative numbers would be different theorem input. The natural repair is `MonotoneOn F (Ici 0)` or an explicit restricted-result account.

The actual Lean declaration and challenge have whitespace-normalized identical signatures. The note has the same quantifier order and all three integrals. The citation should say §6.8 rather than §6.7.

## Constants and independent estimate check

Quantification is ∀d,T,κ₀,M₁,M₂,F, ∃C>0, ∀r≥1, ∃c_r>0, ∀u,m,m₀,u_T, hypotheses ⇒ bound. C can depend on the fixed ambient/data bounds and F but not r or any solution; c_r may additionally depend on r, never on the solution. This is a real a priori statement, not the trivial choice of a constant after seeing the integral. The source proof on p.69 supplies the r-independent coefficient despite the looser wording on p.68.

Independent sketch: comparison gives u≥1. Insert φ(s)=s^r (smoothly extended below 1), ψ(s)=s into the reorganized identity. The initial density gradient term is bounded by Young with m₀≥κ₀, using sum_i |∂ᵢm₀|²≤d M₁². Split the coupling term at m=2 max(0,M₁). Split (r-1)u^(r-2) at u=8(r-1), leaving an r-dependent multiple of the r=1 energy. The r=1 estimate bounds that energy by fixed data, so absorption yields C independent of r and c_r depending only on r and fixed data. This proof never uses F on negative densities. For example the implementation's choices A=4(max(0,M₁)F(2max(0,M₁))+2d max(0,M₁)²/κ₀), C=A+1, B=A T+4max(1,M₂), K_r=(r-1)max(1,8(r-1))^abs(r-2), c_r=4K_r B+4max(1,M₂)^r have precisely the correct dependence.

## Vacuity, junk values and endpoints

The constant-density example above also checks satisfiability. If κ₀>1, M₁<1 or M₂<1, the inner data class is empty; this is ordinary quantification over inadmissible bounds, not the only way the theorem holds. Smoothness makes the derivatives genuine. The HJB equation makes F(m) continuous on the closed cylinder. Comparison gives u≥1, so `Real.rpow` never evaluates a negative or zero base; all three integrands are continuous on a compact closure and integrable. The source uses finite real powers r≥1; infinity is not an omitted L∞ endpoint. No project bundle hides a premise, and the coordinate derivatives and half-open periodic cell have their ordinary meanings. Standard compact-support, duality, and L1 compactness traps do not arise. The failure is solely the additional monotonicity coverage restriction.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` without `--write` reported 989 notes and 0 problems; its five proved/open-task warnings concern other notes, and its 388-upstream-declarations message is aggregate. There was no target-specific or nullary-Prop warning. The definitions in this statement's project closure were inspected directly. No other comparison or seeded fixture was read, and no build or audit-record command was run.
