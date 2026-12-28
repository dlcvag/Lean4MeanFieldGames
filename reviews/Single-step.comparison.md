# Fidelity comparison: Single-step

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, pp. 41–46, Propositions 4.12, 4.15, 4.17, 4.20 and Corollary 4.21: smooth nonnegative periodic Fokker–Planck densities m solve (4.2), with initial data (4.3). Put β_n=θ^nβ₀, θ>1; interpolation requires p>d/2 and r>2p/(2p−d) in the finite-p case. The differential step is y′_{n+1}≤C(1+‖b²‖_p^r y_n^θ), y_n=∫m^β_n. A uniform bound for y₀ and the initial y_n is used. Integration and induction give exponent r_n=r(θ^n−1)/(θ−1) of the drift norm. The L∞ case assumes d>2 and the stated κ,r relations. Constants may depend on n, T, initial data and fixed exponents, not the particular drift/trajectory once these controls are fixed. These are PDE statements with scalar integration steps in their proofs, not a printed arbitrary-trajectory theorem.

Verdict: PASS — The integration and iteration bounds preserve the exponent recursion and quantify K before the trajectory and weight.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| one step: y | ruled | plan.md section 14; justified by the independent proof sketch below; scalar trajectory instead of a PDE moment |
| one step: y₀ | ruled | plan.md section 14; justified by the independent proof sketch below; scalar trajectory instead of a PDE moment |
| one step: y' | typing | Derivative witness |
| one step: w | ruled | plan.md section 14; justified by the independent proof sketch below; scalar trajectory instead of a PDE moment |
| one step: T | ruled | plan.md section 14; justified by the independent proof sketch below; scalar trajectory instead of a PDE moment |
| one step: C | ruled | plan.md section 14; justified by the independent proof sketch below; scalar trajectory instead of a PDE moment |
| one step: M | ruled | plan.md section 14; justified by the independent proof sketch below; scalar trajectory instead of a PDE moment |
| one step: θ | ruled | plan.md section 14; justified by the independent proof sketch below; scalar trajectory instead of a PDE moment |
| one step: hC | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: hθ | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: hw_int | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: hw_nonneg | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: hy₀_nonneg | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: hy₀_le | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: hy_deriv | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: hy_le | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: τ | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| one step: τ∈[0,T] | ruled | plan.md section 14; justified by the independent proof sketch below; explicit real-variable version of GPV time integration |
| weighted: T | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: θ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: M : ℕ→ℝ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: C : ℕ→ℝ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: hT | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: hθ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: hM | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: hC | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: n | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| weighted: K | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: 0≤K | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: y | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: y' | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: w | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: IntegrableOn w [0,T] | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: w nonnegative | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: ∀ k<n, y_k nonnegative | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: y₀≤M₀ | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: ∀ k<n, y_{k+1}(0)≤M_{k+1} | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: ∀ k<n, derivative of y_{k+1} | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: ∀ k<n, differential upper bound | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: τ | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| weighted: τ∈[0,T] | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: T | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: θ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: M : ℕ→ℝ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: C : ℕ→ℝ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: hT | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: hθ | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: hM | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: hC | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: n | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: r | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: hr : 0<r | ruled | plan.md section 14; justified by the independent proof sketch below; fixes the uniform iteration data |
| constant: K | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: 0≤K | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: y | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: y' | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: B | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: 0≤B | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: ∀ k<n, y_k nonnegative | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: y₀≤M₀ | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: ∀ k<n, y_{k+1}(0)≤M_{k+1} | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: ∀ k<n, derivative of y_{k+1} | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: ∀ k<n, differential upper bound | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: τ | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |
| constant: τ∈[0,T] | ruled | plan.md section 14; justified by the independent proof sketch below; quantified scalar form of the induction step |

## Source → note → Lean

Read `lean/AnalysisBase/TimeSpaces/DifferentialInequalities.lean:176`, :225 and :323 and the matching challenge. All three signatures agree textually after whitespace normalization. The note explicitly presents scalar integration and iteration, not the upstream interpolation/PDE estimates. The generality serves the same moment hierarchy and is justified below under section 14.

The first Lean signature does not assume T≥0, whereas the note opens with that condition. This is not a lost mathematical case: for T<0 the conclusion quantifies over an empty interval and says nothing; any τ in its conclusion already implies T≥0. The iterative declarations explicitly carry hT. The first lemma allows θ=0 and C=0, correctly, whereas the recursive geometric-series statements require θ>1. Real x^0=1 includes x=0 as in the polynomial convention.

Independent proof: 0≤y₀≤M and θ≥0 imply y₀^θ≤M^θ. The derivative is bounded by the integrable majorant C(1+wM^θ). The one-sided derivative integral inequality gives y(τ)−y(0)≤Cτ+CM^θ∫₀^τw; it does not require y′ itself to be integrable. In the iteration put W=∫₀ᵀw≥0 and a_n=(θ^n−1)/(θ−1). Starting with y₀≤M₀, induction gives y_n≤K_n(1+W^a_n). The next estimate involves W(1+W^a_n)^θ, bounded by a fixed multiple of 1+W^(1+θa_n). Since a_{n+1}=1+θa_n, choose K_{n+1} from M_{n+1}, C_n,T,K_n,θ. For n=0 use any sufficiently large K₀; W^0=1 makes this harmless even W=0. For w=B^r, W=TB^r and the powers of T are absorbed into K. This establishes all generalizations without a hidden PDE hypothesis.

Dependencies: weighted K may depend on T,θ,M,C,n only; constant-drift K may additionally depend on r, but never on B or y. Lean's `∃ K≥0, ∀ y y' w/B, ...` has exactly that order. The third prose clause says the same dependency restriction explicitly. No uniformity in n or in arbitrary initial data is falsely claimed.

All integrated weights have explicit integrability; bounded time restrictions preserve it. All noninteger power bases are nonnegative where used. On T=0 there is only the initial bound. Zero trajectories and zero weights satisfy all assumptions. Derivative assumptions are genuine within-derivatives, and there are no project bundles, fake compact support conditions, duality claims or L¹ weak-compactness assumptions.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. I also inspected the project definitions used here; none assumes a fixed zero-argument proposition. This is a fidelity audit, not a fresh compilation or kernel replay. No audit/approval command was run; no other comparison was read.
