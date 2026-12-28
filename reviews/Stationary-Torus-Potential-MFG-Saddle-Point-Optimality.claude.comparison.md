# Claude audit of Stationary-Torus-Potential-MFG-Saddle-Point-Optimality

## Premises (source first)
No printed source: tag `project-lemma`; the Fidelity says GPV (2016), Ch. 1, eq. (1.3), is context only for the stationary system on the torus and does not print this primal–dual theorem, and that this is a sufficient-condition optimality argument of the project (local coupling f = F_s strictly increasing, convex differentiable H; no existence, no converse). Setting compared against standard convex duality for the stationary potential MFG -νΔu + H(x, ∇u) + λ = f(x, m), -νΔm - div(m D_pH(x, ∇u)) = 0, ∫ m = 1, m ≥ 0, on the unit torus with its Haar probability measure.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | standing | dimension of the torus |
| ν : ℝ | standing | viscosity; any sign (the ν-terms cancel), covering ν = 0 and ν > 0 |
| f F : 𝕋^d → ℝ → ℝ | standing | local coupling and its primitive |
| H : 𝕋^d → ℝ^d → ℝ, dH : 𝕋^d → ℝ^d → ℝ^d | standing | Hamiltonian and its gradient |
| m : 𝕋^d → ℝ | standing | density |
| u : SmoothPeriodic d | standing | smooth periodic value function (structure fields: toFun, smooth = C^∞, periodic = ℤ^d-periodic; a classical solution) |
| lam : ℝ | standing | the ergodic constant λ |
| hf_mono : f(x, ·) strictly increasing on [0, ∞) | standing | monotone (Lasry–Lions) local coupling, as the Fidelity names it |
| hF_deriv : F(x, ·) has right derivative f(x, s) within [0, ∞) at s ≥ 0 | standing | F is the primitive of f, the potential structure |
| hH_conv : H(x, ·) convex | standing | convex Hamiltonian |
| hH_diff : H(x, ·) has Fréchet derivative ⟨dH(x, p), ·⟩ at every p | standing | dH = D_pH |
| hm_nonneg, hm_mass : m ≥ 0 a.e., ∫ m = 1 | standing | m a probability density |
| hHJ_comp : -νΔu + H(∇u) + λ ≤ f(x, m) a.e., with equality where m > 0 | standing | the HJ equation with vacuum complementarity (the standard weak form allowing m = 0) |
| hconj_u_fin : F̃_x^*(-νΔu + H(∇u) + λ) < ⊤ a.e. | typing | makes `.toReal` of the conjugate the true value, not a junk 0 at ⊤ |
| hfp : weak Fokker–Planck ∫ (ν m Δv + ⟨-m dH(∇u), ∇v⟩) = 0 for every smooth periodic v | standing | -νΔm - div(m D_pH) = 0 in the sense of distributions on 𝕋^d |
| hm_int, hw_int, hF_int, hpersp_int, hconj_u_int | typing | integrability of m, w, F(m), Φ(m, w).toReal and F̃^*(…).toReal, so each ∫ is a genuine Bochner integral |
| primal competitor hypotheses (a.e. finiteness and integrability of F̃^*(-νΔv + H(∇v) + μ)) | typing | competitors whose primal integrand is not real-valued and integrable would have a junk value; the restriction is to the domain where J_primal is a real number |
| dual competitor hypotheses (m' ≥ 0, ∫ m' = 1, Φ(m', w') < ⊤ a.e., weak FP against u, integrability of m', w', F(m'), Φ(m', w')) | standing | admissible density–flux pairs; the FP identity is only required against u, which makes the dual statement stronger, not weaker (the Fidelity says so) |

## Definitions used
`conjugate f p = ⨆ x, p x - f x` (EReal); `halfLineExtend F m = F m` for m ≥ 0 and ⊤ otherwise, so F̃^*(a) = sup_{s ≥ 0} (a s - F(s)); `hamiltonianLagrangian H v = sup_p (⟨v, p⟩ - H p)`; `perspective L m w = m L(-w/m)` for m > 0, 0 at (0, 0), ⊤ otherwise; `smoothTorusGrad`, `smoothTorusLaplacian`: classical gradient and Laplacian of the smooth periodic lift (genuine, since u is C^∞); `torusMeasure d`: product of Haar probability measures.

## Proof sketch (project lemma)
Write a(x) = -νΔu + H(∇u) + λ and w = -m dH(∇u). Pointwise Fenchel–Young: Φ_x(m', w') ≥ -⟨w', p⟩ - m' H(p) for every p (m' ≥ 0), with equality at (m, w), p = ∇u, since H is convex and differentiable; F(m') + F̃^*(b) ≥ b m' for m' ≥ 0, with equality at (m, a) by complementarity (where m > 0, a = f(m) = F'(m); where m = 0, a ≤ f(0) and strict monotonicity give F̃^*(a) = -F(0)). Weak duality: for any (v, μ) and admissible (m', w') with the FP identity against v, adding these with p = ∇v, b = -νΔv + H(∇v) + μ and integrating gives J_primal(v, μ) + J_dual(m', w') ≥ -∫ (ν m' Δv + ⟨w', ∇v⟩) + μ(∫ m' - 1) = 0. Zero gap at (u, λ, m, w): all inequalities are equalities and the FP identity with v = u closes it. Primal optimality uses weak duality with (m, w), whose FP identity holds for every v; dual optimality uses weak duality with (u, λ), needing the competitors' FP identity only against u. So all three conclusions are true.

## Note against Lean (and challenge)
Lean `MFG.Potential.torus_stationary_potential_mfg_saddle_point`: the three conjuncts are the note's zero duality gap, primal optimality and dual optimality, with the hypotheses as listed; J_primal and J_dual are written out inline as in the note. The challenge `Challenges.MFG.Potential.ClassicalOptimality`, importing Mathlib and `Spec/`, `Interface/` modules only, states it verbatim.

## Junk values and vacuity
Every integral has an explicit integrability hypothesis; `.toReal` of EReal is guarded by a.e. finiteness (for Φ(m, w) finiteness is automatic from the Fenchel equality). Derivatives are `HasDerivWithinAt`/`HasFDerivAt` and classical derivatives of a C^∞ function. No division. Witness (from the note, checked): d = 1, ν = 1 or 0, f(x, s) = s, F(x, s) = s²/2, H = |p|²/2, dH = p, u ≡ 0, λ = 1, m ≡ 1: HJ gives 0 + 0 + 1 = 1 = f(1); F̃^*(1) = sup_{s≥0}(s - s²/2) = 1/2 finite; FP holds since w = 0 and ∫ Δv = 0; all integrands are constant. So the hypotheses are satisfiable and the conclusions not vacuous.

## Remark (not affecting the verdict)
The Fidelity's "Blocking note" (not in a challenge file) is out of date. The challenge docstring's "Sources: GPV §1.2.4 … §4.3.2" differs from the note, which says those section numbers do not exist in the book; the note's reading is the checked one.

Verdict: PASS
