# Fidelity comparison: Ergodic-LQG-MFG-Isotropic-Exists

Auditor: codex.

Source premises reconstructed before opening the Lean or challenge

Local sources: literature/papers/Bardi2012/Bardi2012.pdf, printed pp. 11–12, (27)–(32), Theorem 4.1 and Remark 4.2; literature/papers/BardiPriuli2014/arXiv-1401.1421.pdf, printed pp. 20–21, (44)–(53), Theorem 3(i). Bibliography keys MR2928378 and BP identify these papers. Bardi fixes positive diffusion and control cost, scalar linear drift, reference positions and quadratic interaction coefficients. The limiting scalar PDE has a normalized positive Gaussian density and a quadratic value function normalized by its minimum after subtracting the drift quadratic. Under 2q+RA²>0 and 2q+RA²≠−β, exactly one quadratic-Gaussian solution exists with the displayed variance, mean and cost. If β=−2q−RA², a Gaussian solution exists for every mean precisely when 2qh=−βr; otherwise none exists. Uniqueness among all solutions additionally needs monotonicity.

Bardi–Priuli fix a positive integer dimension, positive definite symmetric diffusion ν, control cost R and Q-hat, matrix drift A, reference vectors H and Delta, and interaction matrices. Their quantifiers range over quadratic value functions and nondegenerate normalized Gaussian densities. Existence is equivalent to (E-infinity): the positive Riccati solution also solves the Sylvester equation and rank(B-infinity)=rank([B-infinity,P-infinity]). Uniqueness in this ansatz is equivalent to invertibility of B-infinity. The mean solves (49), the covariance is the inverse of Sigma, and lambda follows from the constant coefficient equation (50). Additive constants in the value function are normalized. No claim here concerns arbitrary non-Gaussian equilibria without additional hypotheses.


## Binder and hypothesis classification

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| hd : 0<d | standing |
| ν : ℝ | source |
| hν : 0<ν | source |
| q : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| κ : ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| x₀ : EuclideanSpace ℝ (Fin d) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hqκ : 0<q+κ | source |
| let p=√(q+κ) | source |
| let lam=ν*d*p | source |
| let μ: isotropic Gaussian normalization | ruled (plan.md section 7, Restricted statements and project lemmas) |
| let u: quadratic centered at x₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| let m: Gaussian centered at x₀ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| x: every Euclidean point in positivity and both PDEs | source |
| x: integration variable in mass and first moment | typing |
| y: integration variable in coupling first moment | typing |

Verdict: PASS

The explicit formula and every conclusion at `lean/MFG/LinearQuadratic/StationaryIsotropic.lean:524` match the challenge and the mathematical Statement. In particular both integrability conclusions are present, the density mass is one, the vector first moment is x₀, and both PDEs hold at every point. This is an actual equilibrium existence result for the disclosed isotropic specialization, not only an algebraic parameter identity. The source's uniqueness part is not claimed; q=0 is allowed and correctly gives an equilibrium despite nonuniqueness.

Independent proof sketch: set p=√(q+κ)>0. The normalized Gaussian has mass one and mean x₀ and is smooth and positive. Its zero flux ν∇m+m∇u=0 gives the stationary forward equation. The backward left side is −νpd+p²‖x−x₀‖²/2+νdp, while the right side is (q+κ)‖x−x₀‖²/2; they agree. Smoothness and Gaussian moments justify all operations. The source rank condition holds under the specialized coefficients, as checked below.

Constants and witnesses: there are no unconstrained existential witnesses. p depends only on q+κ, λ on ν,d,p, the normalization on ν,d,p, and the functions additionally on x₀. These are exactly the source's specialized formulas, with value function normalized by its minimum. Nonvacuity: d=1,ν=1,q=1,κ=0 and x₀=0. Dimension zero would also satisfy this existence formula, but the Statement and Fidelity explicitly retain the positive-dimensional source convention and explain that boundary; it is not an undisclosed omitted endpoint. No positivity of q or κ individually is required, consistently with the source condition on Q-hat.

## Source dictionary and definitions

The restriction to an isotropic model is explicit in the Statement/Fidelity. I independently expand the source cost with R=I, A=0, diffusion νI, H=Delta=x₀, Q-hat=(q+κ)I/2, B-hat=−κI, C-hat=0, D-hat=κI/2. With z=x−x₀ and a=mean−x₀, the cost is (q+κ)‖z‖²/2−κ〈z,a〉+κ‖a‖²/2, exactly q‖x−x₀‖²/2+κ‖x−mean‖²/2. The precision matrix is Sigma=(p/ν)I. Riccati becomes p²=q+κ, Sylvester is 0=0, B-infinity=qI/2 and P-infinity=−qx₀/2. The augmented rank condition always holds here, including q=0 (both matrices have rank zero then). Thus existence allows q=0; invertibility and uniqueness of the mean require q≠0. This fills the rank check the note leaves un-derived. Bardi's scalar formulas give the same result with q_B=(q+κ)/2, β=−κ, h=r=x₀, γ=κ/2, η=0, R=1, A=0. Remark 4.2 includes the q=0 continuum. Bardi–Priuli's Remark 6.4 was checked at printed p.28 as additional context.

Definition body: PASS for the explicitly specified quadratic and Gaussian; the precision/covariance distinction and exponent factor 1/2 are correct. Carrier/type: PASS, the Euclidean inner-product norm on Fin d and standard Lebesgue volume. Representative independence: PASS, these are pointwise functions, not equivalence classes. Characterization: PASS for the stated ansatz; no claim that arbitrary equilibria must have this form. Arbitrary choice: PASS, the positive square root is fixed, the Gaussian factor is positive, and no Classical.choose determines the physical parameters. `gradient`, trace of the derivative of the gradient, and trace of the derivative of the vector field are the classical gradient, Laplacian and divergence here because the functions are smooth.

For ν,p>0 the density has covariance (ν/p)I, mass one, integrable first moment, and mean c. Gaussian decay controls the norm of the vector first-moment integrand, so finite-dimensional Bochner integration is legitimate. Moreover ν∇m+m∇u=0 pointwise; taking divergence proves the forward equation. These facts hold before imposing the backward equation. Neither a default-zero Bochner integral nor a default-zero fderiv is being used. The base of the real power is strictly positive and all denominators are nonzero. The compact-support, L-infinity duality and weak-L1-compactness traps are not involved.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. No closure or argument-free Prop warning was emitted for this statement. The command exited 1 for stale built book and status editions; five warnings concerned unrelated paper tasks, and 422 upstream declarations without notes were reported in aggregate. None is an extra hypothesis here. No generated output was rewritten. This is a fidelity review, not a new compilation or kernel replay. No other comparison or seeded expected verdict was read.
