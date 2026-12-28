# Fidelity comparison: Ergodic-LQG-MFG-Equilibrium-Iff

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
| p : ℝ | source |
| hp : 0<p | source |
| c : EuclideanSpace ℝ (Fin d) | source |
| lam : ℝ | source |
| let μ: fixed isotropic Gaussian normalization | ruled (plan.md section 7, Restricted statements and project lemmas) |
| let u: centered quadratic potential with minimum zero | ruled (plan.md section 7, Restricted statements and project lemmas) |
| let m: normalized isotropic Gaussian | ruled (plan.md section 7, Restricted statements and project lemmas) |
| x: every Euclidean point in the backward equation | source |
| y: dummy variable in the Lebesgue first moment | typing |

Verdict: PASS

The actual signature at `lean/MFG/LinearQuadratic/StationaryIsotropic.lean:648` agrees with its challenge and the note's Statement. The left side asks only for the Hamilton–Jacobi equation, but the ansatz already satisfies the forward equation, positivity and normalization. Consequently this is not a weakened equilibrium criterion. Its scope is the isotropic centered quadratic-Gaussian family with arbitrary center c; it does not claim uniqueness among all solutions. The q=0 endpoint is included, and q+κ≤0 is ruled out by the equivalence rather than hidden in a hypothesis.

Independent proof sketch: substitute ∇u=p(x−c), Δu=pd and mean(m)=c, and write y=x−c. The equation becomes

    λ−νdp + (p²−q−κ)‖y‖²/2 = 〈y,q(c−x₀)〉 + q‖c−x₀‖²/2.

Comparing y and −y forces q(c−x₀)=0. This makes the last constant zero, so y=0 gives λ=νdp. A unit vector, available because d>0, forces p²=q+κ. Since p>0 this is equivalent to q+κ>0 and p=√(q+κ). Conversely these identities make every coefficient agree. This also verifies the extension of the characterization to inputs outside the positive-definite source regime: they cannot satisfy the equation.

Quantifiers and dependence: d,ν,q,κ,x₀,p,c,λ are fixed arbitrary input parameters. The equivalence determines p and λ, and determines c only when q≠0. It never selects a mean independently of the parameters. For q=0,κ>0 every c is allowed. Nonvacuity: d=1,ν=1,q=1,κ=0,c=x₀=0,p=1,λ=1. Boundary check: if d=0 were admitted, all norms vanish and λ=0 solves the equation for arbitrary positive p; the claimed determination of p would fail. Thus hd is essential here.

## Source dictionary and definitions

The restriction to an isotropic model is explicit in the Statement/Fidelity. I independently expand the source cost with R=I, A=0, diffusion νI, H=Delta=x₀, Q-hat=(q+κ)I/2, B-hat=−κI, C-hat=0, D-hat=κI/2. With z=x−x₀ and a=mean−x₀, the cost is (q+κ)‖z‖²/2−κ〈z,a〉+κ‖a‖²/2, exactly q‖x−x₀‖²/2+κ‖x−mean‖²/2. The precision matrix is Sigma=(p/ν)I. Riccati becomes p²=q+κ, Sylvester is 0=0, B-infinity=qI/2 and P-infinity=−qx₀/2. The augmented rank condition always holds here, including q=0 (both matrices have rank zero then). Thus existence allows q=0; invertibility and uniqueness of the mean require q≠0. This fills the rank check the note leaves un-derived. Bardi's scalar formulas give the same result with q_B=(q+κ)/2, β=−κ, h=r=x₀, γ=κ/2, η=0, R=1, A=0. Remark 4.2 includes the q=0 continuum. Bardi–Priuli's Remark 6.4 was checked at printed p.28 as additional context.

Definition body: PASS for the explicitly specified quadratic and Gaussian; the precision/covariance distinction and exponent factor 1/2 are correct. Carrier/type: PASS, the Euclidean inner-product norm on Fin d and standard Lebesgue volume. Representative independence: PASS, these are pointwise functions, not equivalence classes. Characterization: PASS for the stated ansatz; no claim that arbitrary equilibria must have this form. Arbitrary choice: PASS, the positive square root is fixed, the Gaussian factor is positive, and no Classical.choose determines the physical parameters. `gradient`, trace of the derivative of the gradient, and trace of the derivative of the vector field are the classical gradient, Laplacian and divergence here because the functions are smooth.

For ν,p>0 the density has covariance (ν/p)I, mass one, integrable first moment, and mean c. Gaussian decay controls the norm of the vector first-moment integrand, so finite-dimensional Bochner integration is legitimate. Moreover ν∇m+m∇u=0 pointwise; taking divergence proves the forward equation. These facts hold before imposing the backward equation. Neither a default-zero Bochner integral nor a default-zero fderiv is being used. The base of the real power is strictly positive and all denominators are nonzero. The compact-support, L-infinity duality and weak-L1-compactness traps are not involved.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. No closure or argument-free Prop warning was emitted for this statement. The command exited 1 for stale built book and status editions; five warnings concerned unrelated paper tasks, and 422 upstream declarations without notes were reported in aggregate. None is an extra hypothesis here. No generated output was rewritten. This is a fidelity review, not a new compilation or kernel replay. No other comparison or seeded expected verdict was read.
