# Fidelity comparison for Uniform-Estimates-Split-Constant

## Premises reconstructed from the source

I used `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`.
The source copy in the main checkout has SHA-256
`681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`,
matching `paper_registry/FerreiraGomesUcer2025.toml:14–15`.
The note's key `ferreiraSolvingMeanFieldGames2025` matches that registry and
`bibliography/mfgv10_nn.bib:6971–6982`, which records publication in 2026.

Lines 327–329, 365–381, 417–430 and 477–493 fix the flat torus, its Sobolev
gradient, Euclidean momenta, exponents $α>1$, $β>0$, $b=β+1$,
$q=b/(b-1)$, $g=αq$, and $V∈L^q$. The measurable Hamiltonian and its momentum
gradient are continuous in momentum and strictly positive mass for almost every
position. For almost every position the pair $(-H,mD_pH)$ is monotone in
$(m,p)$ on that domain. For some $C>0$ and a continuous majorant $f$, almost
everywhere in position and for every momentum and positive mass,
$H(x,0,m)≤C-m^β/C$, $|D_pH|≤f(p,m)$ and
$H(x,p,m)≥|p|^α/C-C(m^β+1)$. Constants may increase and depend on the data.

Lines 1780–1789 and 1821–1875 give, for every $0<ε≤1$, an infimal convolution
$H^ε$ with extensions of its value and mass-weighted flux to zero mass.
Its upper growth and gradient constants may depend on $ε$. Its lower bound
and $D_pH^ε·p-H^ε≥m^β/C-C$ have a common data constant independent of $ε$.
Take any regularized solution $m≥0$ in $L^b$, $u∈W^{1,g}$ from the variational
inequality against all admissible pairs. Then $u+H^ε(x,Du,m)-V≤0$ almost
everywhere, with equality on $m>0$, and the transport equation with both
$ε$-weighted power terms holds against every $W^{1,g}$ test.

Lines 1881–1895 assert a single positive data bound on
$‖m‖_b^b+‖u‖_{W^{1,g}}^g$ across these solutions and all such $ε$.
The proof invokes lines 1190–1270. Testing transport by $u$ and using
complementarity gives a lower bound on the mean of $u$. Integrated
Hamilton–Jacobi and Young give an upper bound, hence a mass moment bound.
Poincaré–Wirtinger and the pointwise gradient estimate raised to $q$ close
the argument because $q<g$. Only the lower estimates need uniform constants.

## Scope and declarations

I compared `vault/MFG/Weak/Uniform-Estimates-Split-Constant.md` with
`MFG.Weak.PowerGrowth.uniform_estimates_split` in
`lean/MFG/Weak/PowerGrowthAprioriSplit.lean:412–428`. There is no separate
challenge for this library theorem. I unfolded the hypotheses in
`lean/MFG/Spec/Systems/PowerGrowth.lean:42–134`, the spaces and representatives
in `lean/MFG/Spec/Weak/PowerGrowthSpace.lean:42–70` and the operator and
bounds in `lean/MFG/Spec/Weak/PowerGrowthOperator.lean:40–82`.

The paper states the estimate for its particular family. The note identifies
that scope and makes the generalization explicit. Apply the simple growth
assumption at lines 457–466 to the **regularized** Hamiltonian, using lines
1781–1788, 1815–1821 and the monotonicity lemma. In particular, putting $p=0$
in the upper estimate removes the term with $C_ε$. One may enlarge the
constant for the three simple growth bounds while retaining a common smaller
constant for the two quantitative bounds. No simple growth is required of
the original weak-growth Hamiltonian. The note allows all Hamiltonians with
these properties and all $ε≥0$ in the operator. It also makes uniformity
over a ball of potentials explicit and adds a product-norm bound.

This is the printed estimate in a broader concrete setting under
`plan.md` §14. Its use is visible in
`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/WeakGrowth/Limit.lean:145–161`:
the witness is fixed before the sequence index, then the regularized data
supply the two bounds and the three positivity proofs at each index. The
statement about blow-up in the motivation concerns the available estimate
from lines 1804–1809, which includes $1/ε$. No divergence of the optimal
constant for each Hamiltonian is needed or asserted as a premise.

## Binders and hypotheses

Below, (A2) means the three simple bounds at lines 457–466. The variable
`hb` names the anonymous coercivity premise. The two appearances of the
Sobolev graph have identical tests. The rows for its fields cover both.

| Binder or hypothesis | Classification |
| --- | --- |
| `d : ℕ`, torus dimension | standing |
| Inclusion of the one-point case d = 0 | ruled (plan.md section 14) |
| `c : ℝ`, common lower and zero-momentum constant | source |
| `α : ℝ`, momentum exponent | source |
| `β : ℝ`, density exponent | source |
| `R : ℝ`, radius for the potential | ruled (plan.md section 14) |
| `hc : 0 < c` | source |
| `hα : 1 < α` | source |
| `hβ : 0 < β` | source |
| `hR : 0 ≤ R` | ruled (plan.md section 14) |
| `∃ C₀ : ℝ`, common to all data below | ruled (plan.md section 14) |
| `0 < C₀` | source |
| `H`, any Hamiltonian satisfying the following hypotheses | ruled (plan.md section 14) |
| `DpH`, supplied momentum gradient of this Hamiltonian | standing |
| Total coordinate representatives on real masses, unused values at nonpositive mass | typing |
| `hmon : HypothesisMonotone H DpH` | source |
| `hmon.toRegularityH`, standing (H1) | standing |
| `periodic_H`, all momenta, positive masses, integer shifts and positions | standing |
| `periodic_H`, momentum `p` | standing |
| `periodic_H`, mass `m` | standing |
| `periodic_H`, `0 < m` | standing |
| `periodic_H`, position argument `x` of the lift | standing |
| `periodic_H`, shift `k : Fin d → ℤ` | standing |
| `periodic_H`, every position `x` in the shift identity | standing |
| `measurable_H`, joint Borel measurability on positive masses | ruled (docs/SPEC_CHANGES.md, 2 November 2026) |
| `measurable_H`, product argument `xpm` | typing |
| `measurable_H`, position `x` in the product | standing |
| `measurable_H`, momentum `p` | standing |
| `measurable_H`, mass `m` | standing |
| `measurable_H`, positive subtype condition `0 < m` | standing |
| `continuous_H_pm`, joint continuity for a.e. position on positive masses | standing |
| `continuous_H_pm`, a.e. position `x` for cube measure | standing |
| `continuous_H_pm`, pair argument `(p,m)` | typing |
| `continuous_H_pm`, momentum `p` | standing |
| `continuous_H_pm`, mass `m` | standing |
| `continuous_H_pm`, domain variable `pm` | typing |
| `continuous_H_pm`, domain condition `0 < pm.2` | standing |
| `hasFDerivAt_H_p`, a.e. position, every momentum and positive mass, derivative given by dotting with `DpH` | standing |
| `hasFDerivAt_H_p`, a.e. position `x` for cube measure | standing |
| `hasFDerivAt_H_p`, momentum `p` | standing |
| `hasFDerivAt_H_p`, mass `m` | standing |
| `hasFDerivAt_H_p`, `0 < m` | standing |
| `hasFDerivAt_H_p`, varying momentum `q` | typing |
| `hasFDerivAt_H_p`, direction tested by `dotFunctional` | typing |
| `hasFDerivAt_H_p`, summation coordinate `i : Fin d` | typing |
| `continuous_DpH_pm`, joint continuity for a.e. position on positive masses | standing |
| `continuous_DpH_pm`, a.e. position `x` for cube measure | standing |
| `continuous_DpH_pm`, pair argument `(p,m)` | typing |
| `continuous_DpH_pm`, momentum `p` | standing |
| `continuous_DpH_pm`, mass `m` | standing |
| `continuous_DpH_pm`, domain variable `pm` | typing |
| `continuous_DpH_pm`, domain condition `0 < pm.2` | standing |
| `hmon.monotone`, a.e. position and every pair of momenta and positive masses, (A1) | source |
| `hmon.monotone`, a.e. position `x` for cube measure | source |
| `hmon.monotone`, first momentum `p₁` | source |
| `hmon.monotone`, first mass `m₁` | source |
| `hmon.monotone`, second momentum `p₂` | source |
| `hmon.monotone`, second mass `m₂` | source |
| `hmon.monotone`, `0 < m₁` | source |
| `hmon.monotone`, `0 < m₂` | source |
| `hpow : HypothesisPowerGrowth H DpH`, (A2) for the Hamiltonian in the operator | source |
| `hpow.C`, growth constant chosen after the witness | source |
| `hpow.α`, momentum exponent | source |
| `hpow.β`, density exponent | source |
| `hpow.hC`, positive growth constant | source |
| `hpow.hα`, momentum exponent greater than one | source |
| `hpow.hβ`, positive density exponent | source |
| `hpow.H_zero_momentum_upper`, a.e. position, every positive mass, (A2) first bound | source |
| `hpow.H_zero_momentum_upper`, a.e. position `x` for cube measure | source |
| `hpow.H_zero_momentum_upper`, mass `m` | source |
| `hpow.H_zero_momentum_upper`, `0 < m` | source |
| `hpow.DpH_upper`, a.e. position, all momenta and positive masses, (A2) derivative bound | source |
| `hpow.DpH_upper`, a.e. position `x` for cube measure | source |
| `hpow.DpH_upper`, momentum `p` | source |
| `hpow.DpH_upper`, mass `m` | source |
| `hpow.DpH_upper`, `0 < m` | source |
| `hpow.H_lower`, a.e. position, all momenta and positive masses, (A2) lower bound | source |
| `hpow.H_lower`, a.e. position `x` for cube measure | source |
| `hpow.H_lower`, momentum `p` | source |
| `hpow.H_lower`, mass `m` | source |
| `hpow.H_lower`, `0 < m` | source |
| Sup norms in the growth hypotheses, allowing dimension-dependent constants | ruled (docs/SPEC_CHANGES.md, 4 November 2026) |
| `hpow.α = α` | source |
| `hpow.β = β` | source |
| `hb : CoercivityBounds H c α β`, the two uniform bounds isolated from (A2) | source |
| `hb.H_zero_momentum_upper`, a.e. position, every positive mass, upper bound at zero with c | source |
| `hb.H_zero_momentum_upper`, a.e. position `x` for cube measure | source |
| `hb.H_zero_momentum_upper`, mass `m` | source |
| `hb.H_zero_momentum_upper`, `0 < m` | source |
| `hb.H_lower`, a.e. position, all momenta and positive masses, lower bound with c | source |
| `hb.H_lower`, a.e. position `x` for cube measure | source |
| `hb.H_lower`, momentum `p` | source |
| `hb.H_lower`, mass `m` | source |
| `hb.H_lower`, `0 < m` | source |
| `hb.hc : 0 < c` | source |
| `hb.hα : 1 < α` | source |
| `hb.hβ : 0 < β` | source |
| `V : Field d`, potential represented on the cube | source |
| `hV : MemLpPer … V`, measurable a.e. with finite q-norm | source |
| `lpNorm V … (cubeMeasure d) ≤ R` | ruled (plan.md section 14) |
| `ε : ℝ`, coefficient of the value regularizer | source |
| `0 ≤ ε`, including zero and values above one | ruled (plan.md section 14) |
| `w : X hpow`, pair at which the operator is evaluated | source |
| `w.1`, density in $L^b$ | source |
| `w.2`, function and weak coordinate gradients in $L^g$ | source |
| `w.2`, value class in $L^g$ | source |
| `w.2`, weak gradient classes in $L^g$ | source |
| `w.2`, weak-gradient graph membership | source |
| `w ∈ K hpow`, density nonnegative a.e. | source |
| `w ∈ K hpow`, a.e. position on the torus | source |
| `w ∈ K hpow`, nonnegativity of the density representative | source |
| Variational inequality at `w` for every admissible test | source |
| `v : X hpow`, competitor | source |
| `v.1`, test density in $L^b$ | source |
| `v.2`, test function and weak coordinate gradients in $L^g$ | source |
| `v.2`, value class in $L^g$ | source |
| `v.2`, weak gradient classes in $L^g$ | source |
| `v.2`, weak-gradient graph membership | source |
| `v ∈ K hpow`, test density nonnegative a.e. | source |
| `v ∈ K hpow`, a.e. position on the torus | source |
| `v ∈ K hpow`, nonnegativity of the test density representative | source |
| `0 ≤ regularizedOperator hmon hpow hV ε w (v - w)` | source |
| `densityExponentFact`, derived from `hpow.hβ` | typing |
| `gradientExponentFact`, derived from `hpow.hα` and `hpow.hβ` | typing |
| Weak-gradient graph, each coordinate `i : Fin d` | standing |
| Each `φ : SmoothPeriodic d` in the weak tests | standing |
| `φ.toFun`, scalar Euclidean test | standing |
| `φ.smooth`, globally smooth | standing |
| `φ.periodic`, invariant under every integer shift | standing |
| `φ.periodic`, lattice shift `k : Fin d → ℤ` | standing |
| `φ.periodic`, Euclidean position `x` | standing |
| Graph identity integrating each weak partial against the test and the function against its partial | standing |
| Energy bound with exponents $b,g$ | source |
| Additional maximum product-norm bound by the same witness | ruled (plan.md section 14) |

## Independent check of the generalization

Use $M=‖m‖_b$, $U=‖u‖_g$ and $G=\max_i‖∂_i u‖_g$, taking $G=0$
for the empty family. Put $B=A+εJ$. Tests $0$ and $2w$ give $B(w)w=0$.
The displayed pairing in the note cancels the two $mu$ terms. The regularizer
contributes $ε\int (|u|^g+|Du|_2^g)≥0$. At fixed positive mass, (A1) implies
convexity in momentum by monotonicity of the gradient. The supporting plane
at $p$ evaluated at zero gives
$F·p-mH≥-mH(x,0,m)≥m^b/c-cm$, also valid at zero mass. Hölder therefore gives
$$
M^b/c-(c+R)M ≤ \int u .
$$
Testing with $w+(η,0)$ for all nonnegative densities $η$ gives
$u+H^{\mathrm{fin}}≤V$ a.e., since $J$ kills such directions. The lower
bound implies $\int u≤R+c(M^β+1)$. Both inequalities bound $M$ and the
absolute mean since $b>\max(1,β)$. The same pointwise inequality gives
$$
G^α ≤ c\{c(M^β+1)+U+R\}
$$
by taking the $L^q$ norm for each coordinate, using $βq=b$, $αq=g$ and
probability volume. Poincaré–Wirtinger bounds $U$ by the absolute mean plus
a multiple of $G$ depending on $d,g$. Since $α>1$, this bounds $G$, then $U$.
For $d=0$ the torus is one point and $U$ is the absolute mean. Increasing
the positive bound covers both $M^b+\max(U,G)^g$ and $\max(M,U,G)$.

The argument uses the sign of $ε$ alone and works at $R=0$. It fixes
$C₀$ from $d,c,α,β,R$ alone, exactly as quantified before `H`, `DpH`,
`hmon`, `hpow` (including its constant), `V`, $ε$ and `w`. In particular
one cannot choose a different witness after seeing a solution or a derivative
bound. Substitution of the paper's family recovers its full energy estimate.
There is no existence claim here. The exponent restrictions come from the
growth hypothesis. At $β=0$ the formula for $q$ breaks down, and at $α=1$
the absorption argument loses its strict power gap. No admissible endpoint
of the source has been discarded.

## Meaning, well-definedness and attempts to break the estimate

- **Norms and representatives.** The product and weak-gradient graph use
  maximum norms, as explained by the linked regularizer note. A vector's
  Euclidean length lies between its sup norm and $\sqrt d$ times that norm
  for $d≥1$. Thus the growth bounds translate after enlargement of constants,
  and the usual Sobolev norm is equivalent to the displayed graph norm.
  `MemLpPer` just checks the cube. The quotient sends cube measure to normalized
  torus measure. Modifying any representative on a null set or switching the
  half-open cell convention leaves the pairings unchanged. The potential
  needs no condition on its off-cell values.
- **Pairing and choices.** In `lean/MFG/Weak/PowerGrowthPairing.lean:70–126`,
  each summand is integrable and `exists_operator_functional` specifies its
  sum on every test. Extensionality removes the choice of functional.
  The zero branch off the cone cannot be used because the operator is
  evaluated at `w ∈ K`, even when the direction $v-w$ lies outside the cone.
  The signs are $-u-H+V$, positive flux pairing, and $(m-1)v$.
  `lean/AnalysisBase/Spec/Sobolev/TorusRegularizerIso.lean:93–106` uses
  Euclidean gradient length in the flux. Its composition with the second
  projection has precisely the stated zero density action. For $1<g<2$
  the vector power map at zero is the continuous extension by zero,
  justified by its magnitude $|z|^{g-1}$. Both regularizing fluxes are
  in the conjugate space.
- **Junk values.** The five fields logged in `docs/SPEC_CHANGES.md`
  under 15 December 2026 include all three strict inequalities. The former
  $c=0$ example cannot pass either `hc` or `hb.hc`. Also $C,β,α>0$, every
  norm used is finite and the exponents are genuine real powers. At zero
  density, (A1) gives monotonicity in mass. At fixed momentum the upper
  bound at zero momentum and the gradient bound along the momentum segment
  bound $H$ above for $0<m≤1$. Thus its nonempty positive-mass range has
  finite supremum a.e., equal to the right limit. The gradient bound also
  forces $mD_pH→0$. The a.e. quantifiers precede all momentum and mass
  tests, so these facts apply at varying solution values. `HasFDerivAt`
  certifies the derivative, and the weak graph only differentiates smooth
  tests classically. There is no reliance on a fallback derivative or integral.
- **Nonvacuity.** In dimension one take $α=2$, $β=1$, $c=1$, $C=2$,
  $H=p^2+1-m$, $D_pH=2p$, $V=0$, $R=0$. The monotonicity expression equals
  $(m_1-m_2)^2+(m_1+m_2)(p_1-p_2)^2$. The bounds hold directly, with
  equality at zero momentum for the split upper bound. At $(m,u)=(1,0)$
  every coefficient and both regularizing terms vanish for every $ε≥0$,
  while the energy is one. This also tests the difference between the
  two constants.
- **Other traps and readability.** All vector spaces of momenta are finite
  dimensional. The proof uses periodic tests, no compact-support assertion
  on a restricted measure, no identification of the full dual of $L^∞$,
  and no weak compactness from mere $L^1$ boundedness. The hypotheses have
  the standard PDE interpretation in the note. The Lean proof specializes
  the result for general regularizers using both required properties of
  this particular one. No extra regularizer assumptions remain in the target.
- **Mechanical check.** The shared `mfg.py coherence` check used a current
  export. It produced no warnings for this statement, including no fixed
  proposition hidden in its dependencies. It exited 1 solely because
  `docs/ledger.csv` was out of date. The project-wide count of 368 upstream
  declarations without notes was informational.

Verdict: PASS
