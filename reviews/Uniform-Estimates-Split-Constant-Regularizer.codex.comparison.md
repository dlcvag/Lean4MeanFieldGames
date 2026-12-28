# Uniform estimates with a separate coercivity constant and an arbitrary regularizer

Audited by Codex (OpenAI) on 15 December 2026.

## Premises reconstructed from the paper

I read `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` before the note or Lean. Lines 327–329, 367–381, 417–430 and 477–493 fix a torus of dimension $d$, Euclidean momenta, Sobolev gradients, a measurable Hamiltonian $H(x,p,m)$ for $m>0$ and a potential $V$. For almost every $x$, both $H$ and its momentum gradient are continuous in $(p,m)$ and $(-H,mD_pH)$ is monotone in $(m,p)$ for every pair of positive densities and momenta. Some $C>0$, $\alpha>1$, $\beta>0$ and continuous majorant $f(p,m)$ work for almost every $x$ and all momenta $p$ and densities $m>0$. The bounds are
$$
H(x,0,m)\le C-m^\beta/C,\qquad
|D_pH|\le f(p,m),\qquad H\ge |p|^\alpha/C-C(m^\beta+1).
$$
Write $b=1+\beta$, $b'=b/\beta$, $g=\alpha b'$. Require $V\in L^{b'}$.

Lines 1622–1628, 1781–1789 and 1820–1844 use the infimum over $q$ of $H(x,p-q,m)+(|q|+|q|^\alpha)/\varepsilon$ and extend the regularized Hamiltonian and weighted flux to vacuum. For every $0<\varepsilon\le1$, take a nonnegative density $m\in L^b$ and $u\in W^{1,g}$ solving the regularized variational inequality against **all** competitors in that cone and space. Lines 1858–1875 yield $u+H^\varepsilon\le V$ almost everywhere, equality where $m>0$, and the transport identity against every Sobolev test, including the two $\varepsilon$-weighted power terms. The upper and derivative bounds can deteriorate with $\varepsilon$. The lower bounds on $H^\varepsilon$ and $D_pH^\varepsilon\cdot p-H^\varepsilon$ use common data only.

Lines 1881–1895 and 369–371 give one positive data constant bounding $\|m\|_b^b+\|u\|_{W^{1,g}}^g$ independently of $\varepsilon$ and the solution. The proof refers back to lines 1190–1270. Testing transport by $u$ and subtracting the density-weighted equality leaves nonnegative power terms. Two bounds on the mean of $u$ control $\int m^b$, then Poincaré–Wirtinger and the Hamiltonian lower bound control $Du$ and $u$ because $g>b'$. The paper has a particular regularization, with no separate abstract regularizer theorem here.

## Source verification

The note's key `ferreiraSolvingMeanFieldGames2025` matches `bibliography/mfgv10_nn.bib:6971–6982` and `paper_registry/FerreiraGomesUcer2025.toml:1–15`. The revised TeX at lines 174–189 gives the same title, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces*, and authors Rita Ferreira, Diogo Gomes and Melih Üçer. The key retains 2025 while the journal issue is dated 2026. The source SHA-256 matches the registry value `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`.

## Scope of the comparison

The Statement of `vault/MFG/Weak/Uniform-Estimates-Split-Constant-Regularizer.md` matches `MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer` in `lean/MFG/Weak/PowerGrowthAprioriSplit.lean:326–341`. There is no challenge. The source prints the estimate. The note's Fidelity section distinguishes its broader hypotheses and extra product norm bound from the printed result. I apply the generalization rule in plan.md section 14 to this same estimate, retaining a concrete periodic MFG and giving an independent proof below. The note makes no claim that the paper prints the arbitrary-map formulation or that this estimate proves existence.

Here $H$ denotes the Hamiltonian **after** regularization in the application. The simple bounds at lines 457–466 follow for that Hamiltonian from lines 1781–1789 by enlarging the constant for each $\varepsilon$. Setting $p=0$ there preserves a uniform zero-momentum estimate. Requiring the three simple bounds on the original weak-growth Hamiltonian would lose cases. The note avoids this change. The parameter multiplying the regularizer may vary independently of $H$. The paper uses the same parameter in both places.

## Binders and hypotheses

I unfolded `lean/MFG/Spec/Systems/PowerGrowth.lean:42–134`, `lean/MFG/Spec/Weak/PowerGrowthSpace.lean:42–70`, `lean/MFG/Spec/Weak/PowerGrowthOperator.lean:40–82`, and the domain and Sobolev `Torus.lean` files under `lean/AnalysisBase/Spec/`. For each almost-everywhere estimate the full-measure set is fixed before quantifying the pointwise variables. In the measurability and continuity rows, the coordinates of the input are listed separately. All occurrences of $m$ in the growth and regularity fields require strict positivity.

| Binder or hypothesis | Classification | Meaning or source |
|---|---|---|
| $d$ | standing | Natural dimension, line 244. The empty gradient case is covered below. |
| $c$ | source | Common bound at lines 1782–1787, evaluated at zero momentum for the upper estimate. |
| $\alpha$ | source | Momentum exponent, lines 478–484. |
| $\beta$ | source | Density exponent, same lines. |
| $R$ | ruled (plan.md section 14) | Uniformity over a ball of potentials. |
| `hc` | source | $c>0$, data constant. |
| `hα` | source | $\alpha>1$. |
| `hβ` | source | $\beta>0$. |
| `hR` | ruled (plan.md section 14) | $R\ge0$, including the zero potential. |
| $\exists C_0$ | source | A single bound as in lines 1881–1891, with the stronger order discussed below. |
| $0<C_0$ | source | Explicit positivity, line 1891. |
| $H$ | ruled (plan.md section 14) | Any Hamiltonian satisfying the indicated estimates, including each regularization. |
| $D_pH$ | standing | Momentum gradient in coordinates, lines 367 and 381. |
| `hmon` | source | Monotonicity assumption, lines 420–430 and 1755 ff. |
| `hmon.toRegularityH` | standing | Inherited H1, line 381. |
| `periodic_H` | standing | Every momentum $p$, every $m>0$, every integer shift and every base point, giving a torus function. |
| `periodic_H` · $p$ | standing | Every momentum in $\mathbb R^d$. |
| `periodic_H` · $m$ | standing | Real density variable. |
| `periodic_H` · $0<m$ | standing | Only positive densities enter this field. |
| `periodic_H` · $k$ | standing | Every integer lattice vector. |
| `periodic_H` · $x$ | standing | Every spatial point, including the cell boundary. |
| `measurable_H` | ruled (docs/SPEC_CHANGES.md:17–19, 2 November 2026) | Joint Borel measurability on the positive-density domain. The source says measurable. The Lebesgue-measurable case is left to a corollary. |
| `measurable_H` · $x$ | standing | Spatial coordinate of the joint input. |
| `measurable_H` · $p$ | standing | Momentum coordinate of the joint input. |
| `measurable_H` · $m$ | standing | Density coordinate of the joint input. |
| `measurable_H` · $0<m$ | standing | Domain restriction in the density subtype. |
| `continuous_H_pm` | standing | Almost everywhere continuous jointly in momentum and positive density. |
| `continuous_H_pm` · $x$ | standing | Almost every spatial point on the cube. |
| `continuous_H_pm` · $p$ | standing | Momentum coordinate of the continuity domain. |
| `continuous_H_pm` · $m$ | standing | Density coordinate of the continuity domain. |
| `continuous_H_pm` · $0<m$ | standing | Open density range of joint continuity. |
| `hasFDerivAt_H_p` | standing | At every momentum and positive density the derivative applied to any increment is its dot product with $D_pH$. |
| `hasFDerivAt_H_p` · $x$ | standing | Almost every spatial point on the cube. |
| `hasFDerivAt_H_p` · $p$ | standing | Every momentum in $\mathbb R^d$. |
| `hasFDerivAt_H_p` · $m$ | standing | Real density variable. |
| `hasFDerivAt_H_p` · $0<m$ | standing | Only positive densities enter this field. |
| `hasFDerivAt_H_p` · $q$ | standing | Variable of the map differentiated at $p$. |
| `hasFDerivAt_H_p` · $h$ | standing | Arbitrary vector evaluated by the derivative functional. |
| `continuous_DpH_pm` | standing | Joint continuity of that gradient on the same domain. |
| `continuous_DpH_pm` · $x$ | standing | Almost every spatial point on the cube. |
| `continuous_DpH_pm` · $p$ | standing | Momentum coordinate of the continuity domain. |
| `continuous_DpH_pm` · $m$ | standing | Density coordinate of the continuity domain. |
| `continuous_DpH_pm` · $0<m$ | standing | Open density range of joint continuity. |
| `monotone` | source | For all $p_1,m_1,p_2,m_2$ with $m_1,m_2>0$, the increment pairing of $(-H,mD_pH)$ is nonnegative. |
| `monotone` · $x$ | source | Almost every spatial point on the cube. |
| `monotone` · $p_1$ | source | First arbitrary momentum. |
| `monotone` · $m_1$ | source | First density. |
| `monotone` · $p_2$ | source | Second arbitrary momentum. |
| `monotone` · $m_2$ | source | Second density. |
| `monotone` · $0<m_1$ | source | First density lies in the positive half-line. |
| `monotone` · $0<m_2$ | source | Second density lies in the positive half-line. |
| `hpow` | source | Simple bounds, lines 457–466, for a Hamiltonian of the kind in lines 1781–1789. |
| `hpow.C` | source | Any witness for the three estimates, allowed to depend on the regularization. |
| `hpow.α` | source | Momentum power. |
| `hpow.β` | source | Density power. |
| `hpow.hC` | source | Positive growth constant. |
| `hpow.hα` | source | Momentum power exceeds one. |
| `hpow.hβ` | source | Positive density power. |
| `hpow.H_zero_momentum_upper` | source | For every positive $m$, $H(x,0,m)\le C-m^\beta/C$. |
| `hpow.H_zero_momentum_upper` · $x$ | source | Almost every spatial point on the cube. |
| `hpow.H_zero_momentum_upper` · $m$ | source | Real density variable. |
| `hpow.H_zero_momentum_upper` · $0<m$ | source | Only positive densities enter this field. |
| `hpow.DpH_upper` | ruled (docs/SPEC_CHANGES.md:75–80, 4 November 2026, and plan.md section 14) | Every $p$ and positive $m$, gradient bound $C(\lVert p\rVert_\infty^{\alpha-1}+m^{\beta-\beta/\alpha}+1)$. |
| `hpow.DpH_upper` · $x$ | source | Almost every spatial point on the cube. |
| `hpow.DpH_upper` · $p$ | source | Every momentum in $\mathbb R^d$. |
| `hpow.DpH_upper` · $m$ | source | Real density variable. |
| `hpow.DpH_upper` · $0<m$ | source | Only positive densities enter this field. |
| `hpow.H_lower` | ruled (docs/SPEC_CHANGES.md:75–80, 4 November 2026, and plan.md section 14) | Every $p$ and positive $m$, $H\ge\lVert p\rVert_\infty^\alpha/C-C(m^\beta+1)$. |
| `hpow.H_lower` · $x$ | source | Almost every spatial point on the cube. |
| `hpow.H_lower` · $p$ | source | Every momentum in $\mathbb R^d$. |
| `hpow.H_lower` · $m$ | source | Real density variable. |
| `hpow.H_lower` · $0<m$ | source | Only positive densities enter this field. |
| `hpow.α = α` | source | Same momentum exponent throughout the family. |
| `hpow.β = β` | source | Same density exponent throughout the family. |
| `CoercivityBounds H c α β` | source | Common quantitative estimates at lines 1784 and 1786. |
| `CoercivityBounds.H_zero_momentum_upper` | source | Each positive $m$, zero-momentum inequality above with $c$. |
| `CoercivityBounds.H_zero_momentum_upper` · $x$ | source | Almost every spatial point on the cube. |
| `CoercivityBounds.H_zero_momentum_upper` · $m$ | source | Real density variable. |
| `CoercivityBounds.H_zero_momentum_upper` · $0<m$ | source | Only positive densities enter this field. |
| `CoercivityBounds.H_lower` | ruled (docs/SPEC_CHANGES.md:75–80, 4 November 2026, and plan.md section 14) | Each $p$ and positive $m$, lower inequality above with $c$. |
| `CoercivityBounds.H_lower` · $x$ | source | Almost every spatial point on the cube. |
| `CoercivityBounds.H_lower` · $p$ | source | Every momentum in $\mathbb R^d$. |
| `CoercivityBounds.H_lower` · $m$ | source | Real density variable. |
| `CoercivityBounds.H_lower` · $0<m$ | source | Only positive densities enter this field. |
| `CoercivityBounds.hc` | source | Repeats $c>0$, see docs/SPEC_CHANGES.md, 15 December 2026. |
| `CoercivityBounds.hα` | source | Repeats $\alpha>1$, same change. |
| `CoercivityBounds.hβ` | source | Repeats $\beta>0$, same change. |
| $V$ | source | Potential, line 328. Restriction to the half-open cell specifies its torus class. |
| `hV` | source | Membership in $L^{b'}$, line 328. |
| $\lVert V\rVert_{b'}\le R$ | ruled (plan.md section 14) | One bound over the whole ball. |
| $J:X\to X^*$ | ruled (plan.md section 14) | Arbitrary map with continuous linear functionals as values. |
| $\varepsilon$ | source | Real multiplier in lines 1823–1834. |
| $0\le\varepsilon$ | ruled (plan.md section 14) | Includes zero and values above one. |
| $w$ | source | Pair in $X$, lines 1839 and 1882. |
| $w\in K$ | source | Density nonnegative almost everywhere, with vacuum allowed. |
| $w.1$ | source | Density in $L^b$. |
| $w.2$ | source | Value in $W^{1,g}$, including its weak gradient. |
| $x$ in the constraint on $w$ | source | Almost every torus point, with $w.1(x)\ge0$. |
| $\eta$ | ruled (plan.md section 14) | Every signed density test in $L^b$. |
| $J(w)(\eta,0)=0$ | ruled (plan.md section 14) | Only at this solution, immediate for the paper's power terms. |
| $0\le J(w)w$ | ruled (plan.md section 14) | Only at this solution, the two power integrals in the paper. |
| $v$ | source | Every competing pair in $X$, line 1839. |
| $v\in K$ | source | Nonnegative competing density, arbitrary Sobolev value. |
| $v.1$ | source | Competing density in $L^b$. |
| $v.2$ | source | Competing value in $W^{1,g}$. |
| $x$ in the constraint on $v$ | source | Almost every torus point, with $v.1(x)\ge0$. |
| $(A+\varepsilon J)(w)(v-w)\ge0$ | source | The solution is the evaluation point, lines 1839–1844. |
| Density exponent `Fact` for $b$ | typing | Derived $1\le b$ for the normed density class. |
| Gradient exponent `Fact` for $g$ | typing | Derived $1\le g$ for the Sobolev graph. |
| Weak gradient graph index $i$ | standing | Each of the $d$ partial derivatives. |
| Graph test $\varphi$ | standing | Every smooth periodic test in the distributional derivative identity. |
| `SmoothPeriodic.toFun` | standing | Real function on Euclidean coordinate space. |
| `SmoothPeriodic.smooth` | standing | Globally smooth. |
| `SmoothPeriodic.periodic` | standing | Invariant under every integer shift, at every point. |
| `SmoothPeriodic.periodic` · $k$ | standing | Every integer lattice vector. |
| `SmoothPeriodic.periodic` · $x$ | standing | Every spatial point, including the cell boundary. |
| Functional chosen in $A(w)$ | typing | The integral determines it uniquely for $w\in K$. |
| Test $z=(\eta,v)$ in the pairing | source | Arbitrary signed test pair, lines 1823–1834. |
| $\eta$ in $z$ | source | Any signed density in $L^b$. |
| $v$ in $z$ | source | Any value test in $W^{1,g}$. |
| $x$ in the pairing | standing | Integrated over the fundamental cell with Lebesgue measure. |

## Independent argument for uniformity

Put $t=\|m\|_b$, $a=\int u$, $G=\max_i\|D_i u\|_g$, with $G=0$ for $d=0$. Testing by $v=0,2w$ makes $(A+\varepsilon J)(w)w=0$ by linearity in the test. Consequently
$$
a=\int(F\cdot Du-mH^{\rm fin}+Vm)+\varepsilon J(w)w
\ge t^b/c-(c+R)t .
$$
Indeed equal positive densities in monotonicity give convexity in momentum. The tangent inequality at $Du$ bounds the first two terms of the integrand below by $-mH(x,0,m)\ge m^b/c-cm$, also valid at vacuum as both sides vanish. Hölder controls $Vm$.

Taking $v=w+(\eta,0)$ for every nonnegative density increment gives $u+H^{\rm fin}\le V$ almost everywhere by testing indicators. In particular $a\le R+c(t^\beta+1)$. Since $b>\max(1,\beta)$ both $t$ and $|a|$ are bounded by the fixed data. The same inequality and the lower growth bound imply
$$
\|Du\|_\infty^\alpha\le c(|V|+|u|)+c^2(m^\beta+1)
$$
pointwise almost everywhere, where the left norm is in the coordinate index. Take the $L^{b'}$ norm for each partial derivative, using $\alpha b'=g$, $\beta b'=b$ and $\|u\|_{b'}\le\|u\|_g$. Poincaré–Wirtinger bounds $\|u\|_g$ by $|a|+P(d,g)G$. Thus $G^\alpha\le D(1+G)$ for fixed data $D$, bounding $G$ since $\alpha>1$. In dimension zero the value equals its mean. This gives a common positive bound $B$ for both factor norms. Taking $C_0=B+B^b+B^g$ proves both conclusions.

The conclusion quantifies $C_0$ after exactly $d,c,\alpha,\beta,R$ and their range proofs, before $H,D_pH$, either bundle, $V,J,\varepsilon,w$ and all tests. No bound on $J$ enters. In particular the statement does not assume global monotonicity, continuity or coercivity of $J$. The data dependence implies the paper's uniformity, and the extra norm estimate follows from the energy estimate by a change of constant. The concrete application is visible in `lean/MFG/Weak/PowerGrowthAprioriSplit.lean:423–428` and `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/WeakGrowth/Limit.lean:145–161`. The paper's $\varepsilon\le1$ is needed there to obtain the common growth bounds. Once supplied, only the sign of the multiplier is used.

## Interpretations and attempts to break the statement

- **Norms and spaces.** The note identifies the supremum norm on momentum. The coordinate dot product is unchanged, and $\lVert p\rVert_\infty\le |p|_2\le\sqrt d\,\lVert p\rVert_\infty$ for positive dimension. The lower bound transfers directly and any enlargement in the derivative bound is permitted. The Sobolev graph gives exactly the maximum of the value norm and the coordinate derivative norms. The product uses a maximum too. The graph tests impose the weak derivative identity on the torus. Their smoothness guards the classical derivative. No $C_c$ assumption, dual identification at infinity, vector-valued compactness or weak $L^1$ subsequence is used.
- **Representatives and choices.** The quotient pushes cube measure to probability Haar measure. Swapping the half-open cells changes only null faces. Pullbacks of equal classes coincide almost everywhere, also for the finite list of derivative coordinates. Potential values off the cube never enter. Joint measurability and the common full-measure set for the positive-density assumptions allow substitution of representatives. The operator's choice is unique by its value on each test, and the zero branch outside $K$ cannot enter the inequality.
- **Vacuum and total operations.** Equal momenta give monotonic decrease in density. For fixed $p$, the zero-momentum upper bound and integration of the derivative along the segment to $p$ bound $H(x,p,m)$ above for $0<m\le1$. Monotonicity handles larger $m$, so the nonempty real supremum is finite almost everywhere and equals the limit. The coercive lower bound passes to that limit. The weighted derivative tends to zero by the growth bound. `HasFDerivAt` rules out a spurious momentum derivative. The updated bundle and the exterior hypotheses both exclude zero or negative $c$, and $\beta>0$ keeps the conjugate exponent finite. All norm powers use positive exponents, including at zero.
- **Integrability.** The gradient growth estimate integrated along a segment and Young's inequality give an absolute Hamiltonian bound by a multiple of $1+\|Du\|^\alpha+m^\beta$. The density coefficient belongs to $L^{b'}$. The flux belongs to $L^{g'}$ since $1/b+(\alpha-1)/g=1-1/g$ and $(1+\beta-\beta/\alpha)/b=1-1/g$. Also $g>b'$, so $(m-1)v$ is integrable. This agrees with `integrable_operator_terms` and `exists_operator_functional` in `lean/MFG/Weak/PowerGrowthPairing.lean:70–122`. Neither the integral nor the potential norm can use a nonintegrable default.
- **Nonvacuity.** Take $\alpha=2$, $\beta=1$, $c=1$, $C=2$, $H=|p|_2^2+1-m$, $D_pH=2p$, $R=0$, $V=0$, $m=1$ and $u=0$. Monotonicity reduces to $(m_1-m_2)^2+(m_1+m_2)|p_1-p_2|_2^2\ge0$. Both sets of bounds hold, the pairing vanishes, and the paper's regularizer vanishes here for every multiplier. This also works with arbitrarily large $C$. For $0<c<1$ the two bounds at $p=0$ are incompatible as $m\to\infty$. That empty subfamily is harmless because this is a conditional estimate for any admissible data, with no assertion of existence for each $c$.
- **Mechanical check.** With a current export, the shared `mfg.py coherence` run exited 1 solely because `docs/ledger.csv` was out of date. It emitted no warnings for this statement, including no nullary proposition warning. Its global count of 368 upstream declarations without notes identified no additional hypothesis here. The ledger was left unchanged.

Verdict: PASS
