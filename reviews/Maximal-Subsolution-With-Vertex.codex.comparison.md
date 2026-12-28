# Fidelity comparison for the maximal subsolution with a vertex

## Source premises and quantifiers

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `literature/books/Tran2021/chapter2-HJ.tex` (1461–1495, 1525–1544, 1617–1647), starts the maximal-subsolutions section with a fixed Hamiltonian $H:\mathbb{R}^n\times\mathbb{R}^n\to\mathbb{R}$. The standing assumptions `con:H-maximal-sub-coercive` are boundedness and uniform continuity on $\mathbb{R}^n\times B(0,R)$ for each $R>0$, convexity of $H(x,\cdot)$ at each $x$, and $\lim_{|p|\to\infty}\inf_x H(x,p)=+\infty$. The later remark (1687–1695) permits level-set quasiconvexity in place of convexity with the other two conditions preserved.

The source's `eq:max sub` is $H(x,Du)=\mu$ on $\mathbb{R}^n\setminus\{0\}$ with the exact normalization $u(0)=0$. The threshold $\mu_*$ is the infimum of real levels admitting a globally Lipschitz viscosity subsolution of that normalized problem. For each fixed real $\mu\ge\mu_*$ and each $x\in\mathbb{R}^n$, the origin-based definition takes the supremum of $u(x)$ over all such subsolutions. The corollary `cor: m-mu` gives the same value as the supremum of $v(x)-v(0)$ over all globally Lipschitz global viscosity subsolutions of `eq:global sub`, which is $H(x,Dv)=\mu$ on all of $\mathbb{R}^n$. The subsequent two-point definition fixes the same levels and, for every $x,y\in\mathbb{R}^n$, takes the supremum of $v(x)-v(y)$ over that global class. The second point $y$ is the vertex, and $x$ varies even at $x=y$. The theorem `thm: properties of metric problem` identifies the resulting function of $x$ as the Lipschitz maximal solution of the equation away from $y$ with value zero at $y$.

The Chapter 1 conventions (`literature/books/Tran2021/chapter1-HJ.tex` 305–311, 389–409, 467–485) give $\operatorname{Lip}$ as the space of pointwise globally Lipschitz functions and give the static subsolution inequality $F(x,u(x),p)\le 0$ for every domain point and every Fréchet superdifferential $p$. The touching-function criterion uses a $C^1$ upper test and a local maximum of $u-\varphi$. The test value may be normalized there by an additive constant, and a squared distance term makes a local maximum strict with the same gradient. Thus the global subsolution condition is $H(z,D\varphi(z))\le\mu$ at every upper contact in $\mathbb{R}^n$, while the punctured class omits the vertex from the PDE test and imposes its value separately. The source also states the almost-everywhere characterization under convexity, where the subsolution inequality concerns the derivative of a Lipschitz function at almost every point.

## Source against note and Lean

Verdict: PASS

The note uses Corollary 2.41's global formula for Definition 2.38 and makes explicit how it extends the domain of the formula. On Tran's domain, it gives the same real supremum of exactly the same values. The note identifies the standing assumptions for the punctured-to-global identification and states the zero convention for inputs at which a real supremum does not exist. The Lean declaration implements that extended formula as written.

| Binder or hypothesis | Classification | Meaning and location |
|---|---|---|
| `maximalSubsolution` implicit `n : ℕ` | source | Euclidean dimension throughout §2.6. `Fin n` is the coordinate index. |
| Dimension-zero case of `n` | ruled (`plan.md`, section 14, The setting) | The same Euclidean model includes the singleton endpoint, which has the separate evaluation proved under Carrier below. |
| `maximalSubsolution` parameter `H : E → E → ℝ` | source | The Hamiltonian in `eq:max sub` and `eq:global sub`, with $E=\mathbb{R}^n$. Its standing analytic hypotheses govern the identification with Tran's definition. |
| `maximalSubsolution` parameter `μ : ℝ` | source | The fixed real level of `eq:max sub`. Its lower threshold governs the source identity. |
| `maximalSubsolution` parameter `x : E` | source | The evaluation point in Definition 2.38, including the origin. |
| `metricSubsolution` implicit `n : ℕ` | source | Euclidean dimension in Definition 2.44. |
| `metricSubsolution` parameter `H : E → E → ℝ` | source | Hamiltonian in the two-point formula. |
| `metricSubsolution` parameter `μ : ℝ` | source | Fixed real level in Definition 2.44. |
| `metricSubsolution` parameter `x : E` | source | First point in the two-point formula. |
| `metricSubsolution` parameter `y : E`, instantiated as `0` | source | The second point is the vertex, specialized to the origin at Chapter 2 line 1629. |
| `metricSubsolution` image-map variable `v : E → ℝ` | source | The source takes the image of the class of global Lipschitz subsolutions under $v\mapsto v(x)-v(y)$. |
| `globalLipschitzSubsolutions` implicit `n : ℕ` | source | The dimension of the full Euclidean space in `eq:global sub`. |
| `globalLipschitzSubsolutions` parameter `H : E → E → ℝ` | source | The Hamiltonian in `eq:global sub`. |
| `globalLipschitzSubsolutions` parameter `μ : ℝ` | source | The constant level in `eq:global sub`. |
| `globalLipschitzSubsolutions` set variable `v : E → ℝ` | source | A pointwise real function on all of $E$. |
| `globalLipschitzSubsolutions` witness `K : NNReal` | standing | Chapter 1's Lipschitz convention is the existence of a finite nonnegative real Lipschitz constant. |
| `LipschitzWith K v` | source | A single $K$ bounds the Lipschitz ratio over all pairs of points. There is no boundedness condition on the values of $v$. |
| `IsStaticViscositySubsolution Set.univ (fun z _ p => H z p - μ) v` | source | Global viscosity subsolution as in `eq:global sub`, with continuity supplied by `LipschitzWith K v`. |
| Residual argument `z : E` | source | Spatial position in $H(z,p)-\mu$. |
| Residual argument `_ : ℝ` | typing | The generic predicate takes $F(z,r,p)$, and this Hamiltonian ignores the value $r=v(z)$. |
| Residual argument `p : E` | source | The gradient or supergradient slot in `eq:global sub`. |
| `IsStaticViscositySubsolution` implicit `n : ℕ` | source | Euclidean dimension in Chapter 1 Definition 1.9. |
| `IsStaticViscositySubsolution` parameter `Ω : Set E` | source | PDE domain, specialized to the full space in the envelope. |
| `IsStaticViscositySubsolution` parameter `F : E → ℝ → E → ℝ` | source | Residual in Chapter 1 Definition 1.9, here $F(z,r,p)=H(z,p)-\mu$. |
| `IsStaticViscositySubsolution` parameter `u : E → ℝ` | source | Candidate function, instantiated with $v$ in the envelope. |
| Static test point `z : E` | source | Spatial point quantified by Chapter 1 Definition 1.9. |
| Static membership `z ∈ Ω` | source | Every point of the PDE domain is tested. With `Set.univ` this includes the vertex. |
| Static test vector `p : E` | source | Candidate gradient in the viscosity test. |
| Static membership `p ∈ frechetSuperdiffWithin Ω v z` | source | Every Fréchet supergradient is tested, as in Chapter 1 Definition 1.9. |
| Static test inequality `F z (v z) p ≤ 0` | source | The exact residual inequality of Chapter 1 Definition 1.9. |
| `frechetSuperdiffWithin` implicit `E : Type*` | typing | The generic ambient carrier specializes to `EuclideanSpace ℝ (Fin n)`. |
| `frechetSuperdiffWithin` instance `[NormedAddCommGroup E]` | typing | Supplies the usual subtraction, norm and topology of Euclidean space. |
| `frechetSuperdiffWithin` instance `[InnerProductSpace ℝ E]` | typing | Supplies the usual real inner product of Euclidean space. |
| `frechetSuperdiffWithin` parameter `Ω : Set E` | source | Domain of the function in Chapter 1 Definition 1.7. |
| `frechetSuperdiffWithin` parameter `u : E → ℝ` | source | Function whose upper increments are tested. |
| `frechetSuperdiffWithin` parameter `x : E` | source | Point at which the superdifferential is taken. |
| `frechetSuperdiffWithin` set variable `p : E` | source | Candidate Fréchet supergradient. |
| Relative neighbourhood filter `𝓝[Ω] x` | ruled (owner decision R13, `docs/SPEC_CHANGES.md`, 4 December 2026) | At every point of the open domains used here, the relative filter equals the ambient filter. |
| `ε : ℝ` in `frechetSuperdiffWithin` | standing | The real tolerance in the equivalent epsilon formulation of the source's limsup test. |
| `0 < ε` in `frechetSuperdiffWithin` | standing | The test quantifies over strictly positive tolerances. |
| Eventual point `z` in `frechetSuperdiffWithin` | standing | The quantified point approaching the test point in the source's limsup. |
| `v z ≤ v x + inner ℝ p (z - x) + ε * ‖z - x‖` | standing | Multiplying the limsup test by distance gives the displayed inequality away from the test point. At the test point it holds with equality. |

The next rows concern the source-domain identification and the explanation in the note. They are separate from the declaration's inputs. The definition has no project structure argument. The coercive bundle occurs in the bridge to the punctured formula, where all of its project fields have the following meanings.

| Binder or hypothesis | Classification | Meaning and location |
|---|---|---|
| `metricSubsolution_eq_sSup_punctured` implicit `n : ℕ` | source | Euclidean dimension of the metric problem. |
| $n>0$ in the bridge | standing | The source treats the vertex as a null point of Lebesgue measure in Euclidean space, as used in the a.e. identification and the puncture-removal argument. |
| `metricSubsolution_eq_sSup_punctured` implicit `H : E → E → ℝ` | source | The fixed Hamiltonian common to the global and punctured equations. |
| `metricSubsolution_eq_sSup_punctured` implicit `μ : ℝ` | source | The real level common to the two equations. |
| `hH : IsCoerciveStaticHamiltonian H` | standing | Bundles the boundedness, uniform continuity and coercivity hypotheses in `con:H-maximal-sub-coercive`. |
| `IsCoerciveStaticHamiltonian` implicit `n : ℕ` | source | The same Euclidean dimension as in the definition. |
| `IsCoerciveStaticHamiltonian` parameter `H : E → E → ℝ` | source | The Hamiltonian to which the standing assumptions apply. |
| `hH.bdd_ball` | standing | The boundedness part of bounded uniform continuity on the momentum ball of radius $R$. |
| `hH.bdd_ball` binder `R : ℝ` | standing | Radius of the momentum ball in the boundedness condition. |
| `hH.bdd_ball` condition `0 < R` | standing | `con:H-maximal-sub-coercive` quantifies over strictly positive radii. |
| `hH.uc_ball` | standing | Uniform continuity on the product of all positions and the given momentum ball. |
| `hH.uc_ball` binder `R : ℝ` | standing | Radius of the momentum ball in the uniform continuity condition. |
| `hH.uc_ball` condition `0 < R` | standing | `con:H-maximal-sub-coercive` quantifies over strictly positive radii. |
| `hH.coercive` | standing | The infimum over all positions tends to $+\infty$ as the momentum norm tends to infinity. The ball bound and nonempty space make the infimum genuine for every fixed momentum. |
| `hH.coercive` momentum `p` | standing | The momentum variable whose norm tends to infinity. |
| `hH.coercive` spatial infimum index `x` | standing | The position variable in the infimum at fixed momentum. |
| `hH_conv : ∀ z, ConvexOn ℝ Set.univ (H z)` | standing | Convexity in momentum on the full Euclidean space. |
| `hH_conv` position `z` | standing | The source requires convexity at every spatial position. |
| `metricSubsolution_eq_sSup_punctured` evaluation point `x : E` | source | The point at which the global and punctured envelopes are compared. |
| `metricSubsolution_eq_sSup_punctured` vertex `y : E` | source | The point excluded from the PDE test on the punctured side, as in `eq:metric pb`. |
| `μ ≥ μ_*` | source | The level restriction in Definition 2.38. The note's admissibility language is equivalent on Tran's standing assumptions, including equality at the threshold. |
| `admissibleSubsolutionLevels` implicit `n : ℕ` | source | Spatial dimension of the equation whose admissible levels are considered. |
| `admissibleSubsolutionLevels` parameter `H : E → E → ℝ` | source | Hamiltonian kept fixed as the level varies. |
| `admissibleSubsolutionLevels` set variable `μ : ℝ` | source | Candidate level in the real set whose infimum defines $\mu_*$. |
| `(globalLipschitzSubsolutions H μ).Nonempty` | source | Existence at the candidate level, stated through the global class by Tran's puncture-removal observation. |
| `criticalSubsolutionLevel` implicit `n : ℕ` | source | Spatial dimension retained when taking the threshold. |
| `criticalSubsolutionLevel` parameter `H : E → E → ℝ` | source | Hamiltonian for which the real infimum of admissible levels is taken. Neither level predicate enters the definition body. |
| Punctured image-map variable `u : E → ℝ` | source | Candidate whose value $u(x)$ enters the source supremum. |
| Punctured class candidate `u : E → ℝ` | source | The pointwise function in Definition 2.38. |
| Punctured class witness `K : NNReal` | standing | A finite nonnegative Lipschitz constant. |
| Punctured class hypothesis `LipschitzWith K u` | source | Definition 2.38 requires a globally Lipschitz function. |
| `u y = 0` with `y = 0` at the origin | source | Exact boundary normalization in `eq:max sub`. |
| `IsStaticViscositySubsolution (Set.univ \ {y}) (fun z _ p => H z p - μ) u` | source | The PDE test away from the vertex in `eq:max sub`, with the same residual arguments and viscosity binders as above. |

## Definition checks

**Body — pass.** `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean` (38–69) reduces the definition to `sSup` of the image of the conjunction of global Lipschitzness and the global static viscosity test. `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` (49–52, 73–77) gives precisely the superdifferential criterion, with `H z p - μ ≤ 0` equivalent to `H z p ≤ μ`. The note's title and formula correctly fix the second slot and quantify the first. The source itself supplies the change from pointwise normalized functions to differences. No proposition is taken about a gradient of a given Lipschitz function at a nondifferentiable point.

**Carrier — pass.** `EuclideanSpace ℝ (Fin n)` gives the exact scalar field and Euclidean norm of the source. The pointwise class consists of functions to $\mathbb R$, and the result is real. A nonnegative Lipschitz constant can be zero. The singleton case $n=0$ also has a complete reading. Every candidate is constant and every difference is zero. At its unique point the only test momentum is $0$, so the class is nonempty exactly when $H(0,0)\le\mu$. The output is zero in either case by the note's convention. The punctured class on that singleton has just the normalized zero function at every level, so the real threshold interpretation is restricted to the positive-dimensional source setting.

**Representative independence — pass.** The note uses pointwise functions, and the definition compares their actual values. Shifting a function by a constant preserves Lipschitzness and cancels from the Fréchet superdifferential inequalities and $v(x)-v(0)$. If a Lipschitz function is compared via almost-everywhere equality in positive dimension, continuity and positive measure of nonempty open balls force pointwise equality. No choice of representative changes the result.

**Characterization — pass.** A global candidate $v$ gives the normalized punctured candidate $v-v(0)$ with value $v(x)-v(0)$ at $x$. For the reverse inclusion under Tran's standing assumptions and $n>0$, any Lipschitz punctured subsolution satisfies the gradient inequality almost everywhere off the vertex. Rademacher's theorem and the singleton's zero measure give the same inequality almost everywhere on the full space. Applying the source's convex a.e.-to-viscosity criterion to $H-\mu$ gives a global subsolution, so its normalized value occurs in the global image. `metricSubsolution_eq_sSup_punctured` proves exactly these inclusions in `lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean` (185–228, 257–281). The note's largest-subsolution assertion for admissible levels also holds under the coercive bundle alone. If $w$ is one global candidate normalized at zero and $u$ is any normalized punctured candidate, $\max(w,u-\delta)$ equals $w$ on a neighbourhood of zero for every $\delta>0$ and is a global subsolution by locality and preservation under a finite maximum. Its value at $x$ is at least $u(x)-\delta$. Boundedness and stability of the supremum of the uniformly Lipschitz global class give a global subsolution that dominates every $u$. This argument concerns maximality among subsolutions, so it requires no supersolution test at the vertex.

**Arbitrary choices and conditional defaults — pass.** Coercivity bounds all admitted gradients at a fixed level. Rademacher's theorem then gives a common Lipschitz bound for the globally Lipschitz candidates, since a globally Lipschitz function with a.e. gradient norm bounded by $C$ is $C$-Lipschitz. One proof convolves the function with smooth probability kernels, obtains the same gradient bound for the mollifications, and takes the pointwise limit. Consequently $v(x)-v(0)$ is bounded above by $C\|x\|$. If the class is nonempty, the `Classical.choose` used by Mathlib's real `sSup` selects the unique least upper bound, which eliminates any choice dependence. `Real.sSup_def`, `Real.isLUB_sSup` and `Real.sSup_empty` in Mathlib's `Mathlib/Algebra/Order/Archimedean/Real/Basic.lean` also verify that the other branches are zero. The note states both branches. For $H(x,p)=\|p\|$ and $\mu=-1$, a differentiability point of any candidate would give an impossible gradient inequality, so the class is empty. For $H\equiv 0$, $\mu=0$, and $x\ne 0$ in positive dimension, the functions $v_t(z)=t\langle x,z\rangle$ make the value set unbounded above as $t\to+\infty$, although the level is admissible. The zero in either branch is a convention with no real least-upper-bound claim. There is no arbitrary extension of the subsolution meaning to those branches.

**Vacuity and the threshold endpoint.** A constant function is a global subsolution once $\mu$ is at least $\sup_z H(z,0)$, finite by the ball bound. For a positive-dimensional norm Hamiltonian at $\mu=1$, the global class contains $v(z)=\|z\|$ and its values realize $m_1(x)=\|x\|$, so admissible data need not give a zero output. Under the source assumptions the admissible levels are bounded below because $H$ has a global lower bound by uniform coercivity outside a momentum ball and the ball bound inside it. They are upward closed by monotonicity of the inequality in $\mu$. For the endpoint, choose admissible levels tending downward to their real infimum, normalize the witnesses at zero and use the common Lipschitz bound at a fixed upper level. Local uniform compactness and viscosity stability give a globally Lipschitz viscosity subsolution at the infimum. This supplies a genuine nonempty value set throughout the source's stated range, including equality. The norm example cited in the note agrees with this endpoint.

**Readability, weak targets and known traps.** Each condition reads as a usual Euclidean Lipschitz or viscosity condition. The definition fully specifies the envelope used by the corollary and the metric problem. The definition needs no challenge of its own and makes no assertion about supersolution behavior. The a.e. bridge uses differentiability only where it holds, and the definition uses no totalized `fderiv`, integral or division. Compact-support, duality, vector-valued target and weak-compactness traps do not enter this scalar construction. The source misprint registry has no entry for Definition 2.38. The definition move is recorded as body-preserving in `docs/SPEC_CHANGES.md`, 10 December 2026.

**Mechanical checks.** The branch's `coherence` run reported no fixed argument-free proposition warning. It reported a stale generated fragment, `book/PDEBase/HamiltonJacobi/Maximal-Subsolution-With-Vertex.tex`, whose displayed Statement omits the note's explicit `sSup` convention. This comparison verifies the present note and Lean source. The generated fragment still needs regeneration to publish that same explanation.
