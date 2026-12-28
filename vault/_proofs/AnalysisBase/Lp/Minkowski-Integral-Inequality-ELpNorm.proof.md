---
note: "Minkowski-Integral-Inequality-ELpNorm"
lean_digest: "sha256:e69aecadb381a7f09e43d695ff8a7c311fb4804f9b5689736c718b6a9655e1ed"
authored_by: ["claude"]
routine: []
---

<!-- generated:start -->
## Prerequisites

### Used in the statement

**Definition** (Almost-everywhere strongly measurable function, [[Mathlib-AE-Strongly-Measurable]]).

Let $(\alpha, \Sigma)$ be a measurable space equipped with a measure $\mu$ and let $\beta$ be a topological space. A function $f : \alpha \to \beta$ is almost-everywhere strongly measurable (*MeasureTheory.AEStronglyMeasurable* $f\; \mu$) if there exists a strongly measurable function $g : \alpha \to \beta$ (that is, the pointwise limit on $\alpha$ of a sequence of $\Sigma$-measurable simple functions taking finitely many values) such that $f(x) = g(x)$ for $\mu$-almost every $x \in \alpha$.

**Definition** (Extended Lp seminorm, [[Mathlib-E-Lp-Norm]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $\varepsilon$ be a topological space equipped with an extended norm $\|\cdot\|_e : \varepsilon \to [0, \infty]$, and let $p \in [0, \infty]$. For a function $f : \alpha \to \varepsilon$, the extended $L^p$ seminorm (*MeasureTheory.eLpNorm* $f\; p\; \mu$) in $[0, \infty]$ is defined as follows: if $f$ is [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]] with respect to $\mu$, then
$$
\mathrm{eLpNorm}(f, p, \mu) = \begin{cases}
0 & \text{if } p = 0, \\
\left(\int_\alpha^- \|f(x)\|_e^{p_{\mathbb{R}}}\, d\mu(x)\right)^{1 / p_{\mathbb{R}}} & \text{if } 0 < p < \infty, \\
\operatorname{ess\,sup}_{x \in \alpha} \|f(x)\|_e & \text{if } p = \infty,
\end{cases}
$$
where $\int^-$ is the [[Mathlib-Lintegral|lower Lebesgue integral]] and $\operatorname{ess\,sup}$ is the measure-theoretic essential supremum; if $f$ is not $\mu$-almost-everywhere strongly measurable, then $\mathrm{eLpNorm}(f, p, \mu) = \infty$.

**Definition** (Lower Lebesgue integral, [[Mathlib-Lintegral]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space. For any function $f : \alpha \to [0, \infty]$, its lower Lebesgue integral (*MeasureTheory.lintegral* $\mu\; f$, written $\int_\alpha^- f(x)\, d\mu(x)$) is the supremum in $[0, \infty]$ over all measurable simple functions $g : \alpha \to [0, \infty]$ that are pointwise bounded above by $f$:
$$
\int_\alpha^- f(x)\, d\mu(x) = \sup\left\{ \sum_{v \in g(\alpha)} v \cdot \mu\bigl(g^{-1}(\{v\})\bigr) \;\middle|\; g : \alpha \to_s [0, \infty],\ \forall x \in \alpha,\, g(x) \le f(x) \right\}.
$$
Integration over a subset $s \subseteq \alpha$, written $\int_{x \in s}^- f(x)\, d\mu(x)$, is the lower Lebesgue integral with respect to the restricted measure $\mu|_s$.

### Used in the proof

**Definition** (Product measure, [[Mathlib-Measure-Prod]]).

Let $(\alpha, \Sigma_\alpha, \mu)$ and $(\beta, \Sigma_\beta, \nu)$ be measure spaces. When $\nu$ is $s$-finite (that is, a countable sum of finite measures, which includes all $\sigma$-finite measures), the product measure $\mu \times \nu$ (*MeasureTheory.Measure.prod* $\mu\; \nu$) on $(\alpha \times \beta, \Sigma_\alpha \otimes \Sigma_\beta)$ is defined for measurable sets $E \subseteq \alpha \times \beta$ by
$$
(\mu.\mathrm{prod}\, \nu)(E) = \int_\alpha^- \nu\bigl(\{y \in \beta \mid (x, y) \in E\}\bigr)\, d\mu(x).
$$
When $\nu$ is not $s$-finite, $\mu.\mathrm{prod}\, \nu$ is defined to be the zero measure $0$.

**Definition** (Notation and conventions, [[Notation]]).

**Numbers and extended numbers.** We write $\mathbb{R}$ (*Real*) for the real numbers, $[0, \infty]$ (*ENNReal*) for the extended nonnegative reals, $[0, \infty)$ (*NNReal*) for the nonnegative reals, $[-\infty, \infty]$ (*EReal*) for the extended reals with $-\infty$ and $+\infty$, and $\mathbb{N} \cup \{\infty\}$ (*ENat*) for the extended natural numbers. More generally, $T \cup \{\infty\}$ (*WithTop*) adjoins a top element $\top$ to a type $T$, with $a \mapsto a$ (*WithTop.some*) embedding finite values. On any ring $R$, $\mathrm{id}_R$ (*RingHom.id*) is the identity ring homomorphism and $c \mapsto \bar{c}$ (*starRingEnd*) is the conjugation ring endomorphism, which is the identity on $\mathbb{R}$. Coercions and projections between number systems are written $x \mapsto (x : [-\infty, \infty])$ (*Real.toEReal*) for the embedding of $\mathbb{R}$ into $[-\infty, \infty]$, $z \mapsto z_{\mathbb{R}}$ (*EReal.toReal*) for the projection $[-\infty, \infty] \to \mathbb{R}$, $x \mapsto \max(x, 0)$ (*ENNReal.ofReal*) for the truncation $\mathbb{R} \to [0, \infty]$, $z \mapsto z_{\mathbb{R}}$ (*ENNReal.toReal*) for the projection $[0, \infty] \to \mathbb{R}$, and $x \mapsto x$ (*NNReal.toReal*) for the inclusion $[0, \infty) \to \mathbb{R}$. On an ordered additive group we write $|x|$ (*abs*) for the absolute value, and *Fact* wraps a proposition (such as $1 \le p$ or $0 < T$) as a typeclass instance.

**Sets, intervals, sums and suprema.** Unique existence of $x$ satisfying $P(x)$ is written $\exists! x,\, P(x)$ (*ExistsUnique*). For a type $X$, $\mathcal{P}(X)$ (*Set*) is the type of subsets of $X$ and $X$ (*Set.univ*) is the whole space. Order intervals are written $[a, \infty)$ (*Set.Ici*), $(-\infty, b]$ (*Set.Iic*), $(a, \infty)$ (*Set.Ioi*), $(a, b)$ (*Set.Ioo*), $[a, b]$ (*Set.Icc*), $(a, b]$ (*Set.Ioc*), and $[a, b)$ (*Set.Ico*). For a map $f : X \to Y$ and $S \subseteq X$, $\mathrm{range}(f)$ (*Set.range*) is $f(X)$, $f(S)$ (*Set.image*) is the direct image $\{f(x) \mid x \in S\}$, and $S \ne \emptyset$ (*Set.Nonempty*) asserts that $S$ has at least one element. Given indexed sets $S_i$, $\prod_{i \in I} S_i$ (*Set.pi*) is the set of functions $x$ with $x_i \in S_i$ for all $i \in I$, $\mathbf{1}_S f$ (*Set.indicator*) equals $f(x)$ on $S$ and $0$ outside $S$, $\bigcap_i S_i$ (*Set.iInter*) is the indexed intersection, and $A \cap B = \emptyset$ (*Disjoint*) is disjointness of sets or lattice elements. In a dependent product, $e_i(a)$ (*Pi.single*) takes value $a$ at coordinate $i$ and $0$ elsewhere. Finite subsets are represented by *Finset*, with *Finset.univ* the full finite set of a finite type, $\sum_{i \in s} f(i)$ (*Finset.sum*) the finite sum over $s$, and $s \ne \emptyset$ (*Finset.Nonempty*) nonemptiness of $s$. Indexed suprema and infima are written $\sup_i f(i)$ (*iSup*) and $\inf_i f(i)$ (*iInf*). An infinite series over an arbitrary index type is written $\sum_i f(i)$ (*tsum*), evaluated with respect to unconditional summation along finite subsets (*SummationFilter.unconditional*).

**Algebra and linear maps.** An additive subgroup of $G$ is an *AddSubgroup*, $\mathbb{Z} a$ (*AddSubgroup.zmultiples*) is the cyclic additive subgroup generated by $a$, and $G \to G/H$ (*QuotientAddGroup.mk*) is the quotient homomorphism. An additive monoid homomorphism preserving $0$ and $+$ is an *AddMonoidHom*, and an abelian group is an *AddCommGroup*. Between $R$-modules $E$ and $F$, $E \to_R F$ (*LinearMap*) is the type of linear maps, $E \simeq_R F$ (*LinearEquiv*) is a linear isomorphism, $\ker(T)$ (*LinearMap.ker*) is the kernel submodule, *LinearMap.toAddMonoidHom* is the underlying additive homomorphism, and *LinearMap.toContinuousLinearMap* equips a linear map on a finite-dimensional normed space with continuity. A linear subspace is a *Submodule*, with $W \hookrightarrow E$ (*Submodule.subtypeL*) its continuous linear inclusion into a normed space $E$. On $\mathrm{Fin}\, d \to R$, $u \cdot v = \sum_{i=1}^d u_i v_i$ (*dotProduct*) is the standard coordinate dot product, bundled as a bilinear map in *dotProductBilin*.

**Normed spaces and continuous linear maps.** Between topological modules $E$ and $F$, $\mathcal{L}(E, F)$ (*ContinuousLinearMap*) is the space of continuous linear maps (equipped with the operator norm on normed spaces), with composition $S \circ T$ (*ContinuousLinearMap.comp*), identity $\mathrm{id}_E$ (*ContinuousLinearMap.id*), coordinate projection $\pi_i$ (*ContinuousLinearMap.proj*), binary projections $\pi_1$ (*ContinuousLinearMap.fst*) and $\pi_2$ (*ContinuousLinearMap.snd*), argument flip $(y, x) \mapsto B(x)(y)$ (*ContinuousLinearMap.flip*), bilinear ring multiplication $(a, b) \mapsto ab$ (*ContinuousLinearMap.mul*), bilinear scalar multiplication $(c, x) \mapsto c x$ (*ContinuousLinearMap.lsmul*), and continuity proof *ContinuousLinearMap.continuous*. A normed additive group is a *NormedAddCommGroup*, a normed vector space over a normed field is a *NormedSpace*, and completeness of Cauchy filters is *CompleteSpace* (together forming a Banach space). On a real inner product space $H$, $x \mapsto \langle x, \cdot \rangle$ (*innerSL*) is the continuous linear Riesz pairing $H \to \mathcal{L}(H, \mathbb{R})$. Euclidean $d$-space $\mathbb{R}^d$ (*EuclideanSpace*) is $\mathrm{Fin}\, d \to \mathbb{R}$ equipped with the $\ell^2$ norm and inner product, with coordinate basis vectors $e_i(a)$ (*EuclideanSpace.single*) and coordinate projections $\pi_i$ (*EuclideanSpace.proj*), built via the $\ell^p$ norm wrapper *WithLp* at $p = 2$.

**Filters, limits and topology.** Convergence and asymptotic properties are expressed through a filter $\mathcal{F}$ (*Filter*) on a domain: $f(\mathcal{F}) \to \mathcal{G}$ (*Filter.Tendsto*) means $f^{-1}(U) \in \mathcal{F}$ for every $U \in \mathcal{G}$, $\forall^{\mathcal{F}} x,\, P(x)$ (*Filter.Eventually*) means $\{x \mid P(x)\} \in \mathcal{F}$, and $f =_{\mathcal{F}} g$ (*Filter.EventuallyEq*) means $\{x \mid f(x) = g(x)\} \in \mathcal{F}$. Standard filters include the tail filter $n \to \infty$ (*Filter.atTop*) generated by rays $[a, \infty)$, the principal filter $\mathcal{P}_S$ (*Filter.principal*) of supersets of $S$, the filter limit inferior $\liminf_{\mathcal{F}} f$ (*Filter.liminf*), the chosen limit $\lim_{\mathcal{F}} f$ (*Filter.limUnder*), the neighborhood filter $\mathcal{N}(x)$ (*nhds*), and the punctured or restricted neighborhood filter $\mathcal{N}_S(x)$ (*nhdsWithin*). Continuity of maps between topological spaces is written *Continuous* globally, *ContinuousAt* at a point $x$, *ContinuousWithinAt* at $x$ within a set $S$, and *ContinuousOn* on a subset $S$, with $C(X, Y)$ (*ContinuousMap*) the bundled space of continuous maps. Topological and metric predicates and operations are open sets (*IsOpen*), closed sets (*IsClosed*), compact sets (*IsCompact*), totally bounded sets (*TotallyBounded*), interior $\mathrm{int}(S)$ (*interior*), closure $\overline{S}$ (*closure*), metric boundedness (*Bornology.IsBounded*), open ball $B_r(x)$ (*Metric.ball*), closed ball $\bar{B}_r(x)$ (*Metric.closedBall*), point-to-set distance $\mathrm{dist}(x, S) = \inf_{y \in S} d(x, y)$ (*Metric.infDist*), and separability (*TopologicalSpace.SeparableSpace*, existence of a countable dense subset).

**Monotonicity.** Order-preserving maps between preorders are nondecreasing everywhere (*Monotone*), nondecreasing on a subset $S$ (*MonotoneOn*), nonincreasing on a subset $S$ (*AntitoneOn*), strictly increasing everywhere (*StrictMono*), and strictly increasing on a subset $S$ (*StrictMonoOn*).

**Measures.** A measurable space $(\Omega, \Sigma)$ is a *MeasurableSpace*, its $\sigma$-algebra members are *MeasurableSet*, and a $\sigma$-algebra measurable map (Borel measurable on topological spaces with the Borel $\sigma$-algebra) is *Measurable*. A countably additive $[0, \infty]$-valued measure is $\mu$ (*MeasureTheory.Measure*), its real-valued evaluation $\mu_{\mathbb{R}}(S) = (\mu(S))_{\mathbb{R}}$ is *MeasureTheory.Measure.real*, its restriction $\mu|_S(A) = \mu(A \cap S)$ is *MeasureTheory.Measure.restrict*, its almost-everywhere filter of co-null sets is *MeasureTheory.ae*, and $\mu(\Omega) < \infty$ is the typeclass *MeasureTheory.IsFiniteMeasure*.

**Conventions.** In Lean, functions are total and return default ("junk") values outside their natural mathematical domain: division by zero satisfies $a / 0 = 0$; *ENNReal.toReal* sends $\infty$ to $0$; *EReal.toReal* sends both $+\infty$ and $-\infty$ to $0$; *ENNReal.ofReal* sends every $x \le 0$ to $0$; in the conditionally complete lattice $\mathbb{R}$, *iSup* ($\sup_i f(i)$) returns $0$ when the family is empty or not bounded above, and *iInf* ($\inf_i f(i)$) returns $0$ when the family is empty or not bounded below; *tsum* ($\sum_i f(i)$) returns $0$ when the family $f$ is not unconditionally summable; *Filter.limUnder* returns an arbitrary element chosen by the axiom of choice when the filter does not converge; *Metric.infDist* returns $\mathrm{dist}(x, \emptyset) = 0$ on the empty set; and *MeasureTheory.Measure.real* returns $\mu_{\mathbb{R}}(S) = 0$ when $\mu(S) = \infty$. Well-formed statements in this book include explicit hypotheses (such as $m > 0$, boundedness, summability, or finiteness of measure) so that conclusions never hold merely by these default values.

## Theorem

**Theorem** (Minkowski's integral inequality in eLpNorm form, [[Minkowski-Integral-Inequality-ELpNorm]]).

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $1 \le p \le \infty$, and let $F : X \times Y \to [0, \infty]$ be jointly measurable. Then
$$
\left\Vert x \mapsto \int_Y F(x, y)\,d\nu(y) \right\Vert_{L^p(\mu)}
\le \int_Y \Vert F(\cdot, y) \Vert_{L^p(\mu)}\,d\nu(y).
$$
Here, for a measurable $f : X \to [0, \infty]$, the extended seminorm means
$$
\Vert f \Vert_{L^p(\mu)} =
\begin{cases}
\left(\int_X f(x)^p\,d\mu(x)\right)^{1/p}, & 1 \le p < \infty,\\
\operatorname{ess\,sup}_{x\sim\mu} f(x), & p = \infty.
\end{cases}
$$
All integrals are nonnegative extended Lebesgue integrals. The integrand and either side of the inequality may be infinite; no integrability hypothesis is imposed.

## References

- Folland (1999), Theorem 6.19, p. 194. This generalizes it: for $1 \le p < \infty$ this is part (a), for nonnegative functions on $\sigma$-finite spaces. For $p = \infty$, Folland's part (b) assumes $f(\cdot, y) \in L^\infty$ for almost every $y$ and $y \mapsto \Vert f(\cdot, y) \Vert_\infty$ integrable, and also concludes membership in $L^\infty$. Here the inequality holds for every nonnegative jointly measurable $F$, both sides may be infinite, and no membership is asserted.

## Theorems used in the proof

**Theorem** (Minkowski's integral inequality, [[Minkowski-Integral-Inequality]]).

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $1 \le p < \infty$, and let $F : X \times Y \to [0, \infty]$ be jointly measurable. Then
$$
\left( \int_X \left( \int_Y F(x, y) \, d\nu(y) \right)^p d\mu(x) \right)^{1/p} \le \int_Y \left( \int_X F(x, y)^p \, d\mu(x) \right)^{1/p} d\nu(y).
$$

<!-- generated:end -->

## Standard results used

- *Essential suprema.* For $u : X \to [0, \infty]$, $u \le \operatorname{ess\,sup} u$ almost everywhere, and if $u \le c$ almost everywhere then $\operatorname{ess\,sup} u \le c$ (`ENNReal.ae_le_essSup`, `essSup_le_of_ae_le`). Together, $\operatorname{ess\,sup} u \le c$ if and only if $\mu\{x \mid c < u(x)\} = 0$.
- *Sections and products.* For an s-finite measure $\mu$ and a measurable $S \subseteq X \times Y$, the map $y \mapsto \mu\{x \mid (x, y) \in S\}$ is measurable; for s-finite $\mu$ and $\nu$, $(\mu \times \nu)(S) = \int_Y \mu\{x \mid (x, y) \in S\} \, d\nu(y)$; and a property that holds for $(\mu \times \nu)$-almost every $(x, y)$ holds, for $\mu$-almost every $x$, for $\nu$-almost every $y$ (`measurable_measure_prodMk_right`, `Measure.prod_apply_symm`, `Measure.ae_ae_of_ae_prod`). A $\sigma$-finite measure is s-finite.
- *Measurability.* For $F$ jointly measurable, $x \mapsto \int_Y F(x, y) \, d\nu(y)$ and each slice $x \mapsto F(x, y)$ are measurable (`Measurable.lintegral_prod_right'`, `measurable_prodMk_right`). A function to $\mathbb{R}$ or $[0, \infty]$ is measurable as soon as each set $\{u \le c\}$ is (`measurable_of_Iic`).
- *The seminorms.* For $u$ almost everywhere strongly measurable with values in $[0, \infty]$, $\Vert u \Vert_{L^\infty} = \operatorname{ess\,sup} u$, and $\Vert u \Vert_{L^p} = \bigl(\int u^p \, d\mu\bigr)^{1/p}$ for $0 < p < \infty$ (`eLpNorm_exponent_top`, the definition `MeasureTheory.eLpNormEssSup`, which is the essential supremum of $\Vert u \Vert$, itself $u$ for values in $[0, \infty]$, and `eLpNorm_eq_lintegral_rpow_enorm_toReal`).

## Lemmas

### The marginal essential supremum is measurable
Lean: `AnalysisBase.Lp.measurable_essSup_prod_right`

Let $\mu$ be s-finite and let $F : X \times Y \to [0, \infty]$ be jointly measurable. Then $y \mapsto \operatorname{ess\,sup}_{x \sim \mu} F(x, y)$ is measurable.

*Proof.* It is enough to show that, for each $c \in [0, \infty]$, the set of $y$ with $\operatorname{ess\,sup}_x F(x, y) \le c$ is measurable. By the characterization of the essential supremum, that set is $\{y \mid \mu(S_c^y) = 0\}$, where $S_c = \{(x, y) \mid c < F(x, y)\}$ and $S_c^y = \{x \mid (x, y) \in S_c\}$. The set $S_c$ is measurable because $F$ is, so $y \mapsto \mu(S_c^y)$ is measurable, and the preimage of $\{0\}$ under it is measurable.

### Minkowski's inequality at $p = \infty$
Lean: `AnalysisBase.Lp.essSup_lintegral_le`

Let $\mu$ and $\nu$ be s-finite and let $F : X \times Y \to [0, \infty]$ be jointly measurable. Then
$$
\operatorname*{ess\,sup}_{x \sim \mu} \int_Y F(x, y) \, d\nu(y) \le \int_Y \operatorname*{ess\,sup}_{x \sim \mu} F(x, y) \, d\nu(y).
$$

*Proof.* Let $g(y) = \operatorname{ess\,sup}_x F(x, y)$, which is measurable by Lemma 1. The set $S = \{(x, y) \mid g(y) < F(x, y)\}$ is measurable. For each $y$, its section $\{x \mid g(y) < F(x, y)\}$ is $\mu$-null, since $F(\cdot, y) \le g(y)$ almost everywhere, so $(\mu \times \nu)(S) = \int_Y 0 \, d\nu = 0$. Thus $F(x, y) \le g(y)$ for $(\mu \times \nu)$-almost every $(x, y)$, and hence, for $\mu$-almost every $x$, for $\nu$-almost every $y$. For each such $x$, monotonicity of the integral gives $\int_Y F(x, y) \, d\nu(y) \le \int_Y g \, d\nu$. This bound holds for almost every $x$, so it bounds the essential supremum.

## Proof

The function $x \mapsto \int_Y F(x, y) \, d\nu(y)$ and each slice $F(\cdot, y)$ are measurable, and their values lie in $[0, \infty]$, so each is its own absolute value.

*If $p = \infty$*, both sides are essential suprema: the left side is $\operatorname{ess\,sup}_x \int_Y F(x, y) \, d\nu(y)$, and the right side is $\int_Y \operatorname{ess\,sup}_x F(x, y) \, d\nu(y)$. Since $\sigma$-finite measures are s-finite, Lemma 2 is the claim.

*If $p < \infty$*, then $p$ is a real number with $p \ge 1$, and both seminorms are $p$-th root integrals. The claim is then
$$
\left( \int_X \left( \int_Y F(x, y) \, d\nu(y) \right)^p d\mu(x) \right)^{1/p} \le \int_Y \left( \int_X F(x, y)^p \, d\mu(x) \right)^{1/p} d\nu(y),
$$
which is Minkowski's integral inequality, [[Minkowski-Integral-Inequality]].
