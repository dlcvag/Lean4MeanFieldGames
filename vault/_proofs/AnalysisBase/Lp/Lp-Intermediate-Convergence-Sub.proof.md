---
note: "Lp-Intermediate-Convergence-Sub"
lean_digest: "sha256:c4e54b94ecb78f3df2fefcd8e3cc440cb6f35a0d0d0c7798b2223efa7ea8c740"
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

### Used in the proof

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

**Theorem** (Intermediate $L^q$ convergence from $L^p$ convergence and $L^r$ difference bound, [[Lp-Intermediate-Convergence-Sub]]).

Let $(\alpha, \mu)$ be a measure space, let $E$ be a normed abelian group, let $1 \le p \le q < r \le \infty$, and let $C \in [0, \infty)$. Suppose $f_n, g : \alpha \to E$ satisfy $\Vert f_n - g \Vert_{L^p(\mu)} \to 0$ as $n \to \infty$ and $\Vert f_n - g \Vert_{L^r(\mu)} \le C$ for all $n \in \mathbb{N}$. Then
$$
\Vert f_n - g \Vert_{L^q(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$

## References

- Brezis (2011), Exercise 4.5, part 3, p. 119. This is a variant: Brezis assumes $f_n \to f$ in $L^p$ and $\Vert f_n \Vert_q \le C$, and asks to prove that $f \in L^r$ and $f_n \to f$ in $L^r$ for every $r$ between $p$ and $q$ with $r \ne q$. Here the bound is on $f_n - g$ rather than on $f_n$, there is no hypothesis on $g$ alone, and only the convergence is concluded; the exponents are renamed (his $r$ is this $q$, his $q$ this $r$) and ordered, $p \le q < r$, where Brezis also allows his $q$ below $p$. The measure need not be $\sigma$-finite, and the values are in a normed abelian group rather than the reals.

## Theorems used in the proof

**Theorem** (Lyapunov's interpolation inequality, [[Lyapunov-Inequality]]).

Let $(X, \mu)$ be a measure space, let $F$ be a normed commutative additive group, let $p_0, p_1, p_\theta \in (0, \infty]$, and let $0 \le \theta \le 1$ satisfy $\frac{1}{p_\theta} = \frac{1 - \theta}{p_0} + \frac{\theta}{p_1}$, where $\frac{1}{\infty} = 0$. If $f : X \to F$ is almost everywhere strongly measurable, then, with values in $[0, \infty]$,
$$
\Vert f \Vert_{L^{p_\theta}(\mu)} \le \Vert f \Vert_{L^{p_0}(\mu)}^{1 - \theta} \, \Vert f \Vert_{L^{p_1}(\mu)}^{\theta}.
$$
Here $x^0 = 1$ for every $x \in [0, \infty]$, including $0$ and $\infty$, and $0 \cdot \infty = \infty \cdot 0 = 0$.

For example, if $1 < p < \infty$, then $\Vert f \Vert_{L^p} \le \Vert f \Vert_{L^1}^{1/p} \, \Vert f \Vert_{L^\infty}^{1 - 1/p}$.

<!-- generated:end -->

## Standard results used

- *Squeeze.* If $0 \le a_n \le b_n$ in $[0, \infty]$ for every $n$ and $b_n \to 0$, then $a_n \to 0$ (`tendsto_of_tendsto_of_tendsto_of_le_of_le`).
- *Continuity of powers.* For $s > 0$, the map $t \mapsto t^s$ is continuous on $[0, \infty]$ and $0^s = 0$ (`ENNReal.continuous_rpow_const`, `ENNReal.zero_rpow_of_pos`). If $c \in [0, \infty)$ and $a_n \to 0$ in $[0, \infty]$, then $a_n c \to 0$ (`ENNReal.Tendsto.mul_const`).
- *Measurability from a finite seminorm.* A function whose $L^r(\mu)$ seminorm is finite is almost everywhere strongly measurable (`aestronglyMeasurable_of_eLpNorm_ne_top`).

## Lemmas

The proof needs none.

## Proof

Write $h_n = f_n - g$. If $p = q$, the conclusion is the hypothesis $\Vert h_n \Vert_{L^p} \to 0$. Assume from now on that $p < q$.

**Step 1: the exponents.** Since $1 \le p < q < r \le \infty$, the exponents $p$ and $q$ are finite and positive. Put $a = 1/p$, $b = 1/q$ and $c = 1/r$, with $c = 0$ when $r = \infty$. Then $0 \le c < b < a$. Let
$$
\theta = \frac{a - b}{a - c}, \qquad\text{so that}\qquad 1 - \theta = \frac{b - c}{a - c}.
$$
Both $\theta$ and $1 - \theta$ are positive, so $0 < \theta < 1$, and
$$
(1 - \theta)\, a + \theta\, c = \frac{(b - c)\, a + (a - b)\, c}{a - c} = \frac{b\,(a - c)}{a - c} = b,
$$
that is, $\frac{1}{q} = \frac{1 - \theta}{p} + \frac{\theta}{r}$.

**Step 2: a bound for each $n$.** Fix $n$. Since $\Vert h_n \Vert_{L^r} \le C < \infty$, the function $h_n$ is almost everywhere strongly measurable. Lyapunov's inequality, [[Lyapunov-Inequality]], with $p_0 = p$, $p_1 = r$ and $p_\theta = q$, and the relation of Step 1, gives
$$
\Vert h_n \Vert_{L^q} \le \Vert h_n \Vert_{L^p}^{1 - \theta}\, \Vert h_n \Vert_{L^r}^{\theta} \le \Vert h_n \Vert_{L^p}^{1 - \theta}\, C^{\theta},
$$
where the second inequality holds because $t \mapsto t^\theta$ is increasing on $[0, \infty]$ for $\theta \ge 0$.

**Step 3: the limit.** Since $1 - \theta > 0$ and $\Vert h_n \Vert_{L^p} \to 0$, continuity of $t \mapsto t^{1 - \theta}$ at $0$ gives $\Vert h_n \Vert_{L^p}^{1 - \theta} \to 0^{1 - \theta} = 0$. Since $C$ is finite and $\theta \ge 0$, the constant $C^\theta$ is finite, so $\Vert h_n \Vert_{L^p}^{1 - \theta} C^\theta \to 0$. By Step 2 and the squeeze, $\Vert h_n \Vert_{L^q} \to 0$.
