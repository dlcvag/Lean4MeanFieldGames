---
note: "Beppo-Levi-Monotone-Convergence"
lean_digest: "sha256:7eadfba04cc05461704e825b1804243779be4fe171e38783f9f72969a451a25d"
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

**Definition** (Integrable function, [[Mathlib-Integrable]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $E$ be a topological space equipped with a continuous extended norm $\|\cdot\|_e : E \to [0, \infty]$ (such as any normed additive group). A function $f : \alpha \to E$ is integrable with respect to $\mu$ (*MeasureTheory.Integrable* $f\; \mu$) if $f$ is [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]] and has a finite lower Lebesgue norm integral:
$$
\int_\alpha^- \|f(x)\|_e\, d\mu(x) < \infty.
$$

**Definition** (Bochner integral, [[Mathlib-Integral]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $G$ be a normed $\mathbb{R}$-vector space. The Bochner integral $\int_\alpha f(x)\, d\mu(x)$ (*MeasureTheory.integral* $\mu\; f$) of a function $f : \alpha \to G$ is defined as follows: when $G$ is a complete normed space (Banach space) and $f$ is [[Mathlib-Integrable|Bochner integrable]] with respect to $\mu$, $\int_\alpha f(x)\, d\mu(x) \in G$ is the continuous linear extension to $L^1(\alpha, \mu; G)$ of the integral of integrable simple functions $\sum_{k} \mu(A_k)_{\mathbb{R}} \cdot v_k$; otherwise, $\int_\alpha f(x)\, d\mu(x) = 0$. Integration over a subset $s \subseteq \alpha$, written $\int_{x \in s} f(x)\, d\mu(x)$, is defined as the Bochner integral with respect to the restricted measure $\mu|_s$.

### Used in the proof

**Definition** (Lower Lebesgue integral, [[Mathlib-Lintegral]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space. For any function $f : \alpha \to [0, \infty]$, its lower Lebesgue integral (*MeasureTheory.lintegral* $\mu\; f$, written $\int_\alpha^- f(x)\, d\mu(x)$) is the supremum in $[0, \infty]$ over all measurable simple functions $g : \alpha \to [0, \infty]$ that are pointwise bounded above by $f$:
$$
\int_\alpha^- f(x)\, d\mu(x) = \sup\left\{ \sum_{v \in g(\alpha)} v \cdot \mu\bigl(g^{-1}(\{v\})\bigr) \;\middle|\; g : \alpha \to_s [0, \infty],\ \forall x \in \alpha,\, g(x) \le f(x) \right\}.
$$
Integration over a subset $s \subseteq \alpha$, written $\int_{x \in s}^- f(x)\, d\mu(x)$, is the lower Lebesgue integral with respect to the restricted measure $\mu|_s$.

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

**Theorem** (Monotone convergence theorem (Beppo Levi) in $L^1$, [[Beppo-Levi-Monotone-Convergence]]).

Let $(\alpha, \mu)$ be a measure space and let $(f_n)_{n \in \mathbb{N}}$ be a sequence of functions in $L^1(\alpha, \mu)$ such that:

1. for $\mu$-almost every $x \in \alpha$, the sequence $n \mapsto f_n(x)$ is monotone increasing;
2. there exists $C \in \mathbb{R}$ such that $\int_\alpha f_n \, d\mu \le C$ for all $n \in \mathbb{N}$.

Then there exists $f_0 \in L^1(\alpha, \mu)$ such that $f_n(x) \to f_0(x)$ as $n \to \infty$ for $\mu$-almost every $x \in \alpha$, and
$$
\Vert f_n - f_0 \Vert_{L^1(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$

## References

- Brezis (2011), Theorem 4.1, p. 90. This generalizes it: Brezis assumes throughout Chapter 4 that the measure is $\sigma$-finite (p. 89), which this note doesn't. His hypothesis $\sup_n \int f_n < \infty$ is written here as a bound $\int f_n \le C$, and his limit $f$ as $f_0$.

## Theorems used in the proof

**Theorem** (Lebesgue dominated convergence theorem in $L^1$, [[Lebesgue-Dominated-Convergence]]).

Let $(\alpha, \mu)$ be a measure space, let $(f_n)_{n \in \mathbb{N}}$ be a sequence of functions in $L^1(\alpha, \mu)$, and let $f_0, g : \alpha \to \mathbb{R}$ with $g \in L^1(\alpha, \mu)$. Suppose that:

1. $f_n(x) \to f_0(x)$ as $n \to \infty$ for $\mu$-almost every $x \in \alpha$;
2. for every $n \in \mathbb{N}$, $\lvert f_n(x) \rvert \le g(x)$ for $\mu$-almost every $x \in \alpha$.

Then $f_0 \in L^1(\alpha, \mu)$ and
$$
\Vert f_n - f_0 \Vert_{L^1(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$

<!-- generated:end -->

## Standard results used

- *The monotone convergence theorem in $[0, \infty]$.* If $g_n : \alpha \to [0, \infty]$ are almost everywhere measurable and $g_n(x)$ increases with $n$ for almost every $x$, then $\int \sup_n g_n \, d\mu = \sup_n \int g_n \, d\mu$ (`lintegral_iSup'`).
- *Integrals of nonnegative functions.* If $h$ is integrable and $h \ge 0$ almost everywhere, then its integral, as an element of $[0, \infty]$, is the integral in $[0, \infty]$ of $h$ (`ofReal_integral_eq_lintegral_ofReal`); and $\int (h_1 - h_2) = \int h_1 - \int h_2$ for integrable $h_1, h_2$ (`integral_sub'`).
- *Finite integrals in $[0, \infty]$.* If $G : \alpha \to [0, \infty]$ is almost everywhere measurable and $\int G \, d\mu < \infty$, then $G < \infty$ almost everywhere, and the real-valued function equal to $G$ where $G$ is finite is integrable (`ae_lt_top'`, `integrable_toReal_of_lintegral_ne_top`).
- *Limits.* A sequence in $[0, \infty]$ that increases converges to its supremum, and the map from $[0, \infty)$ to the reals is continuous at each finite point (`tendsto_atTop_iSup`, `ENNReal.continuousAt_toReal`).

## Lemmas

The proof needs none.

## Proof

The statement calls the sequence $(f_n)_{n \in \mathbb{N}}$ and its limit $f_0$, and $\mathbb{N}$ contains $0$. To keep the two apart, this proof writes $f_0$ for the first term of the sequence and $h$ for the limit it builds, which is the statement's $f_0$. Let $C$ bound the integrals, so that $\int f_n \, d\mu \le C$ for every $n$.

**Step 1: the increments.** For each $n$, let $g_n(x) = \max\bigl(f_n(x) - f_0(x), 0\bigr)$, as a function to $[0, \infty]$, and let $G(x) = \sup_n g_n(x)$. Each $g_n$ is almost everywhere measurable, since $f_n$ and $f_0$ are integrable, and so is $G$. For almost every $x$ the sequence $f_n(x)$ increases, so $g_n(x)$ increases too, and $f_n(x) \ge f_0(x)$, so $g_n(x) = f_n(x) - f_0(x)$.

**Step 2: $G$ has a finite integral.** By the monotone convergence theorem, $\int G \, d\mu = \sup_n \int g_n \, d\mu$. For each $n$, the function $f_n - f_0$ is integrable and almost everywhere nonnegative, so
$$
\int g_n \, d\mu = \int (f_n - f_0)\, d\mu = \int f_n \, d\mu - \int f_0 \, d\mu \le C - \int f_0 \, d\mu.
$$
Hence $\int G \, d\mu \le C - \int f_0 \, d\mu < \infty$. So $G < \infty$ almost everywhere, and the real function $\tilde G$ equal to $G$ where it is finite is integrable.

**Step 3: the limit.** Let $h = f_0 + \tilde G$, which is integrable. Take $x$ outside the null sets of Steps 1 and 2. The increasing sequence $g_n(x)$ converges to its supremum $G(x)$, which is finite, so $g_n(x) \to \tilde G(x)$ as real numbers. Since $f_n(x) = f_0(x) + g_n(x)$, it follows that $f_n(x) \to h(x)$. So $f_n \to h$ almost everywhere.

**Step 4: a dominating function.** For the same $x$ and every $n$, $f_0(x) \le f_n(x)$, and $f_n(x) - f_0(x) = g_n(x) \le G(x)$ gives $f_n(x) \le h(x)$. If $f_n(x) \ge 0$, then $|f_n(x)| = f_n(x) \le h(x) \le |h(x)|$. Otherwise $|f_n(x)| = -f_n(x) \le -f_0(x) \le |f_0(x)|$. In both cases $|f_n(x)| \le |f_0(x)| + |h(x)|$, and $|f_0| + |h|$ is integrable.

**Step 5: convergence in $L^1$.** The dominated convergence theorem, [[Lebesgue-Dominated-Convergence]], applied to $f_n$, the limit $h$ and the dominating function $|f_0| + |h|$, gives $\Vert f_n - h \Vert_{L^1(\mu)} \to 0$. With Steps 2 and 3, $h$ is the function the theorem asks for.
