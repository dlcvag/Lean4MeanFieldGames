---
note: "Clarkson-First-Inequality"
lean_digest: "sha256:d8154f8717cdf01a5e8c7e7efb4677a5f3dc0966c2b6db838c1ad760eb61305d"
authored_by: ["claude"]
routine: []
---

<!-- generated:start -->
## Prerequisites

### Used in the statement

**Definition** (Almost-everywhere strongly measurable function, [[Mathlib-AE-Strongly-Measurable]]).

Let $(\alpha, \Sigma)$ be a measurable space equipped with a measure $\mu$ and let $\beta$ be a topological space. A function $f : \alpha \to \beta$ is almost-everywhere strongly measurable (*MeasureTheory.AEStronglyMeasurable* $f\; \mu$) if there exists a strongly measurable function $g : \alpha \to \beta$ (that is, the pointwise limit on $\alpha$ of a sequence of $\Sigma$-measurable simple functions taking finitely many values) such that $f(x) = g(x)$ for $\mu$-almost every $x \in \alpha$.

**Definition** (Almost-everywhere equivalence classes of functions, [[Mathlib-AE-Eq-Fun]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $\beta$ be a topological space. The space $\alpha \to_{\mu} \beta$ (*MeasureTheory.AEEqFun* $\alpha\; \beta\; \mu$, written in Lean as $\alpha \to_{\mathrm{m}}[\mu] \beta$) is the quotient of the subtype of [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]] functions $f : \alpha \to \beta$ by the equivalence relation of $\mu$-almost-everywhere equality:
$$
f \sim g \iff \mu\bigl(\{x \in \alpha \mid f(x) \ne g(x)\}\bigr) = 0.
$$

**Definition** (Representative function of an a.e. equivalence class, [[Mathlib-AE-Eq-Fun-Cast]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $\beta$ be a topological space. Given an [[Mathlib-AE-Eq-Fun|almost-everywhere equivalence class]] $f \in \alpha \to_{\mu} \beta$, the function coercion *MeasureTheory.AEEqFun.cast* $f : \alpha \to \beta$ chooses a concrete strongly measurable representative of the class $f$, choosing a constant function whenever $f$ contains a constant representative.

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

**Definition** (Lp space, [[Mathlib-Lp]]).

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $E$ be a normed additive commutative group, and let $p \in [0, \infty]$. The space $L^p(\alpha, \mu; E)$ (*MeasureTheory.Lp* $E\; p\; \mu$) is the additive subgroup of the space $\alpha \to_{\mu} E$ of [[Mathlib-AE-Eq-Fun|almost-everywhere equivalence classes]] consisting of classes $f$ with finite [[Mathlib-E-Lp-Norm|$L^p$ seminorm]]:
$$
L^p(\alpha, \mu; E) = \bigl\{ f \in \alpha \to_{\mu} E \;\big|\; \mathrm{eLpNorm}(f, p, \mu) < \infty \bigr\}.
$$
When $p \in [1, \infty]$ (supplied via a typeclass hypothesis $1 \le p$), $L^p(\alpha, \mu; E)$ is equipped with the norm $\|f\|_{L^p} = (\mathrm{eLpNorm}(f, p, \mu))_{\mathbb{R}}$, making it a normed additive group, complete when $E$ is complete. When $E$ is moreover a normed space over a normed field $\mathbb{K}$ (for example $\mathbb{R}$ or $\mathbb{C}$), $L^p(\alpha, \mu; E)$ is a normed $\mathbb{K}$-space, and so a Banach space when $E$ is complete.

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

**Theorem** (Clarkson's first inequality, [[Clarkson-First-Inequality]]).

Let $(X, \mu)$ be a measure space and let $2 \le p < \infty$. For all real-valued $F, G \in L^p(\mu)$,
$$
\Vert F + G \Vert_{L^p}^p + \Vert F - G \Vert_{L^p}^p \le 2^{p-1} \left( \Vert F \Vert_{L^p}^p + \Vert G \Vert_{L^p}^p \right).
$$

## References

- Brezis (2011), Theorem 4.10, proof, Step 1, inequality (8), p. 95. This generalizes it: Brezis states it as $\Vert \tfrac{f+g}{2} \Vert_p^p + \Vert \tfrac{f-g}{2} \Vert_p^p \le \tfrac12 (\Vert f \Vert_p^p + \Vert g \Vert_p^p)$, which is this inequality divided by $2^p$, and assumes throughout Chapter 4 that the measure is $\sigma$-finite (p. 89), which this note doesn't. Both are for real-valued functions.

## Theorems used in the proof

None from the book.

<!-- generated:end -->

## Standard results used

- *Superadditivity of powers.* For $u, v \ge 0$ and $s \ge 1$, $u^s + v^s \le (u + v)^s$ (`Real.add_rpow_le_rpow_add`).
- *The power mean inequality for two terms.* For $u, v \ge 0$ and $s \ge 1$, $(u + v)^s \le 2^{s - 1}\,(u^s + v^s)$ (`NNReal.rpow_add_le_mul_rpow_add_rpow`).
- *The seminorm as an integral.* For $0 < p < \infty$ and $h$ almost everywhere strongly measurable, $\Vert h \Vert_{L^p}^p = \int |h|^p \, d\mu$, an integral in $[0, \infty]$ (`eLpNorm_eq_eLpNorm'`, `lintegral_rpow_enorm_eq_rpow_eLpNorm'`).
- *Integrals in $[0, \infty]$.* The integral is additive when one of the two integrands is almost everywhere measurable, a finite constant factor comes out of it, and it is monotone under an inequality that holds almost everywhere (`lintegral_add_left'`, `lintegral_const_mul'`, `lintegral_mono_ae`).
- *Elements of $L^p$.* An element $F$ of $L^p(\mu)$ is represented by an almost everywhere strongly measurable function $f$ with $\Vert F \Vert = \Vert f \Vert_{L^p} < \infty$, and the representatives of $F + G$ and $F - G$ agree almost everywhere with $f + g$ and $f - g$ (`Lp.aestronglyMeasurable`, `Lp.norm_def`, `Lp.eLpNorm_ne_top`, `Lp.coeFn_add`, `Lp.coeFn_sub`).

## Lemmas

### Absolute powers as powers of squares
Lean: `AnalysisBase.Lp.abs_rpow_eq_sq_rpow_half`

For every real $x$ and every real $p$, $|x|^p = (x^2)^{p/2}$.

*Proof.* Since $x^2 = |x|^2$ and $|x| \ge 0$, the rule $(t^\alpha)^\beta = t^{\alpha\beta}$ for $t \ge 0$ gives $(x^2)^{p/2} = (|x|^2)^{p/2} = |x|^{2 \cdot p/2} = |x|^p$.

### Clarkson's inequality for real numbers
Lean: `AnalysisBase.Lp.scalar_clarkson_p_ge_two`

For real $a, b$ and $p \ge 2$,
$$
|a + b|^p + |a - b|^p \le 2^{p - 1}\,\bigl(|a|^p + |b|^p\bigr).
$$

*Proof.* Put $s = p/2$, so $s \ge 1$. By Lemma 1, then superadditivity of $t \mapsto t^s$, then the identity $(a + b)^2 + (a - b)^2 = 2(a^2 + b^2)$,
$$
|a + b|^p + |a - b|^p = \bigl((a + b)^2\bigr)^s + \bigl((a - b)^2\bigr)^s \le \bigl((a + b)^2 + (a - b)^2\bigr)^s = 2^s\,(a^2 + b^2)^s.
$$
By the power mean inequality, $(a^2 + b^2)^s \le 2^{s - 1}\bigl((a^2)^s + (b^2)^s\bigr)$. Since $2^s \cdot 2^{s - 1} = 2^{2s - 1} = 2^{p - 1}$, and $(a^2)^s = |a|^p$ and $(b^2)^s = |b|^p$ by Lemma 1, the inequality follows.

### The same inequality in $[0, \infty]$
Lean: `AnalysisBase.Lp.enorm_clarkson_p_ge_two`

For real $x, y$ and $q \ge 2$, the inequality of Lemma 2 holds between the elements $|x + y|^q + |x - y|^q$ and $2^{q - 1}(|x|^q + |y|^q)$ of $[0, \infty]$.

*Proof.* Every term is a finite nonnegative real number, and the inclusion of $[0, \infty)$ in $[0, \infty]$ preserves sums, products, powers and order. So this is Lemma 2, read in $[0, \infty]$.

### Clarkson's inequality for functions
Lean: `AnalysisBase.Lp.eLpNorm_add_pow_add_eLpNorm_sub_pow_le`

Let $2 \le p < \infty$, and let $f, g$ be real-valued and almost everywhere strongly measurable. Then, in $[0, \infty]$,
$$
\Vert f + g \Vert_{L^p}^p + \Vert f - g \Vert_{L^p}^p \le 2^{p - 1}\,\bigl(\Vert f \Vert_{L^p}^p + \Vert g \Vert_{L^p}^p\bigr).
$$

*Proof.* The functions $f + g$ and $f - g$ are almost everywhere strongly measurable as well, so each of the four seminorms raised to the power $p$ is the integral of the $p$-th power of the absolute value. By additivity of the integral, the left side is $\int \bigl(|f + g|^p + |f - g|^p\bigr)\, d\mu$, and since $2^{p - 1}$ is finite, the right side is $\int 2^{p - 1}\bigl(|f|^p + |g|^p\bigr)\, d\mu$. Lemma 3, applied at each point to $x = f(\cdot)$ and $y = g(\cdot)$, compares the integrands everywhere, and monotonicity of the integral concludes.

## Proof

Let $F, G \in L^p(\mu)$, represented by $f$ and $g$, and let $q \ge 2$ be the real number $p$. Lemma 4 applies to $f$ and $g$. Since the representatives of $F + G$ and $F - G$ agree almost everywhere with $f + g$ and $f - g$, and the seminorm doesn't see a change on a null set, Lemma 4 reads
$$
\Vert F + G \Vert^q + \Vert F - G \Vert^q \le 2^{q - 1}\,\bigl(\Vert F \Vert^q + \Vert G \Vert^q\bigr)
$$
in $[0, \infty]$, where each norm of an element of $L^p$ is the finite seminorm of its representative. Every term is a finite nonnegative real number, so, as in the proof of Lemma 3, the same inequality holds between real numbers, which is the theorem.
