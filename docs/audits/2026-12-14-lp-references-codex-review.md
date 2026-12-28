Checked 108 notes and 122 References lines; dispute 27 lines in 24 notes, plus Fidelity prose in 11 notes (33 distinct notes disputed overall).

All page numbers below are printed page numbers. I compared the Statement and generated Lean signature with the local holdings, inspecting rendered page images for formulas. Existing anchors were not re-audited. Every project-lemma reference is labeled variant. Suggested lines below are proposals only; no source note was changed.

## Caratheodory-Infimum-Measurable

> - [@Ekeland, Theorem 1.2 and Corollary 1.1, pp. 236-237] variant: the book proves that a normal integrand on Omega x B, B compact in R^p, has a measurable minimizer, and notes on p. 237 that the minimum value is measurable. Here the base is an arbitrary measurable space, f is real-valued and defined and Carathéodory (measurable in x, continuous in y) at every point with no null set or change of representative, and C is any nonempty compact set; the book assumes only lower semicontinuity, a.e. in x, and extended-real values. Anchor: "Let B be a compact subset".

The minimum-value consequence is not Corollary 1.1. On printed p. 237, the unnumbered paragraph immediately after Theorem 1.2 says that the minimum-value mapping “is measurable”; Corollary 1.1 instead selects from a Borel set with almost everywhere nonempty closed sections. Cite the theorem and its unnumbered consequence. The deviations should also identify the source’s open Euclidean base with Lebesgue measure (p. 231). [Theorem, p. 236](pages/k-236.png), [consequence, p. 237](pages/k-237.png).

**Suggested replacement:**

- [@Ekeland, Theorem 1.2 and the unnumbered consequence following its proof, pp. 236-237] variant: the book gives a measurable minimizer for a normal integrand on an open set Omega in R^n with Lebesgue measure and a compact parameter set B in R^p, and then deduces measurability of the minimum value. Its values are extended real and its normality hypotheses hold only a.e. in the base. Ours uses an arbitrary measurable base, a real-valued function on X x R^m with measurable sections and continuous parameter sections at every point, and a nonempty compact C; measurability and minimization concern the original function at every base point. Anchor: "Let B be a compact subset".

## Caratheodory-Jointly-Measurable

> - [@Ekeland, Definition 1.2 and Proposition 1.1, p. 234] variant: the book proves that every Carathéodory function (continuous in the second variable for almost every x, measurable in the first) is a normal integrand, i.e. agrees a.e. with a jointly Borel function; it does not state joint measurability of the function itself. Ours: arbitrary measurable base, continuity and measurability at every point, conclusion is joint measurability of f itself for the product sigma-algebra, no representative change. Anchor: "is a normal integrand".

The relation is reasonable, but the line omits two material restrictions: real rather than extended-real values, and the whole Euclidean parameter space rather than an arbitrary Borel parameter set. Definition 1.2 explicitly prints B Borel in R^p and target R-bar on p. 234; the base is open in R^n with Lebesgue measure (p. 231). [Image](pages/k-234.png).

**Suggested replacement:**

- [@Ekeland, Definition 1.2 and Proposition 1.1, p. 234] variant: the book proves that a Carathéodory function on Omega x B is a normal integrand, where Omega is open in R^n with Lebesgue measure, B is Borel in R^p, values are extended real, sections are Lebesgue measurable, and parameter sections are continuous a.e. Ours uses any measurable base, the whole parameter space R^m, real values, and measurable/continuous sections at every point; it concludes joint measurability of f itself for the product sigma-algebra rather than agreement a.e. with a jointly Borel representative. Anchor: "is a normal integrand".

## Convolution-Uniform-Convergence-On-Compacts

> - [@brezisFunctionalAnalysisSobolev2010, Proposition 4.21, p. 108] generalized: the book has mollifiers with $\operatorname{supp} \rho_n \subset B(0, 1/n)$, $n \ge 1$, and ours has $\rho_n$ supported in the closed ball of radius $1/(n+1)$ for $n \ge 0$, which is a reindexing and a slightly weaker support condition; ours also states that $\rho_n \star f$ is smooth (Proposition 4.20, p. 107) and gives the explicit $\varepsilon$-$N$ form. Anchor: "uniformly on compact".

The claimed weaker support condition is false. The rendered definition on printed p. 108 has an overline over B(0,1/n): Brezis already uses the closed ball. Only the index changes. The additional smoothness conclusion can still justify “generalized” relative to Proposition 4.21 alone. [Image](pages/b-108.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Proposition 4.21, p. 108] generalized: the book uses smooth nonnegative normalized mollifiers with $\operatorname{supp}\rho_n\subset\overline{B(0,1/n)}$, $n\ge1$; ours uses the identical support condition after reindexing by $n+1$. Ours also states smoothness of $\rho_n\star f$ (Proposition 4.20, p. 107) and spells out the equivalent epsilon-N formulation of uniform convergence on compact sets. Anchor: "uniformly on compact".

## Dominated-Convergence-Variable-Dominators

> - [@evansgariepy2015, Theorem 1.20, p. 28] generalized: ours is on an arbitrary measure space with real-valued `f_k`, `g_k` and a.e. strongly measurable `f_k`; domination `|f_k| <= g_k` is a.e.; measurability and integrability of the limit `f_0` are deduced rather than assumed. Anchor: "Variant of Dominated Convergence".

Theorem 1.20 assumes f and f_k are measurable, not that f is summable; summability is assumed only for g and g_k. Thus “integrability ... deduced rather than assumed” falsely attributes an extra assumption to the book. Also the book already works on an arbitrary set X with a measure (p. 24), and permits extended-real functions; real-valued functions are a restriction, not an enlargement of that setting. [Theorem image](pages/e-28.png), [standing setting](pages/e-24.png).

**Suggested replacement:**

- [@evansgariepy2015, Theorem 1.20, p. 28] variant: the book works with a measure on an arbitrary set X, extended-real measurable f and f_k, summable g and g_k, and pointwise domination. Ours uses real-valued functions on any measure space, assumes only a.e. strong measurability of f_k and a.e. domination, and imposes no separate measurability assumption on the limit. Both versions deduce, rather than assume, integrability of the dominated limit and conclude that the integral of |f_k-f| tends to zero. Anchor: "Variant of Dominated Convergence".

## Egorov-Theorem

> - [@brezisFunctionalAnalysisSobolev2010, Theorem 4.29, p. 115] generalized: Brezis assumes a $\sigma$-finite measure (Chapter 4 standing assumption) and a limit that is finite almost everywhere without a measurability hypothesis; this note takes real-valued functions on a finite measure space with $g$ strongly measurable (an unused hypothesis), and concludes $\mu(T)\le\varepsilon$ where Brezis has $<\varepsilon$, equivalent since $\varepsilon$ is arbitrary. Anchor: "measure space with finite measure".

This is not a generalization. Theorem 4.29 itself begins “measure space with finite measure”; sigma-finiteness is automatic. Ours additionally requires the everywhere real limit g to be measurable. The strict/non-strict tolerance change is equivalent, as the line correctly notes. [Image](pages/b-115.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.29, p. 115] restricted: both statements are on an arbitrary finite measure space, so the Chapter 4 sigma-finiteness assumption adds no restriction. Ours uses everywhere real-valued measurable f_n and explicitly assumes g measurable, whereas Brezis assumes only an a.e. finite limit. The exceptional set is measured by $\mu(T)\le\varepsilon$ rather than $<\varepsilon$, an equivalent formulation because every positive tolerance is allowed. Anchor: "measure space with finite measure".

> - [@Bog07, Vol. I, Theorem 2.2.1, p. 110] variant: Bogachev's functions are $\mu$-measurable (measurable in the completion) with a finite limit almost everywhere and a set with $\mu(X\setminus X_\varepsilon)<\varepsilon$; this note uses measurable real-valued functions defined everywhere, no completeness, and $\mu(T)\le\varepsilon$. Anchor: "with a finite nonnegative measure".

The listed changes only restrict the source hypotheses. Bogachev already permits an incomplete measure and explicitly obtains X_epsilon in the original sigma-algebra, not just its completion. There is no competing enlargement to justify “variant”. [Image](pages/v-110.png).

**Suggested replacement:**

- [@Bog07, Vol. I, Theorem 2.2.1, p. 110] restricted: Bogachev allows completion-measurable functions with an a.e. finite limit on an arbitrary finite measure space, without assuming completeness, and obtains $X_\varepsilon$ in the original sigma-algebra. Ours assumes everywhere real-valued functions measurable for that original sigma-algebra, including the limit. Replacing $\mu(X\setminus X_\varepsilon)<\varepsilon$ by $\mu(T)\le\varepsilon$ is equivalent. Anchor: "with a finite nonnegative measure".

> - [@evansgariepy2015, Theorem 1.16, p. 23] restricted: Evans and Gariepy treat $\mathbb{R}^m$-valued $\mu$-measurable functions on $\mathbb{R}^n$, convergence on a measurable subset $A$ of finite measure, and $\mu(A\setminus B)<\varepsilon$; this note takes scalar values on an arbitrary finite measure space and $\mu(T)\le\varepsilon$. Anchor: "Egoroff".

The scalar-valued restriction goes in one direction, but replacing a measure on R^n by an arbitrary finite measure space goes in the other. As stated, this is not simply a special case of the printed theorem. The additional measurability hypothesis on the limit should also be disclosed. [Image](pages/e-23.png).

**Suggested replacement:**

- [@evansgariepy2015, Theorem 1.16, p. 23] variant: Evans–Gariepy treat R^m-valued measure-measurable f_k on R^n, convergence to f on a measure-measurable subset A of finite measure, and a good subset B with $\mu(A\setminus B)<\varepsilon$. Ours broadens the base to any finite measure space but restricts values to R, assumes f_n and g measurable for the given sigma-algebra, and obtains a measurable exceptional set with measure at most epsilon; the tolerance change is equivalent. Anchor: "Egoroff".

## Hardy-Littlewood-Strong-Type

> - [@FollandRealAnalysis, Corollary 6.35, p. 206] variant: Folland states $\Vert Hf\Vert_p\le C_n\frac{p}{p-1}\Vert f\Vert_p$ for $1<p<\infty$ with $C_n$ depending only on the dimension and $H$ taken over open balls and all real radii; this note takes closed balls and positive rational radii, covers $p=\infty$ as well, and asserts only some constant $C(p,d)>0$, so the explicit dependence on $p$ is not recorded. Anchor: "There is a constant".

The deviations omit the restriction to real-valued input functions. Folland’s L^p functions are complex-valued; in this same differentiation development the proof of Theorem 3.20 explicitly takes c in C (p. 98). The Lean signature requires f : R^d -> R. Keep “variant”, but disclose the scalar restriction. [Complex-valued setting](pages/f-98.png).

**Suggested replacement:**

- [@FollandRealAnalysis, Corollary 6.35, p. 206] variant: Folland states $\Vert Hf\Vert_p\le C_n\frac{p}{p-1}\Vert f\Vert_p$ for $1<p<\infty$ with $C_n$ depending only on the dimension and $H$ taken over open balls and all real radii; this note takes closed balls and positive rational radii, covers $p=\infty$ as well, and asserts only some constant $C(p,d)>0$, so the explicit dependence on $p$ is not recorded. Folland allows complex-valued f, whereas ours takes real-valued f. Anchor: "There is a constant".

## Hardy-Littlewood-Weak-Type

> - [@FollandRealAnalysis, Theorem 3.17, p. 96] variant: Folland states the weak $(1,1)$ estimate for the centered maximal function over open balls with an unspecified constant $C$ depending only on the dimension; this note uses closed balls with positive rational radii, the constant $5^d$, all $t\in[0,\infty]$, and adds almost everywhere strong measurability of $Mf$. Anchor: "The Maximal Theorem".

The deviations omit the restriction to real-valued input functions. Folland’s L^p functions are complex-valued; in this same differentiation development the proof of Theorem 3.20 explicitly takes c in C (p. 98). The Lean signature requires f : R^d -> R. Keep “variant”, but disclose the scalar restriction. [Complex-valued setting](pages/f-98.png).

**Suggested replacement:**

- [@FollandRealAnalysis, Theorem 3.17, p. 96] variant: Folland states the weak $(1,1)$ estimate for the centered maximal function over open balls with an unspecified constant $C$ depending only on the dimension; this note uses closed balls with positive rational radii, the constant $5^d$, all $t\in[0,\infty]$, and adds almost everywhere strong measurability of $Mf$. Folland allows complex-valued f, whereas ours takes real-valued f. Anchor: "The Maximal Theorem".

## Holder-Inequality

> - [@brezisFunctionalAnalysisSobolev2010, Theorem 4.6, p. 92] generalized: the book proves $\Vert fg\Vert_1 \le \Vert f\Vert_p \Vert g\Vert_{p'}$ for $f \in L^p$, $g \in L^{p'}$; ours has any output exponent $r$ with $1/p + 1/q = 1/r$, vector values in a normed space, extended-valued norms in $[0, \infty]$, and no membership hypotheses. Anchor: "Hölder's inequality".

The line overlooks a restriction in the other direction: Brezis’s statement is on the general sigma-finite measure space of Chapter 4 (p. 89), whereas this Lean declaration fixes Lebesgue measure restricted to a subset of R^d. Vector targets and extended norms broaden the function/exponent part, but do not cover the book’s arbitrary measure spaces. For the second citation, ours also states only two factors, whereas Remark 2 states an arbitrary finite product. [Theorem](pages/b-92.png), [remark](pages/b-93.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.6, p. 92] variant: the book proves $\Vert fg\Vert_1 \le \Vert f\Vert_p \Vert g\Vert_{p'}$ for $f \in L^p$, $g \in L^{p'}$; ours has any output exponent $r$ with $1/p + 1/q = 1/r$, vector values in a normed space, extended-valued norms in $[0, \infty]$, and no membership hypotheses. The book works on an arbitrary sigma-finite measure space; ours fixes Lebesgue measure restricted to an arbitrary (not necessarily measurable) subset of R^d. These changes go in opposite directions. Anchor: "Hölder's inequality".

> - [@brezisFunctionalAnalysisSobolev2010, Remark 2, p. 93] generalized: the book extends Hölder to $\sum 1/p_i = 1/p \le 1$ with $f_i \in L^{p_i}$; ours is the two-factor case with real scalar times vector, no integrability assumption, and norms valued in $[0, \infty]$. Anchor: "extension of Hölder's inequality".

The line overlooks a restriction in the other direction: Brezis’s statement is on the general sigma-finite measure space of Chapter 4 (p. 89), whereas this Lean declaration fixes Lebesgue measure restricted to a subset of R^d. Vector targets and extended norms broaden the function/exponent part, but do not cover the book’s arbitrary measure spaces. For the second citation, ours also states only two factors, whereas Remark 2 states an arbitrary finite product. [Theorem](pages/b-92.png), [remark](pages/b-93.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Remark 2, p. 93] variant: the book extends Hölder to $\sum 1/p_i = 1/p \le 1$ with $f_i \in L^{p_i}$; ours is the two-factor case with real scalar times vector, no integrability assumption, and norms valued in $[0, \infty]$. The book works on an arbitrary sigma-finite measure space; ours fixes Lebesgue measure restricted to an arbitrary (not necessarily measurable) subset of R^d. These changes go in opposite directions. Anchor: "extension of Hölder's inequality".

## Integrable-Mfg-Segment-Majorant

> - [@gomesExistenceStructureFirstOrder2026, Proposition 3.1, proof, well-definedness, p. 23] variant: the paper checks, by Hölder's inequality with exponents summing to one, that each term of $\langle A[\mu,\upsilon],(\eta,\nu)\rangle$ is finite on a finite-measure cylinder with $H$ satisfying the growth bounds; this note proves integrability of the explicit candidate majorant on an arbitrary measure space with signed density fields, and does not state the pointwise domination of $H$ or $D_pH$ by it. Anchor: "Each of the three resulting terms is integrable".

The nearest printed step is later on the same page, in the hemicontinuity proof. It sets (mu_lambda,v_lambda)=(1-lambda)(mu_bar,v_bar)+lambda(mu,v), uses |Dv_lambda| <= |Dv_bar|+|Dv| and mu_lambda <= mu_bar+mu, and says these provide a “fixed integrable majorant”. That is much closer to the two-endpoint P and M in this note than the earlier well-definedness calculation. [Image, bottom of proof](pages/p-23.png).

**Suggested replacement:**

- [@gomesExistenceStructureFirstOrder2026, Proposition 3.1, proof, hemicontinuity paragraph, p. 23] variant: the paper uses the growth bounds (2.7) and (2.4), the segment estimates for Dv_lambda and mu_lambda, and a fixed integrable majorant to apply dominated convergence. Ours isolates integrability of the explicit sum-of-endpoint-norms majorant on any measure space, with normed-group momentum/test fields and signed real density fields; it does not assert domination of a particular Hamiltonian or flux, or hemicontinuity. Anchor: "Finally, we prove hemicontinuity".

## Lp-Intermediate-Convergence

> - [@brezisFunctionalAnalysisSobolev2010, Exercise 4.5, part 3, p. 119] variant: the exercise has f_n in L^p ∩ L^q, f in L^p, ‖f_n‖_q ≤ C and concludes f ∈ L^r and f_n → f in L^r for r between p and q, r ≠ q, with q on either side of p; ours (letters exchanged) covers only p ≤ q < r ≤ ∞, assumes the bound ‖g‖_r ≤ C for the limit rather than deducing it, and takes values in a normed abelian group with no σ-finiteness. Anchor: "Let 1 ≤ p < ∞ and 1 ≤ q ≤ ∞".

The exercise’s conclusion is misstated: printed p. 119 says “f ∈ L^q(Omega)” and then convergence in each intermediate L^r with r != q. The reference says only f ∈ L^r. This matters because endpoint membership of the limit is one of the conclusions that ours assumes in advance. [Image](pages/b-119.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.5, part 3, p. 119] variant: the exercise assumes f_n in L^p intersect L^q, f in L^p, convergence in L^p and a uniform L^q bound, and concludes f in the endpoint L^q as well as convergence in every intermediate L^r with r != q. Its q can be on either side of p. With letters exchanged, ours covers only p <= q < r <= infinity, assumes the limit bound in L^r instead of deriving endpoint membership/boundedness, and allows normed abelian group values and any measure rather than real values and the book’s sigma-finite setting. Anchor: "Let 1 ≤ p < ∞ and 1 ≤ q ≤ ∞".

## Marcinkiewicz-Interpolation-Theorem

> - [@FollandRealAnalysis, Theorem 6.28 with its proof, pp. 203-205] exact: the same statement as Theorem 6.28 (arbitrary measure spaces, $p_j \le q_j$, $q_0 \ne q_1$, the dependence of $B_p$ and its endpoint behaviour). Conventions: $T$ is a map on functions, with sublinearity and measurability asked on $L^{p_0} + L^{p_1}$ and almost everywhere, the constant is indexed by $t$ rather than by $p$, scalars are real or complex, and the two printed explicit constants (for $q_0, q_1 < \infty$ and for Case I, $p_1 = q_1 = \infty$, p. 205) are separate Lean statements. Anchor: "The Marcinkiewicz Interpolation Theorem".

The main theorem matches, but the line claims the entire note (including its two extra statements) is exact. Its Case I statement explicitly drops positive homogeneity. Folland assumes a sublinear operator, whose definition on p. 202 includes |T(cf)| = c|Tf|, c>0; Case I on p. 205 remains under that hypothesis. This is a material strengthening and is acknowledged in the note’s own Fidelity table, but omitted here. [Definition](pages/f-202.png), [Case I](pages/f-205.png).

**Suggested replacement:**

- [@FollandRealAnalysis, Theorem 6.28 with its proof, pp. 203-205] generalized: the main theorem matches Theorem 6.28 on arbitrary measure spaces, including $p_j\le q_j$, $q_0\ne q_1$, uniform dependence of the bound and endpoint behavior; the bound is indexed by t, and inputs/outputs are real or complex representatives with a.e. hypotheses on $L^{p_0}+L^{p_1}$. The note also states the two explicit constants from p. 205. Its separate Case I result, $p_1=q_1=\infty$, drops positive homogeneity and requires only subadditivity and measurability, strengthening the printed result’s sublinear hypothesis. Anchor: "The Marcinkiewicz Interpolation Theorem".

## Marcinkiewicz-Interpolation

> - [@FollandRealAnalysis, Theorem 6.28, p. 203] restricted: only the diagonal case $q_j = p_j$ with $1 \le p_0 < p < p_1 < \infty$ (no endpoint $p_1 = \infty$, no off-diagonal exponents, no $p_0 = p_1$), on one s-finite measure space and not two arbitrary ones. It takes a.e. strong measurability of $Tf$ as a hypothesis and writes the weak-type bound inline. The explicit constant is the one this proof gives in the diagonal case, stated without the factors $(p_j/p)^{q_j/p_j}$ of the constant that Folland prints on p. 205. Anchor: "The Marcinkiewicz Interpolation Theorem".

“Restricted” misses substantial relaxations: T need not be positively homogeneous, subadditivity is only required for one low/high endpoint decomposition, and its target is an arbitrary normed abelian group rather than the scalar field. Folland’s definition on p. 202 requires both full subadditivity and positive homogeneity. The smaller exponent/base-space range and these weaker operator hypotheses point in opposite directions. [Definition](pages/f-202.png), [constant](pages/f-205.png).

**Suggested replacement:**

- [@FollandRealAnalysis, Theorem 6.28, p. 203] variant: ours keeps only diagonal finite exponents $1\le p_0<p<p_1<\infty$ on one s-finite measure space, with real inputs but values in any normed abelian group. It requires subadditivity only for an $L^{p_1}+L^{p_0}$ decomposition, drops positive homogeneity, permits zero endpoint constants, and assumes a.e. strong measurability of Tf separately. Folland uses two arbitrary measure spaces and a scalar sublinear operator. Our explicit constant is $(2^p p(A_0^{p_0}/(p-p_0)+A_1^{p_1}/(p_1-p)))^{1/p}$, rather than the expression with factors $(p_j/p)^{q_j/p_j}$ printed on p. 205. Anchor: "The Marcinkiewicz Interpolation Theorem".

## Mollifier-Tendsto-Lp

> - [@brezisFunctionalAnalysisSobolev2010, Theorem 4.22, p. 109] variant: Brezis proves only the fourth conclusion, $\rho_n \star f \to f$ in $L^p(\mathbb{R}^N)$ for $1 \le p < \infty$, for a sequence of mollifiers as defined on p. 108 ($\rho_n \in C_c^\infty$, $\operatorname{supp}\rho_n \subset B(0, 1/n)$, $\int\rho_n = 1$, $\rho_n \ge 0$, indexed from $n \ge 1$); here the sequence is indexed from $0$ with support in $\overline{B(0, 1/(n+1))}$, and the note adds smoothness of $\rho_n \star f$ (his Proposition 4.20, p. 107, for $C_c^\infty$ kernels and locally integrable functions) and $\Vert \rho_n \star f\Vert_p \le \Vert f\Vert_p$ (his Theorem 4.15, p. 104, with $\Vert\rho_n\Vert_1 = 1$). Anchor: "Assume f".

Brezis’s mollifier definition on p. 108 uses the closed ball (visible overline), not the open ball. After reindexing, the hypotheses coincide. Ours includes the whole convergence conclusion of Theorem 4.22 and adds smoothness, membership and the contraction bound; under the brief’s containment rule that is “generalized”, rather than “variant”. [Definition](pages/b-108.png), [theorem](pages/b-109.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.22, p. 109] generalized: the mollifier assumptions are the same after reindexing: Brezis uses $n\ge1$ and $\operatorname{supp}\rho_n\subset\overline{B(0,1/n)}$, ours $n\ge0$ and the closed ball of radius $1/(n+1)$. Both cover $1\le p<\infty$. Ours includes the printed L^p convergence and additionally states smoothness (Proposition 4.20, p. 107), L^p membership and $\|\rho_n\star f\|_p\le\|f\|_p$ (Theorem 4.15, p. 104, using $\|\rho_n\|_1=1$). Anchor: "Assume f".

## Nemytskii-Lp

> - [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes that the superposition operator already maps L^p(Omega;E) into L^r(Omega;F) and proves norm continuity; it does not prove the mapping property, which it attributes to Krasnosel'skii. Ours proves that mapping property from a growth bound |H| <= a + C|v|^(r/s), on any measure space, real values and E any normed abelian group. Anchor: "following result of Krasnoselski".

The printed attribution to Krasnoselski is of the continuity result: “We shall frequently make use of the following result of Krasnoselski”, followed by a proposition assuming the mapping property. This page does not attribute a growth-bound-to-mapping theorem to him. The reference should not turn that into a checked source claim for the mapping property. [Image](pages/k-77.png).

**Suggested replacement:**

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the printed proposition, attributed to Krasnoselski, assumes a Carathéodory superposition operator already maps L^p(Omega;E) into L^r(Omega;F), for finite exponents at least one, and proves norm continuity; it does not state a growth-bound criterion for the mapping property. Ours proves membership from |H| <= a + C|v|^(r/s), with a in L^s, finite r,s >= 1, a.e. section hypotheses, any measure space, real output and any normed abelian input group. The printed setting is Lebesgue measure on a Borel subset of R^n and Banach input/output spaces. Anchor: "following result of Krasnoselski".

## Nemytskii-Mixed-Lp

> - [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes the superposition operator already maps L^p into L^r (1 <= p, r < infinity) and proves norm continuity; it has no growth bound and one input. Ours proves the mapping property (membership in L^s) from a two-exponent growth bound with two inputs, an arbitrary measure space and normed abelian groups, and also covers s = infinity. Anchor: "following result of Krasnoselski".

The line mentions the infinity endpoint but omits the other material exponent change: the input exponents as and bs may lie below 1 (only a,b>0 and s>=1 are required). The source explicitly requires both Lp exponents to be at least 1. The printed conditions are on p. 77. [Image](pages/k-77.png).

**Suggested replacement:**

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes an already-defined mapping L^p(Omega;E) -> L^r(Omega;F), with Banach spaces, Lebesgue measure on a Borel Euclidean base and 1 <= p,r < infinity, and proves continuity. Ours instead proves membership in L^s from a growth bound C(||P||^a + |M|^b + g), with g in L^s, on any measure space; a,b>0, 1<=s<=infinity, and the input exponents as,bs may be below 1. The momentum input is a normed abelian group and the output is real. Section measurability, joint continuity and growth hold a.e. in the base. At s=infinity both input exponents are infinity; no operator-continuity conclusion is asserted. Anchor: "following result of Krasnoselski".

## Nemytskii-Mixed-Nonneg-Continuous

> - [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the printed statement is a different theorem. It assumes that the superposition operator of a Carathéodory map on a Borel subset of R^n between Banach spaces already maps L^p into L^r (1 <= p, r < infinity) and concludes norm continuity; it has no growth bound, one input and one exponent pair. Ours has a growth bound with two inputs and two exponents, an arbitrary measure space and normed abelian groups. Anchor: "following result of Krasnoselski".

The reference omits the defining restriction/relaxation of this nonnegative-density theorem: the inputs M_n and M_0 must be nonnegative a.e., while section measurability, joint continuity and growth are required only for m>=0. Ekeland–Temam’s proposition instead takes a Carathéodory map on a whole Banach input space. This is substantive, especially for integrands with no continuous extension to negative densities. [Image](pages/k-77.png).

**Suggested replacement:**

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book proves continuity of a superposition operator already mapping L^p into L^r for finite p,r>=1, on a Borel Euclidean base with Lebesgue measure and Banach input/output spaces. Ours assumes a two-power growth bound with an L^s envelope, on any measure space, for momentum values in a normed abelian group and real outputs. It gives sequential continuity from L^(as) x L^(bs) to L^s with finite s,as,bs>=1. Density inputs and their limit are nonnegative a.e.; measurability, joint continuity and growth are imposed only on E x [0,infinity), a.e. in the base. This is a project lemma, not a printed theorem. Anchor: "following result of Krasnoselski".

## Nemytskii-Mixed-Nonneg-Lp

> - [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes the superposition operator already maps L^p into L^r (1 <= p, r < infinity) and proves norm continuity; it has no growth bound and one input. Ours proves the mapping property (membership in L^s) from a two-exponent growth bound with two inputs, an arbitrary measure space and normed abelian groups, and also covers s = infinity. Anchor: "following result of Krasnoselski".

The line mentions the infinity endpoint but omits the other material exponent change: the input exponents as and bs may lie below 1 (only a,b>0 and s>=1 are required). The source explicitly requires both Lp exponents to be at least 1. It also omits that the density input is nonnegative a.e. and that continuity, measurability and growth are required only on E x [0,infinity), rather than on a Banach input space. The printed conditions are on p. 77. [Image](pages/k-77.png).

**Suggested replacement:**

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes an already-defined mapping L^p(Omega;E) -> L^r(Omega;F), with Banach spaces, Lebesgue measure on a Borel Euclidean base and 1 <= p,r < infinity, and proves continuity. Ours instead proves membership in L^s from a growth bound C(||P||^a + M^b + g), with g in L^s, on any measure space; a,b>0, 1<=s<=infinity, and the input exponents as,bs may be below 1. The momentum input is a normed abelian group and the output is real. The density M is nonnegative a.e.; section measurability, joint continuity and growth are required only on E x [0,infinity), a.e. in the base. At s=infinity both input exponents are infinity; no operator-continuity conclusion is asserted. Anchor: "following result of Krasnoselski".

## Nemytskii-Mixed-Nonneg-Vec-Continuous

> - [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the printed statement is a different theorem. It assumes that the superposition operator of a Carathéodory map on a Borel subset of R^n between Banach spaces already maps L^p into L^r (1 <= p, r < infinity) and concludes norm continuity; it has no growth bound, one input and one exponent pair. Ours has a growth bound with two inputs and two exponents, an arbitrary measure space and normed abelian groups. Anchor: "following result of Krasnoselski".

The reference omits the defining restriction/relaxation of this nonnegative-density theorem: the inputs M_n and M_0 must be nonnegative a.e., while section measurability, joint continuity and growth are required only for m>=0. Ekeland–Temam’s proposition instead takes a Carathéodory map on a whole Banach input space. This is substantive, especially for integrands with no continuous extension to negative densities. [Image](pages/k-77.png).

**Suggested replacement:**

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book proves continuity of a superposition operator already mapping L^p into L^r for finite p,r>=1, on a Borel Euclidean base with Lebesgue measure and Banach input/output spaces. Ours assumes a two-power growth bound with an L^s envelope, on any measure space, for momentum values in a normed abelian group and outputs in any normed abelian group. It gives sequential continuity from L^(as) x L^(bs) to L^s with finite s,as,bs>=1. Density inputs and their limit are nonnegative a.e.; measurability, joint continuity and growth are imposed only on E x [0,infinity), a.e. in the base. This is a project lemma, not a printed theorem. Anchor: "following result of Krasnoselski".

## Nemytskii-Mixed-Nonneg-Vec-Lp

> - [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes the superposition operator already maps L^p into L^r (1 <= p, r < infinity) and proves norm continuity; it has no growth bound and one input. Ours proves the mapping property (membership in L^s) from a two-exponent growth bound with two inputs, an arbitrary measure space and normed abelian groups, and also covers s = infinity. Anchor: "following result of Krasnoselski".

The line mentions the infinity endpoint but omits the other material exponent change: the input exponents as and bs may lie below 1 (only a,b>0 and s>=1 are required). The source explicitly requires both Lp exponents to be at least 1. It also omits that the density input is nonnegative a.e. and that continuity, measurability and growth are required only on E x [0,infinity), rather than on a Banach input space. The printed conditions are on p. 77. [Image](pages/k-77.png).

**Suggested replacement:**

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes an already-defined mapping L^p(Omega;E) -> L^r(Omega;F), with Banach spaces, Lebesgue measure on a Borel Euclidean base and 1 <= p,r < infinity, and proves continuity. Ours instead proves membership in L^s from a growth bound C(||P||^a + M^b + g), with g in L^s, on any measure space; a,b>0, 1<=s<=infinity, and the input exponents as,bs may be below 1. The momentum input is a normed abelian group and the output is any normed abelian group. The density M is nonnegative a.e.; section measurability, joint continuity and growth are required only on E x [0,infinity), a.e. in the base. At s=infinity both input exponents are infinity; no operator-continuity conclusion is asserted. Anchor: "following result of Krasnoselski".

## Nemytskii-Mixed-Vec-Lp

> - [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes the superposition operator already maps L^p into L^r (1 <= p, r < infinity) and proves norm continuity; it has no growth bound and one input. Ours proves the mapping property (membership in L^s) from a two-exponent growth bound with two inputs, an arbitrary measure space and normed abelian groups, and also covers s = infinity. Anchor: "following result of Krasnoselski".

The line mentions the infinity endpoint but omits the other material exponent change: the input exponents as and bs may lie below 1 (only a,b>0 and s>=1 are required). The source explicitly requires both Lp exponents to be at least 1. The printed conditions are on p. 77. [Image](pages/k-77.png).

**Suggested replacement:**

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes an already-defined mapping L^p(Omega;E) -> L^r(Omega;F), with Banach spaces, Lebesgue measure on a Borel Euclidean base and 1 <= p,r < infinity, and proves continuity. Ours instead proves membership in L^s from a growth bound C(||P||^a + |M|^b + g), with g in L^s, on any measure space; a,b>0, 1<=s<=infinity, and the input exponents as,bs may be below 1. The momentum input is a normed abelian group and the output is any normed abelian group. Section measurability, joint continuity and growth hold a.e. in the base. At s=infinity both input exponents are infinity; no operator-continuity conclusion is asserted. Anchor: "following result of Krasnoselski".

## Scorza-Dragoni

> - [@Ekeland, Scorza-Dragoni theorem, p. 235] restricted: the book states an equivalence (f is Carathéodory iff for every compact K in Omega and eps > 0 there is a compact K_eps in K with meas(K - K_eps) <= eps and f continuous on K_eps x B), for Omega open in R^n, B Borel in R^p, extended-real values and Lebesgue-measurable sections, continuous for a.e. x. Ours is only the direction to joint continuity, for real f on R^n x R^m with Borel sections and continuity at every x, Omega a Borel set of finite measure, with strict inequality and one compact set inside Omega. Anchor: "Scorza-Dragoni theorem".

The displayed conclusion is not just the compact-set direction of the source: it controls the loss from a possibly unbounded Borel set Omega of finite measure, while the book controls the loss from each compact K. The former follows using inner regularity in addition to the printed theorem. Under the brief’s rule that a consequence/different form is a variant, that should be the label, with the regularity step identified. The other restrictions are accurately listed. [Image](pages/k-235.png).

**Suggested replacement:**

- [@Ekeland, Scorza-Dragoni theorem, p. 235] variant: the book states the equivalence between the Carathéodory property and joint continuity on K_epsilon x B outside a small loss from each compact K in an open Euclidean base; values are extended real, B is Borel, sections are Lebesgue measurable and parameter sections are continuous a.e. Ours is the consequence obtained by first choosing a compact subset of a finite-measure Borel Omega by inner regularity, then applying the forward direction on that compact set. It uses real f on all R^n x R^m, Borel sections and continuity at every base point, and gives a compact K subset Omega with strict measure loss less than epsilon. Anchor: "Scorza-Dragoni theorem".

## Weighted-Ratio-Density-Lp-Bound

> - [@GPV, Lemma 4.24, p. 47] generalized: the book states $\int_{\mathbb{T}^d} \rho^q \le C \int \theta^p m + C \int m^r$ for a solution $m > 0$ of a Fokker-Planck equation (4.31), with $\rho = \theta m$, $q = pr/(r+p-1) > 1$ and $r > 1$, and $p$ introduced through $a \in (0,1)$ in (4.41) and (4.42). Ours is any measure space, with $p \ge 1$ and $r \ge 1$ (the endpoints $p = 1$, $r = 1$ are ours), $\theta \ge 0$ almost everywhere made explicit, constant $C = 1$, and a multiplicative Hölder bound in addition to the additive one. Anchor: "Let m solve (4.31), with m > 0".

The source hypotheses are incompletely reported. Lemma 4.24 requires not only m solving (4.31), but also rho solving (4.32) and assumption (4.33). All three are in the first two lines of the printed lemma. Ours discards those PDE/initial-data assumptions and keeps only the pointwise/integrability data; that is an important part of the generalization. [Image](pages/g-47.png).

**Suggested replacement:**

- [@GPV, Lemma 4.24, p. 47] generalized: the book assumes m>0 solves (4.31), rho solves (4.32), and (4.33), with theta=rho/m, r>1 and $q=pr/(r+p-1)>1$. It concludes the additive torus estimate with an unspecified C. Ours drops the PDE and initial-data assumptions, uses any measure space with m>0 and theta>=0 a.e. and integrable theta^p m and m^r, permits p,r>=1, proves integrability of (theta m)^q, and gives both the multiplicative Hölder estimate and the additive estimate with C=1. Anchor: "Let m solve (4.31), with m > 0".

## Young-Convolution-Euclidean

> - [@brezisFunctionalAnalysisSobolev2010, Theorem 4.15, p. 104] variant: his case $p = 1$ with $f \star g = \int f(x-y) g(y)\,dy$, so the roles of $f$ and $g$ are exchanged, for real functions. Anchor: "Theorem 4.15 (Young)".

The printed result is contained in ours: set our p=1, q=r equal to Brezis’s exponent and take the Banach target to be R. A change of integration variable y -> x-y converts the two convolution formulas; the functions’ roles and integrability assumptions do not need exchanging. Thus this is a generalization, not a non-containing variant. Theorem 4.15 already explicitly asserts a.e. integrability of the convolution integrand. [Image](pages/b-104.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.15, p. 104] generalized: this is the specialization of ours to p=1, q=r, real-valued g. Brezis already states a.e. integrability of the convolution integrand, L^q membership and the norm bound with constant 1. His formula $\int f(x-y)g(y)\,dy$ equals ours $\int f(y)g(x-y)\,dy$ by the substitution y -> x-y. Ours permits all Young exponent triples and real Banach-valued g. Anchor: "Theorem 4.15 (Young)".

## Young-Convolution-Inequality

> - [@brezisFunctionalAnalysisSobolev2010, Theorem 4.15, p. 104] variant: his case $p = 1$ on $\mathbb{R}^N$ for real functions, with the roles of $f$ and $g$ exchanged, proved through Tonelli and Fubini. Anchor: "Theorem 4.15 (Young)".

The printed result is contained in ours: set our p=1, q=r equal to Brezis’s exponent and take the Banach target to be R, and specialize the group/measure to Euclidean space/Lebesgue measure. A change of integration variable y -> x-y converts the two convolution formulas; the functions’ roles and integrability assumptions do not need exchanging. Thus this is a generalization, not a non-containing variant. Theorem 4.15 already explicitly asserts a.e. integrability of the convolution integrand. [Image](pages/b-104.png).

**Suggested replacement:**

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.15, p. 104] generalized: this is the specialization of ours to p=1, q=r, real-valued g and Euclidean space with Lebesgue measure. Brezis already states a.e. integrability of the convolution integrand, L^q membership and the norm bound with constant 1. His formula $\int f(x-y)g(y)\,dy$ equals ours $\int f(y)g(x-y)\,dy$ by the substitution y -> x-y. Ours permits all Young exponent triples and real Banach-valued g on a sigma-finite abelian measurable group with translation- and reflection-invariant measure. Anchor: "Theorem 4.15 (Young)".

## Fidelity disagreements

- **Lp-Dual-Separable**: The citation “Remark 10, printed p. 99” for nonseparability of L^infinity is wrong. It is **Remark 8, p. 103**, which says L^infinity “is not separable” except for finitely many atoms. Theorem 3.26 is correctly on p. 73. [Image](pages/b-103.png).

- **Lp-Duality-Finite-Measure, Lp-Duality-Sigma-Finite, Lp-Reflexive-Sigma-Finite, Lp-Reflexive**: The attribution of the large dual/nonreflexivity of L^infinity to **Remark 5, pp. 99–100** is wrong. Remark 5 on p. 99 identifies (L^1)* with L^infinity. The L^infinity nonreflexivity, strict containment of L^1 in its dual, and point-evaluation Hahn–Banach example are in **Section 4.3 C, p. 102**; the L^1 nonreflexivity used there is **Remark 6, p. 101**. [Image](pages/b-102.png).

- **Lp-Uniformly-Convex-Two, Lp-Uniformly-Convex**: “Remark 6, printed p. 95” is not a valid locator for the infinity endpoint discussion: p. 95 contains Theorem 4.10 and Clarkson’s first inequality, with no Remark 6. **Remark 6 is on p. 101 and concerns L^1 nonreflexivity**; L^infinity nonreflexivity is discussed on p. 102. The supplied direct counterexamples to uniform convexity can stand on their own. [p. 95](pages/b-95.png), [p. 101](pages/b-101.png).

- **Lp-Weak-Sequential-Compactness**: The cited **pp. 99–100** are not the L^infinity weak/weak-star discussion. Use **Section 4.3 C, pp. 101–102** for weak-star sequential compactness and L^infinity nonreflexivity. Theorem 3.18 is correctly on p. 69. [Image](pages/b-102.png).

- **Lp-Intermediate-Convergence**: The paraphrase of Exercise 4.5(3), p. 119, should say **f belongs to the endpoint L^q**, followed by convergence in each intermediate L^r, r != q. The exercise does not merely conclude f in L^r. This is also corrected in the reference finding above. [Image](pages/b-119.png).

- **Nemytskii-Linfty**: “The Carathéodory setting is introduced in §1.1, printed p. 76” is wrong. It is introduced in **§1.2, p. 77**, just above Proposition 1.1, with conditions (1.7) and (1.8). Page 76 contains L^p/Sobolev definitions. [Image](pages/k-77.png).

- **Marcinkiewicz-Interpolation-Theorem**: The blanket statement that all three targets are the printed theorem is too strong: the Fidelity table itself correctly notes that the third target omits positive homogeneity. Describe the main theorem as matching Folland and the Case I target as a strengthening. [Sublinearity definition](pages/f-202.png).

## Notes agreed with

AE-Norm-Convergence-Strong, Approx-Continuous-At, Approx-Differentiable-At, Approx-FDeriv-Unique, Approx-FDeriv-Zero-Of-Eq-Zero-AE, Approx-FDeriv-Zero-Set-NullMeasurable, Approx-FDeriv-Zero-Set, Brezis-Lieb, C0-Dual-Is-L1, Caratheodory-Measurable-Version, Clarkson-Second-Inequality, ConcaveOn-Log-Rpow, Convolution-Adjoint-Identity, Convolution-Compactness, Convolution-Essential-Support-Subset, Density-Power-Iterated-Holder-Interpolation, Density-Power-Lq-Holder-Interpolation, Dominated-Subsequence, Dunford-Pettis, Endpoint-Sequence-Spaces-Not-Reflexive, Essential-Support, Essential-Supremum-Countable-Subfamily-Real, Essential-Supremum-Countable-Subfamily, Essential-Supremum-Directed-Increasing, Essential-Supremum-Family-Exists, Euclidean-L1-Norming-Field, Has-Approx-FDeriv-At-Iff-Has-Approx-Limit, Has-Approx-FDeriv-At, Has-Approx-Limit, Hausdorff-Content-Zero, Hausdorff-Measure-Above-Dimension-Vanishes, Hausdorff-Measure-Zero-Is-Counting, Jacobian-Adjoint-Injective-Case, Jacobian-Adjoint-Surjective-Case, Kolmogorov-Riesz-Local, Kolmogorov-Riesz-Tight, Kolmogorov-Riesz, L1-Weak-AE-Strong, Lebesgue-Besicovitch-Closed-Balls, Lebesgue-Differentiation-Theorem, Lebesgue-Dominated-Convergence, Lebesgue-Points-Lp, Linear-Coarea-Formula-Euclidean, Linear-Coarea-Formula-Polar, Linear-Coarea-Formula, Linear-Coarea-Slice-Measurable-Euclidean, Linear-Coarea-Slice-Measurable, Linfty-Sequences-Not-Separable, Linfty-Weak-Star-Compactness, Lipschitz-Derivative-Zero-Set-Unrestricted, Lipschitz-Derivative-Zero-Set, Lipschitz-Extension-Into-Euclidean-Space, Log-Density-Lp-Split-Bound, Log-Inverse-Density-Sublevel-Lp-Bound, Lp-Limit-Dominated-AE-Subsequence, Lp-Norm-Distribution-Function, Lp-Subset-Weak-Lp, Lusin-Theorem, MemLp-Of-Mfg-Hamiltonian-Growth, MemLp-Smul-Of-Mfg-Drift-Growth, Nemytskii-Continuous, Nemytskii-Mixed-Continuous, Nemytskii-Mixed-Vec-Continuous, Nonnegative-Function-Indicator-Series, Norm-Inner-LpPairing-Le, Region-Under-Graph-Null-Measurable, Riesz-Thorin-Interpolation, Smooth-Compact-Support-Dense-Lp, Tendsto-In-Measure-Subsequence-AE, Uniform-Lp-Tails, Vallee-Poussin-Converse, Vallee-Poussin, Vitali-Convergence-Theorem, Weak-Limit-Of-AE-Limit, Weak-Limit-Of-L1-Limit.

The References lines in the following notes also pass; their only findings are in Fidelity above: Lp-Dual-Separable, Lp-Duality-Finite-Measure, Lp-Duality-Sigma-Finite, Lp-Reflexive-Sigma-Finite, Lp-Reflexive, Lp-Uniformly-Convex-Two, Lp-Uniformly-Convex, Lp-Weak-Sequential-Compactness, Nemytskii-Linfty.
