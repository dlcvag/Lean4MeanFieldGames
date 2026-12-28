# Fidelity comparison: Nemytskii-Mixed-Nonneg-Vec-Lp

Auditor: claude (Anthropic family). Revised on 5 December 2026 for the current statement, in which the exponent is `s : ℝ≥0∞` with `1 ≤ s` (branch `work/P-INFTY-NEMYTSKII`, head 2d3b07f0). This replaces my comparison of 22 November 2026, which failed the note because it left out the endpoint $s = \infty$, where the result holds, without a reason. The statement now includes that endpoint. The fingerprint is taken by the person recording this audit, not by me.

## Source premises, reconstructed before reading the note or the Lean

The note cites Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999). I read printed pp. 76 to 78 (PDF pp. 91 to 93, scanned images).

- Standing convention, printed p. 76: $L^\alpha(\Omega)$ is defined only for $1 \le \alpha < +\infty$, together with $L^\infty(\Omega)$, the essentially bounded functions with the essential supremum as norm. So the source's Lebesgue exponents range over $[1, \infty]$.
- Section IV.1.2, printed p. 77: $\Omega$ is an open subset of $\mathbb{R}^n$, and a Carathéodory mapping $g$ satisfies (1.7) $x \mapsto g(x, \xi)$ is measurable for every $\xi$, and (1.8) $\xi \mapsto g(x, \xi)$ is continuous for almost every $x$.
- Proposition IV.1.1, printed p. 77: $E$, $F$ Banach spaces, $\Omega$ a Borel subset of $\mathbb{R}^n$, $g : \Omega \times E \to F$ Carathéodory, with $x \mapsto g(x, u(x))$ measurable for every measurable $u$. If $G$ maps $L^p(\Omega; E)$ into $L^r(\Omega; F)$ with $1 \le p, r < \infty$, then $G$ is continuous in the norm topologies. The proof (pp. 77 to 78) extracts an a.e. convergent subsequence with an $L^p$ majorant and applies dominated convergence.

What the source does not print: any growth condition, any boundedness (membership) conclusion (the mapping property is a hypothesis of Proposition IV.1.1), two inputs with two exponents, a general measure space, or anything at $p$ or $r = \infty$. So this note's statement is not printed in the source. It is a project lemma, and I judge it by its mathematics with my own proof sketch below.

## Note against source

The Fidelity section says plainly that the result is a project lemma not printed in `literature/`, that the case $s = \infty$ is a project extension, and describes Proposition IV.1.1 accurately (Borel $\Omega \subset \mathbb{R}^n$, Banach $E, F$, mapping property assumed, no growth condition, norm continuity proved, only $1 \le p, r < \infty$, nothing about $s = \infty$). I checked each of these claims against the page image of p. 77. The front matter carries the tag `project-lemma`. This meets the project-lemma rule of plan.md section 7.

## Note against Lean

The Statement says: $(\Omega, \mu)$ a measure space; $E, V$ normed abelian groups; $x \mapsto F(x,p,m)$ a.e. strongly measurable for every $p$ and every $m \ge 0$; $(p,m) \mapsto F(x,p,m)$ continuous on $E \times [0,\infty)$ for a.e. $x$; $a, b > 0$; $s \in [1, \infty]$; $g \in L^s(\mu)$; $C \in \mathbb{R}$; the growth bound $\Vert F(x,p,m)\Vert \le C(\Vert p\Vert^a + m^b + g(x))$ for all $p$, all $m \ge 0$ and a.e. $x$; conclusion: for every $P \in L^{as}(\mu;E)$ and $M \in L^{bs}(\mu)$ with $M \ge 0$ a.e., $x \mapsto F(x,P(x),M(x)) \in L^s(\mu;V)$; at $s = \infty$ also $as = bs = \infty$. The Lean declaration `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg_vec` agrees binder by binder: `s : ℝ≥0∞` with `hs : 1 ≤ s` is $s \in [1,\infty]$; `hg : MemLp g s μ`; `hP : MemLp P (ENNReal.ofReal a * s) μ` is $P \in L^{as}$ (for finite $s = $ `ofReal s'`, `ofReal a * ofReal s' = ofReal (a s')` since $a \ge 0$; for $s = \infty$, `ofReal a * ⊤ = ⊤` since `ofReal a > 0`); likewise `hM`; `hM_nn : ∀ᵐ x ∂μ, 0 ≤ M x` is $M \ge 0$ a.e.; `hcont` is `ContinuousOn` on `{pm | 0 ≤ pm.2}`, which is continuity on $E \times [0,\infty)$ for the subspace topology. The quantifier order (∀ᵐ x, ∀ p m, 0 ≤ m →) matches "for all $p$, all $m \ge 0$ and a.e. $x$", with one null set for all $(p,m)$.

The challenge `Challenges/AnalysisBase/Lp/NemytskiiMixed.lean` and the library file `lean/AnalysisBase/Lp/NemytskiiMixed.lean` state this theorem with textually identical signatures: I extracted both from `theorem memLp_nemytskii_mixed_nonneg_vec` to `:= by`, and `diff` reported no difference.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Ω`, `[MeasurableSpace Ω]`, `μ : Measure Ω` | ruled | plan.md section 14 (The setting: general measures, with the hypotheses actually needed, for $L^p$ estimates); the source has a Borel subset of $\mathbb{R}^n$ with Lebesgue measure. My sketch below holds for any measure. |
| `E`, `[NormedAddCommGroup E]` | ruled | plan.md section 14 (The setting); only the norm of $E$ is used, no completeness or scalars (sketch below). Source: Banach space. |
| `V`, `[NormedAddCommGroup V]` | ruled | plan.md section 14 (The setting); only the norm and metrizability of $V$ are used. Source: Banach space $F$. |
| `F : Ω → E → ℝ → V` | typing | The Carathéodory map $g(x, \xi)$ with $\xi = (p, m) \in E \times \mathbb{R}$, curried. |
| `hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ` | ruled | plan.md section 7 (Restricted statements and project lemmas): (1.7) of p. 77, required only on the half-space $m \ge 0$, which is all the statement evaluates since $M \ge 0$ a.e. Weaker than the source's condition. |
| `hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) S`, where S is the Lean set-builder for the pairs with 0 ≤ pm.2 | ruled | plan.md section 7 (Restricted statements and project lemmas): (1.8) of p. 77, joint continuity on $E \times [0,\infty)$ only. |
| `a : ℝ`, `ha : 0 < a` | ruled | plan.md section 7 (Restricted statements and project lemmas, decided 22 November 2026): growth exponent of a project lemma with no printed counterpart. $a > 0$ puts `ofReal a` in $(0, \infty)$, so no `0 * ∞` and no junk exponent. |
| `b : ℝ`, `hb : 0 < b` | ruled | plan.md section 7 (Restricted statements and project lemmas), as for `a`. |
| `s : ℝ≥0∞` | ruled | docs/SPEC_CHANGES.md, entry of 5 December 2026 (`NemytskiiMixed.lean`, `s = ∞` included), implementing pending_decisions.md R15 and plan.md section 14 (Endpoints). Truth at $s = \infty$ proved in my sketch below. |
| `hs : 1 ≤ s` | standing | The source's Lebesgue exponents range over $[1, \infty]$ (p. 76), and Proposition IV.1.1 has $1 \le r$; plan.md section 14 (Exponents) says mostly $1 \le p \le \infty$. Unused by the proof and not needed for truth (see below); harmless. |
| `g : Ω → ℝ`, `hg : MemLp g s μ` | ruled | plan.md section 7 (Restricted statements and project lemmas): the $L^s$ part of the growth bound. $g$ may be negative; harmless since $C(\cdots + g) \le \lvert C\rvert(\cdots + \lvert g\rvert)$. |
| `C : ℝ` | ruled | plan.md section 7 (Restricted statements and project lemmas). Any sign: if $C < 0$ and $\mu \ne 0$ the growth bound fails (take $p = 0$ and $m \ge 0$ large), so the statement is then vacuous but true; for $\mu = 0$ the conclusion is trivial. |
| `hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → ‖F x p m‖ ≤ C * (‖p‖ ^ a + m ^ b + g x)` | ruled | plan.md section 7 (Restricted statements and project lemmas). `Real.rpow` only on the nonnegative bases `‖p‖` and `m` with `0 ≤ m`: no junk. |
| `P : Ω → E`, `hP : MemLp P (ENNReal.ofReal a * s) μ` | ruled | plan.md section 7 (Restricted statements and project lemmas): $P \in L^{as}(\mu; E)$, with $as = \infty$ when $s = \infty$. |
| `M : Ω → ℝ`, `hM : MemLp M (ENNReal.ofReal b * s) μ` | ruled | plan.md section 7 (Restricted statements and project lemmas): $M \in L^{bs}(\mu)$. |
| `hM_nn : ∀ᵐ x ∂μ, 0 ≤ M x` | ruled | plan.md section 7 (Restricted statements and project lemmas): the density is nonnegative a.e. |
| conclusion `MemLp (fun x => F x (P x) (M x)) s μ` | ruled | plan.md section 7 (Restricted statements and project lemmas): membership in $L^s(\mu; V)$, including a.e. strong measurability, proved in the sketch. |

## Constants and witnesses

None: the conclusion is a membership statement with no constants or witnesses. $C$ and $g$ are hypotheses.

## Own proof sketch (any measure space, normed groups $E$, $V$, any $s \in [1, \infty]$)

0. *Reduction.* Put $\tilde F(x,p,m) = F(x,p,\max(m,0))$. It satisfies the unrestricted hypotheses: sections are a.e. strongly measurable by `hmeas` at $\max(m,0) \ge 0$; $(p,m) \mapsto (p, \max(m,0))$ is continuous into $E \times [0,\infty)$, so $\tilde F(x,\cdot,\cdot)$ is continuous for a.e. $x$; and $\Vert\tilde F(x,p,m)\Vert \le \lvert C\rvert(\Vert p\Vert^a + \lvert m\rvert^b + \lvert g(x)\rvert)$ since $\max(m,0)^b \le \lvert m\rvert^b$. As $M \ge 0$ a.e., $\tilde F(x,P(x),M(x)) = F(x,P(x),M(x))$ a.e. So steps 1 to 4 below, for $\tilde F$, prove the claim.
1. *Measurability.* Replace $P$, $M$ by strongly measurable representatives (this changes the composition on a null set only). Take simple $s_k \to P$, $t_k \to M$ pointwise. Each $x \mapsto \tilde F(x, s_k(x), t_k(x))$ is a finite sum of indicators times $\tilde F(\cdot, p_i, m_j)$, a.e. strongly measurable; by continuity it converges a.e. to $\tilde F(x, P(x), M(x))$, and an a.e. limit of a.e. strongly measurable maps into the metric space $V$ is a.e. strongly measurable. No separability is needed: the approximants have finite range.
2. *Domination.* A.e., $\Vert F(x,P(x),M(x))\Vert \le \lvert C\rvert(\Vert P(x)\Vert^a + \lvert M(x)\rvert^b + \lvert g(x)\rvert)$.
3. *Finite $s$.* $\Vert P\Vert^a \in L^s$ iff $\int \Vert P\Vert^{as} < \infty$ iff $P \in L^{as}$; the same for $\lvert M\rvert^b$; so the dominator is in $L^s$, and so is the composition.
4. *$s = \infty$.* Then `ofReal a * ⊤ = ⊤` and `ofReal b * ⊤ = ⊤` because $a, b > 0$, so $P \in L^\infty(\mu;E)$, $M \in L^\infty(\mu)$, $g \in L^\infty(\mu)$. With $K_P = \Vert P\Vert_\infty$, $K_M = \Vert M\Vert_\infty$, $K_g = \Vert g\Vert_\infty$, a.e. $\Vert F(x,P(x),M(x))\Vert \le \lvert C\rvert(K_P^a + K_M^b + K_g) < \infty$, and the composition is measurable by step 1, so it is in $L^\infty(\mu; V)$. The statement is true at $s = \infty$.

*Is `1 ≤ s` needed?* No. For $s = 0$: `ofReal a * 0 = 0`, and `MemLp f 0 μ` is just `AEStronglyMeasurable f μ` (since `eLpNorm f 0 μ = 0`), so the hypotheses give measurability of $g$, $P$, $M$ and the conclusion is the measurability of steps 0 and 1. For $0 < s < 1$: $\Vert P\Vert^a \in L^s$ as in step 3, and $L^s$ is closed under sums ($\lvert u+v\rvert^s \le \lvert u\rvert^s + \lvert v\rvert^s$), so step 3 goes through. Hence the statement holds for every $s \in [0, \infty]$, and `hs` is unused: the Lean proof only passes it to `memLp_nemytskii_mixed_vec`, where the compiler warns that it is unused. Keeping it is within the source's convention and plan.md section 14 (Exponents), so it is not `excess`. Suggestion, not required: the note could say that $1 \le s$ is not used.

## Traps and checks

- Junk values: `ENNReal.ofReal a` with $a \le 0$ is excluded by `ha`; `0 * ∞` cannot occur since `ofReal a ∈ (0, ∞)` and $s \ge 1$; `Real.rpow` only on nonnegative bases; no integral, derivative or division whose junk value the conclusion could rely on; `MemLp` includes measurability, so the conclusion is not a junk-`eLpNorm` statement.
- Vacuity: satisfiable, e.g. $F(x,p,m) = (\Vert p\Vert^a + \lvert m\rvert^b)\,v_0$ for a unit vector $v_0 \in V$, $g = 0$, $C = 1$, $M \ge 0$; the conclusion is not trivial. A kernel such as $m^b\log m$ continued by 0 at $m = 0$, or one undefined for $m < 0$, is covered, which is the point of the variant.
- Endpoints: the upper endpoint $s = \infty$ is now included, as plan.md section 14 (Endpoints) and R15 require. The Statement says $s \in [1, \infty]$ and explains $as = bs = \infty$ at the endpoint.
- Readability: for $as < 1$ (e.g. $a = 1/2$, $s = 1$), $L^{as}$ is the quasi-normed space of functions with $\int\Vert P\Vert^{as} < \infty$, which is what `MemLp` means; the Statement does not say so, and the source defines $L^\alpha$ only for $\alpha \ge 1$. A readability finding only, as before.
- Vector-valued trap: no assumption on $V$ beyond a normed group is needed for membership (step 1 uses only metrizability), so none is missing.
- Mechanical warnings: `python3 tools/mfg.py coherence` (read-only) printed nothing for this note or theorem; the closure has only Mathlib definitions.
- Finding (not fidelity): the generated Formal status block of the note still prints the previous signature (`{a b s : ℝ}`, `ENNReal.ofReal s`, `ENNReal.ofReal (a * s)`). It is generated and will be refreshed by the export; the written Statement matches the current Lean.
- Finding: front matter `sources: ["Ekeland"]` names a source that does not print the statement; the Fidelity section disclaims it, so I read it as a related reference.

Verdict: PASS

The statement is a true project lemma for every $s \in [1, \infty]$ (indeed for every $s \in [0,\infty]$), the note says plainly that it is unprinted and that $s = \infty$ is a project extension, the Statement matches the Lean, and the challenge signature is textually identical to the library theorem. The defect of my earlier FAIL (missing endpoint) is fixed; the Proof idea's extension by $\max(m,0)$ matches the Lean proof and my step 0.
