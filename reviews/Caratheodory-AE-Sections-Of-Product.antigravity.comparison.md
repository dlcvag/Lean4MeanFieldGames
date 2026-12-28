# Fidelity audit: Caratheodory-AE-Sections-Of-Product

Rechecked on 4 December 2026; the statement is unchanged.

**Note:** `vault/AnalysisBase/Lp/Caratheodory-AE-Sections-Of-Product.md`
**Lean:** `AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod`
**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryVersion`
**Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises first (from the source)

This note cites no printed source (`sources: []`) and states plainly in its Fidelity section that it is a project lemma (a standard Fubini/Tonelli supporting lemma for `Caratheodory-Measurable-Version` and for `Papers.GomesUcer2026.aemeasurable_H_of_aemeasurable_prod`).

Under `plan.md` section 7 ("Restricted statements and project lemmas", decided 22 November 2026), a project lemma with no printed source may be approved if its Fidelity section says so plainly and the auditor supplies an independent proof sketch verifying the mathematical statement.

Reconstructed mathematical premises and quantifiers for the intended lemma:
- Measure spaces $(X, \mu)$ and $(S, \nu)$ with $\mu$ and $\nu$ $s$-finite (for Tonelli's theorem on $\mu \otimes \nu$).
- $S$ carries a Fréchet–Urysohn topology (so any point in the closure of a set is the limit of a sequence in that set).
- $\beta$ is a pseudo-metrizable topological space equipped with its Borel $\sigma$-algebra (so pointwise a.e. limits of sequences of a.e.-measurable functions into $\beta$ are a.e.-measurable).
- A subset $K \subseteq S$, a function $f : X \times S \to \beta$, and a point $s \in K$.
- Hypotheses:
  1. $f$ is $(\mu \otimes \nu)$-almost-everywhere measurable;
  2. for $\mu$-a.e. $x \in X$, $t \mapsto f(x, t)$ is continuous on $K$;
  3. for every neighbourhood $U$ of $s$, $\nu(U \cap K) > 0$.
- Conclusion: the section $x \mapsto f(x, s)$ is $\mu$-almost-everywhere measurable.

## Proof sketch (required for project lemmas, `plan.md` section 7)

Since $f$ is $(\mu \otimes \nu)$-a.e. measurable, there exists a measurable function $F : X \times S \to \beta$ such that $f = F$ $(\mu \otimes \nu)$-a.e. Choose a measurable $(\mu \otimes \nu)$-null set $E \subseteq X \times S$ containing $\{(x,t) : f(x,t) \neq F(x,t)\}$. Because $\mu$ and $\nu$ are $s$-finite, Tonelli's theorem implies that for $\nu$-a.e. $t \in S$, the section $\{x \in X : (x, t) \in E\}$ has $\mu$-measure $0$. For every such $t$, $f(\cdot, t) = F(\cdot, t)$ $\mu$-a.e., and since $F(\cdot, t)$ is measurable, $f(\cdot, t)$ is $\mu$-a.e. measurable.

Let $G = \{t \in S : x \mapsto f(x, t) \text{ is } \mu\text{-a.e. measurable}\}$; then $\nu(G^c) = 0$. For any neighbourhood $U \in \mathcal{N}(s)$, we have $\nu(U \cap K) > 0$, while $\nu(U \cap K \cap G^c) \le \nu(G^c) = 0$, so by subadditivity of the outer measure $\nu$, $U \cap K \cap G$ is nonempty. (Note that this does not require $U \cap K$ or $G$ to be measurable.) Hence $s \in \overline{K \cap G}$. Since $S$ is Fréchet–Urysohn, there is a sequence $t_n \in K \cap G$ with $t_n \to s$. For $\mu$-a.e. $x \in X$, $f(x, \cdot)$ is continuous on $K$, so $f(x, t_n) \to f(x, s)$ because $t_n, s \in K$. Each $x \mapsto f(x, t_n)$ is $\mu$-a.e. measurable, and because $\beta$ is pseudo-metrizable with its Borel $\sigma$-algebra, the $\mu$-a.e. pointwise limit $x \mapsto f(x, s)$ is $\mu$-a.e. measurable.

## Table of binders

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type u_1}` | `typing` | Base space type |
| `{S : Type u_2}` | `typing` | Parameter space type |
| `{β : Type u_3}` | `typing` | Target space type |
| `[MeasurableSpace X]` | `typing` | Measurable structure on `X` |
| `[TopologicalSpace β]` | `typing` | Topology on `β` |
| `[TopologicalSpace.PseudoMetrizableSpace β]` | `ruled` | Project lemma (`plan.md` section 7, 22 Nov 2026) and general setting (`plan.md` section 14); needed for a.e. limits of a.e.-measurable functions to be a.e.-measurable |
| `[MeasurableSpace β]` | `typing` | Measurable structure on `β` |
| `[BorelSpace β]` | `ruled` | Project lemma (`plan.md` section 7, 22 Nov 2026) and `plan.md` section 14; Borel $\sigma$-algebra on `β` |
| `[TopologicalSpace S]` | `typing` | Topology on `S` |
| `[FrechetUrysohnSpace S]` | `ruled` | Project lemma (`plan.md` section 7, 22 Nov 2026) and `plan.md` section 14; sequential closure property on `S` |
| `[MeasurableSpace S]` | `typing` | Measurable structure on `S` |
| `{μ : MeasureTheory.Measure X}` | `ruled` | Project lemma (`plan.md` section 7, 22 Nov 2026) and `plan.md` section 14; general measure on `X` |
| `{ν : MeasureTheory.Measure S}` | `ruled` | Project lemma (`plan.md` section 7, 22 Nov 2026) and `plan.md` section 14; general measure on `S` |
| `[MeasureTheory.SFinite μ]` | `ruled` | Project lemma (`plan.md` section 7, 22 Nov 2026) and `plan.md` section 14; $s$-finiteness for Tonelli's theorem |
| `[MeasureTheory.SFinite ν]` | `ruled` | Project lemma (`plan.md` section 7, 22 Nov 2026) and `plan.md` section 14; $s$-finiteness for Tonelli's theorem |
| `{K : Set S}` | `ruled` | Project lemma (owner's decision of 22 November 2026, `plan.md` section 7 & section 14); domain of continuity in `S` |
| `{f : X → S → β}` | `ruled` | Project lemma (owner's decision of 22 November 2026, `plan.md` section 7 & section 14); function of two variables |
| `hf : AEMeasurable (Function.uncurry f) (μ.prod ν)` | `ruled` | Project lemma (owner's decision of 22 November 2026, `plan.md` section 7 & section 14); joint $(\mu \otimes \nu)$-a.e. measurability |
| `hcont : ∀ᵐ (x : X) ∂μ, ContinuousOn (f x) K` | `ruled` | Project lemma (owner's decision of 22 November 2026, `plan.md` section 7 & section 14); a.e. continuity on `K` |
| `{s : S}` | `ruled` | Project lemma (owner's decision of 22 November 2026, `plan.md` section 7 & section 14); section point |
| `hs : s ∈ K` | `ruled` | Project lemma (owner's decision of 22 November 2026, `plan.md` section 7 & section 14); `s` lies in `K` |
| `hK : ∀ U ∈ nhds s, ν (U ∩ K) ≠ 0` | `ruled` | Project lemma (owner's decision of 22 November 2026, `plan.md` section 7 & section 14); `ν` charges `U ∩ K` for every neighbourhood `U` of `s` |

## Comparison and checks

- **Note against Lean:** Every binder, hypothesis, and the conclusion in `vault/AnalysisBase/Lp/Caratheodory-AE-Sections-Of-Product.md` matches `AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod` in `Challenges/AnalysisBase/Lp/CaratheodoryVersion.lean` (note `ν (U ∩ K) ≠ 0` in `ℝ≥0∞` is equivalent to `ν (U ∩ K) > 0`). On 4 December 2026 the note also updated its prose gloss of `AEMeasurable` to "equal $\mu\otimes\nu$-almost everywhere to a measurable function" and added the `project-lemma` tag, addressing both earlier minor observations.
- **Constants and witnesses:** The conclusion is a `Prop` (`AEMeasurable (fun x => f x s) μ`), asserting the existence of a measurable function `X → β` equal `μ`-a.e. to `f · s`, which naturally depends on `f`, `s`, and `μ`.
- **Vacuity:** Non-vacuous. For example, take `X = S = β = ℝ` with Lebesgue measure `μ = ν = volume`, `K = Set.univ`, `f x s = 0`, and `s = 0`.
- **Junk values:** None. No `fderiv`, Bochner integral, or division appears.
- **Readability and generality:** Clean, standard measure-theoretic statement at the natural generality of Mathlib's Tonelli and a.e.-limit lemmas, with an identified use (`Papers.GomesUcer2026.aemeasurable_H_of_aemeasurable_prod`).
- **Mechanical warnings (`mfg.py coherence`):** None for `Caratheodory-AE-Sections-Of-Product`.

Verdict: PASS
