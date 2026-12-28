Verdict: PASS

# Fidelity Audit: `Interval-W2-Infinity-Lipschitz-Derivative`

- **Note:** `vault/AnalysisBase/Sobolev/Interval-W2-Infinity-Lipschitz-Derivative.md`
- **Lean declaration:** `AnalysisBase.Sobolev.lipschitzOnWith_derivWithin_of_weak_second_deriv`
- **Challenge:** `Challenges/AnalysisBase/Sobolev/IntervalLipschitzDeriv.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $a < b$ in $\mathbb{R}$, let $f : \mathbb{R} \to \mathbb{R}$ be $C^1$ on $[a, b]$, and let $g, h : \mathbb{R} \to \mathbb{R}$.
- Assume $f, g, h \in L^\infty(a, b)$ and that for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(a, b)$,
  $$\int_a^b f \varphi' = -\int_a^b g \varphi, \qquad \int_a^b g \varphi' = -\int_a^b h \varphi.$$
- **Claim:** The derivative of $f$ within $[a, b]$ (`derivWithin f (Set.Icc a b)`) is Lipschitz on $[a, b]$ with constant $\|h\|_{L^\infty(a, b)}$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{a b : ℝ}` | source | Endpoints of the interval. |
| `(hab : a < b)` | source | Ensures nondegenerate interval $[a, b]$ (also ensures `UniqueDiffOn` on `[a, b]` for `derivWithin`). |
| `{f g h : ℝ → ℝ}` | source | Function $f$ and its weak first and second derivatives $g, h$. |
| `(hf1 : ContDiffOn ℝ 1 f (Icc a b))` | source | $f \in C^1([a, b])$. |
| `(hf : MemLp f ⊤ (volume.restrict (Ioo a b)))` | source | $f \in L^\infty(a, b)$ (part of unpacked $f \in W^{2, \infty}(a, b)$). |
| `(hg : MemLp g ⊤ (volume.restrict (Ioo a b)))` | source | $g \in L^\infty(a, b)$. |
| `(hh : MemLp h ⊤ (volume.restrict (Ioo a b)))` | source | $h \in L^\infty(a, b)$ (also ensures `eLpNorm h ⊤ ... < ⊤`, avoiding `toNNReal` junk value `0`). |
| `(hfg : ∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b → ∫ x in a..b, f x * deriv φ x = -∫ x in a..b, g x * φ x)` | source | Weak derivative identity $f' = g$ on $(a, b)$ with `tsupport φ ⊆ Ioo a b`. |
| `(hgh : ∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b → ∫ x in a..b, g x * deriv φ x = -∫ x in a..b, h x * φ x)` | source | Weak derivative identity $g' = h$ on $(a, b)$ with `tsupport φ ⊆ Ioo a b`. |

## Proof sketch (project lemma, `plan.md` §7)

Write $F = \mathrm{derivWithin}\ f\ [a, b]$. Since $f \in C^1([a, b])$ and $a < b$, $F$ is continuous on $[a, b]$ and agrees with the classical derivative of $f$ on $(a, b)$. For any $\varphi \in C_c^1(a, b)$, integration by parts on $[a, b]$ (boundary terms vanish because $\mathrm{tsupport}\ \varphi \subseteq (a, b)$) gives $\int_a^b f \varphi' = -\int_a^b F \varphi$. Comparing with `hfg` yields $\int_a^b (F - g) \varphi = 0$ for all $\varphi \in C_c^1(a, b)$, hence $F = g$ a.e. on $(a, b)$ by the fundamental lemma of the calculus of variations. Substituting into `hgh` shows that $h \in L^\infty(a, b)$ is a weak derivative of the continuous function $F$ on $(a, b)$. Hence $F$ agrees with an antiderivative of $h$: for all $x, y \in [a, b]$, $F(x) - F(y) = \int_y^x h(t)\,dt$ (using continuity of $F$ up to $a, b$ and integrability of $h$ on $(a, b)$). Therefore
$$|F(x) - F(y)| \le \Bigl|\int_y^x |h(t)|\,dt\Bigr| \le \|h\|_{L^\infty(a, b)} |x - y|.$$

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean. Test functions properly enforce `tsupport φ ⊆ Ioo a b`, avoiding the `HasCompactSupport` trap.
2. **Edge cases and junk values:** `hh : MemLp h ⊤ (volume.restrict (Ioo a b))` guarantees `eLpNorm h ⊤ (volume.restrict (Ioo a b)) < ⊤`, so `.toNNReal` is the genuine $L^\infty$ norm and never maps `⊤ ↦ 0`. `hab : a < b` ensures `Icc a b` has unique derivatives (`derivWithin` is genuine at both endpoints and interior). `hf, hg, hh` on finite-measure `Ioo a b` imply `f, g, h` are integrable on `[a, b]`, so all interval integrals are genuine Bochner integrals. `deriv φ` is genuine since `ContDiff ℝ 1 φ`.
3. **Constants and witnesses:** Exact optimal constant `(eLpNorm h ⊤ (volume.restrict (Ioo a b))).toNNReal`.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $f(x) = x^2$, $g(x) = 2x$, $h(x) = 2$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
