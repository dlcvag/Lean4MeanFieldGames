Verdict: PASS

# Audit comparison: `GU-Euclidean-Growth-Suffices`

- **Note:** `vault/Papers/GomesUcer2026/GU-Euclidean-Growth-Suffices.md`
- **Lean declaration:** `TimeDependentMFGChallenge.Supplementary.exists_powerGrowth_of_euclidean`
- **Challenge:** `Challenges.Papers.GomesUcer2026.Supplementary` (`examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/Supplementary.lean:553-566`)
- **Source:** `gomesExistenceStructureFirstOrder2026`, `literature/papers/GomesUcer2026/main.tex`, Assumptions 2–6 (lines 610–724; normalization remarks lines 618–623 and after Assumption 5). **Project lemma** (`tags: ["project-lemma"]`): no single printed statement proves this equivalence.
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

The paper prints Assumptions 2–6 with the Euclidean norm $\lvert p\rvert$ and pre-normalized $V \ge 0$ in $L^{\beta'}(Q)$ and nondecreasing $R \ge 0$ on $[0, \infty)$, and remarks that one may normalize $V \ge 1$, $\int_Q V^{\beta'} \le C$, and $R \ge 1$ by adding positive constants and increasing $C$. The main theorems in `MainTheorems.lean` use Mathlib's sup norm $\lVert p\rVert$ and bake in those normalizations. This project lemma bridges the two forms with a single enlarged constant $C' \ge C$, the same exponents $\alpha, \beta$, and potential $V' = V + 1$.

## Proof sketch for the project lemma (`plan.md section 7`)

Let `h : EuclideanPowerGrowth T H DpH C α β V`. Set $V'(z) = V(z) + 1$ and note the norm equivalence on $\mathbb{R}^d$:
$$\lVert p\rVert \le \mathrm{euclNorm}(p) \le (d + 1)\lVert p\rVert$$
(even $\sqrt{d}\lVert p\rVert \le (d+1)\lVert p\rVert$, avoiding any $d = 0$ issue). Since $Q$ has finite measure $\max(T, 0)$ and $V \in L^{\beta'}(Q)$, $V' = V + 1 \in L^{\beta'}(Q)$ and $V' \ge 1$ a.e. Choose
$$C' := \max\bigl(C(d + 1)^\alpha,\; \int_Q (V + 1)^{\beta'} + 1\bigr) + C.$$
Then $C' \ge C > 0$, $C' \ge 1$, and $\int_Q (V')^{\beta'} \le C'$.
- **Case $T \le 0$:** `cylMeasure T d = 0`, so every `∀ᵐ` bound in Assumptions 2–6 holds vacuously for `hpow` and `R' = fun _ => 1`.
- **Case $T > 0$:** `cylMeasure T d` is nonzero. On the full-measure set where Assumption 2 holds and $V(z) \ge 0$, combining the upper and lower bounds at $p = 0$ yields
  $$\Bigl(\frac{1}{C} - C\Bigr) m^{\beta - 1} \le 2 C V(z) \quad \forall m \ge 0.$$
  Since $\beta - 1 > 0$, letting $m \to \infty$ forces $1/C \le C$, hence $C \ge 1$, so $0 \le 1 - 1/C \le 1 - 1/C' < 1$.
  - **Assumption 2:** Since $C' \ge C$ and $V' \ge V$, $-m^{\beta-1}/C + CV \le -m^{\beta-1}/C' + C'V'$. For the gradient bound, $\lVert D_p H\rVert \le \mathrm{euclNorm}(D_p H)$ and $\mathrm{euclNorm}(p)^{\alpha-1} \le (d+1)^{\alpha-1}\lVert p\rVert^{\alpha-1} \le (d+1)^\alpha\lVert p\rVert^{\alpha-1}$, giving the sup-norm bound with $C'$. For the lower bound, $\mathrm{euclNorm}(p)^\alpha \ge \lVert p\rVert^\alpha$ and $1/C \ge 1/C'$, giving the lower bound with $C'$.
  - **Assumptions 3 & 4:** Since $\alpha(\beta-1)/\beta > 0$, $\mathrm{euclNorm}(p)^{\alpha(\beta-1)/\beta} \le (d+1)^{\alpha(\beta-1)/\beta}\lVert p\rVert^{\alpha(\beta-1)/\beta} \le (d+1)^\alpha\lVert p\rVert^{\alpha(\beta-1)/\beta}$ (as $(\beta-1)/\beta < 1$), and $V \le V'$, so both hold with $C'$.
  - **Assumption 5:** Take $R'(m) = R(m) + 1$, which is nondecreasing and $\ge 1$ on $[0, \infty)$. The base $B = \lVert p\rVert^\alpha + V'(z) + V'(z') \ge 2 \ge 1$ satisfies $\mathrm{euclNorm}(p)^\alpha + V(z) + V(z') \le (d+1)^\alpha B$. Since $0 \le 1 - 1/C \le 1 - 1/C' < 1$ and $B \ge 1$, $B^{1-1/C} \le B^{1-1/C'}$, and $((d+1)^\alpha)^{1-1/C} \le (d+1)^\alpha$, so $C R(m) ((d+1)^\alpha B)^{1-1/C} \le C' R'(m) B^{1-1/C'}$.
  - **Assumption 6:** Same argument: base $B = \lVert p\rVert^{\alpha(\beta-1)/\beta} + m^{\beta-1} + V'(z) + V'(\bar z) + V'(\tilde z) \ge 3 \ge 1$, factor $(d+1)^{\alpha(\beta-1)/\beta} \le (d+1)^\alpha$, and monotonicity in the exponent $1 - 1/C \le 1 - 1/C'$.
Hence the lemma is true for all `d : ℕ` and all `T : ℝ`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `(T : ℝ)`, `(H : ...)`, `(DpH : ...)`, `(C α β : ℝ)`, `(V : STField d)` | ruled (plan.md section 7, project lemma) | Shared parameters bridging `Euclidean*` and normalized `Hypothesis*` (`docs/SPEC_CHANGES.md, 26 Dec 2026`) |
| `h.C_pos`, `one_lt_α`, `one_lt_β`, `V_memLp`, `V_nonneg`, `upper`, `gradient_upper`, `lower` | ruled (plan.md section 7, project lemma) | All 8 fields of `EuclideanPowerGrowth` (verified sufficient by proof sketch above) |
| Conclusion | ruled (docs/SPEC_CHANGES.md, 26 Dec 2026) | Exists `hpow : HypothesisPowerGrowth` with `C ≤ hpow.C`, same `α, β`, `hpow.V = V + 1`, and all four implications for Assumptions 3–6 |

## Constants, witnesses, and checks

- **Constants and witnesses:** `hpow` depends only on `d, T, C, α, β, V` (and `H, DpH` as type parameters), preserving `α, β` identically so that the conclusions of the main theorems are unaffected.
- **Vacuity and junk values:** Non-vacuous. On `T > 0`, `C ≥ 1` is forced so `1 - 1/C ≥ 0`; on `T ≤ 0`, `cylMeasure T d = 0` trivially satisfies all `∀ᵐ` bounds. `V + 1 ≥ 1` ensures all bases in Assumptions 5 and 6 are `≥ 1`, avoiding `0^0`.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `GU-Euclidean-Growth-Suffices`.
