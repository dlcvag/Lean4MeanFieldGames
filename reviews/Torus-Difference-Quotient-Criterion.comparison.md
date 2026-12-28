Verdict: PASS
Rechecked on 9 December 2026; the statement is unchanged.
Rechecked on 7 December 2026; the statement is unchanged.

# Audit Comparison: Torus-Difference-Quotient-Criterion

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Difference-Quotient-Criterion.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_differenceQuotient_criterion`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients`
- **Fingerprint:** `20fc154315f7b4a75fa77bbfd66d0117544f7dac6a745ae1f493b256580a24eb`
- **Sources:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.8.2, Theorem 3(ii), pp. 292–293; Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Proposition 9.3, pp. 267–268.

## Source Reconstruction

In Evans (2010), §5.8.2, Theorem 3(ii) (p. 292), for $1 < p < \infty$, $u \in L^p(U)$ with uniform $L^p$ difference-quotient bounds on $V \Subset U$ belongs to $W^{1,p}(V)$ with $\|Du\|_{L^p(V)} \le C$. In Brezis (2011), Proposition 9.3 (pp. 267–268), the translation-difference criterion is proved for all $1 < p \le \infty$ (including $p = \infty$, using weak-$*$ sequential compactness in $L^\infty = (L^1)^*$ since $L^1$ is separable). The lower endpoint $p = 1$ genuinely fails (indicator functions of intervals have bounded $L^1$ difference quotients but belong only to $BV$, not $W^{1,1}$).

On the unit torus $\mathbb{T}^d$ with Haar probability measure $\mu_d$, translations act globally via the quotient map $q : \mathbb{R}^d \to \mathbb{T}^d$ with no interior-subdomain restriction, and the criterion holds for all $1 < p \le \infty$: if $u \in L^p(\mathbb{T}^d, \mu_d)$ satisfies $\|u(\cdot + q(h e_i)) - u\|_{L^p} \le C |h|$ for all $i \in \{1, \dots, d\}$ and $h \in \mathbb{R}$, then $u$ is the value of an element $v \in W^{1,p}(\mathbb{T}^d)$ whose weak partial derivatives satisfy $\|\partial_i v\|_{L^p} \le C$ for every $i$.

## Comparison

1. **Resolution of earlier objection:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed. The theorem now covers the full range `1 < p ≤ ∞`, matching Brezis Proposition 9.3 including the $p = \infty$ endpoint.
2. **Sharpness of `(hp : 1 < p)`:** Necessary because the criterion fails at $p = 1$.
3. **Note vs. Lean/Challenge:** `AnalysisBase.Sobolev.torus_differenceQuotient_criterion` in `Challenges/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean` matches the generated signature in the note verbatim. The witness `v : Torus.W1p d p` satisfies `Torus.value v = u` and `∀ i : Fin d, ‖Torus.gradient i v‖ ≤ C`, matching the note's statement with the same constant $C$ as in the hypothesis.
4. **Non-vacuity and edge cases:** The explicit `hC : 0 ≤ C` matches `ENNReal.ofReal (C * abs h)` and `‖Torus.gradient i v‖ ≤ C`. At `h = 0`, the hypothesis reduces to `0 ≤ 0`. At `d = 0`, the coordinate quantifiers are empty and every `u` belongs to `Torus.W1p 0 p` with empty gradient, as documented in Fidelity.
5. **Coherence:** No mechanical warnings for `Torus-Difference-Quotient-Criterion`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (`plan.md` section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Brezis Proposition 9.3 and Evans §5.8.2 Theorem 3(ii). |
| `[Fact (1 ≤ p)]` | typing | Typeclass witness required by `Lp ℝ p (torusMeasure d)` and `Torus.W1p d p` (implied by `1 < p`). |
| `(hp : 1 < p)` | source | Strict lower bound $1 < p \le \infty$ in Brezis Proposition 9.3 (necessary since $p = 1$ fails). |
| `(u : Lp ℝ p (torusMeasure d))` | source | Input $L^p$ function on the torus. |
| `{C : ℝ}` | source | Uniform bound constant $C$ for the translation differences. |
| `(hC : 0 ≤ C)` | source | Nonnegativity of the bound constant $C$ (matching `ENNReal.ofReal (C * abs h)` and `‖Torus.gradient i v‖ ≤ C`). |
| `(hu : ∀ (i : Fin d) (h : ℝ), eLpNorm ... ≤ ENNReal.ofReal (C * abs h))` | source | Uniform coordinate translation-difference bound in Brezis Proposition 9.3 and Evans Theorem 3(ii). |

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the statement covers the full sharp range $1 < p \le \infty$ with no excess hypotheses and matches both the sources and the note faithfully.
