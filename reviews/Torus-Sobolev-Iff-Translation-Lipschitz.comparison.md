Verdict: PASS
Rechecked on 9 December 2026; the statement is unchanged.
Rechecked on 7 December 2026; the statement is unchanged.

# Audit Comparison: Torus-Sobolev-Iff-Translation-Lipschitz

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Sobolev-Iff-Translation-Lipschitz.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients`
- **Fingerprint:** `bee9f5196e260c7716ddc192f43feca852fb93074bbe75a077d5b57380a39677`
- **Sources:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Proposition 9.3, (i) ⇔ (iii), pp. 267–268; Evans (2010), *Partial Differential Equations*, 2nd ed., §5.8.2, Theorem 3(i)–(ii), pp. 292–293.

## Source Reconstruction

In Brezis (2011), Proposition 9.3 (pp. 267–268), for $1 < p \le \infty$ (explicitly including $p = \infty$; the lower endpoint $p = 1$ genuinely fails because $BV \neq W^{1,1}$), $u \in L^p$ belongs to $W^{1,p}$ if and only if there exists $C \ge 0$ such that $\|u(\cdot + h) - u\|_{L^p} \le C \|h\|$ for all admissible translations $h$.

On the unit torus $\mathbb{T}^d$ with Haar probability measure $\mu_d$, translations act globally through the quotient map $q : \mathbb{R}^d \to \mathbb{T}^d$ with no interior-subdomain restriction, and for all $1 < p \le \infty$ an element $u \in L^p(\mathbb{T}^d, \mu_d)$ is the value of an element $v \in W^{1,p}(\mathbb{T}^d)$ if and only if there exists $C \ge 0$ such that $\|u(\cdot + q(h)) - u\|_{L^p(\mu_d)} \le C \|h\|_2$ for all $h \in \mathbb{R}^d$.

## Comparison

1. **Resolution of earlier objection:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed. The equivalence now covers the full range `1 < p ≤ ∞`, matching Brezis Proposition 9.3 including the $p = \infty$ endpoint.
2. **Sharpness of `(hp : 1 < p)`:** Necessary because the reverse implication fails at $p = 1$.
3. **Note vs. Lean/Challenge:** `AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz` in `Challenges/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean` matches the generated signature in the note verbatim. The existential constant $C \ge 0$ may depend on $u$ (and $d, p$), matching Brezis Proposition 9.3(iii).
4. **Non-vacuity and edge cases:** Since translations preserve Haar measure and $u \in L^p$, `eLpNorm (fun x => u (x + torusQuotient d h) - u x) p (torusMeasure d) ≤ ENNReal.ofReal (C * ‖h‖)` with `0 ≤ C` agrees with the ordinary $L^p$ norm bound. At `d = 0`, both sides hold with `C = 0`, as documented in Fidelity.
5. **Coherence:** No mechanical warnings for `Torus-Sobolev-Iff-Translation-Lipschitz`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (`plan.md` section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Brezis Proposition 9.3. |
| `[Fact (1 ≤ p)]` | typing | Typeclass witness required by `Lp ℝ p (torusMeasure d)` and `Torus.W1p d p` (implied by `1 < p`). |
| `(hp : 1 < p)` | source | Strict lower bound $1 < p \le \infty$ in Brezis Proposition 9.3 (necessary since $p = 1$ fails). |
| `(u : Lp ℝ p (torusMeasure d))` | source | Input $L^p$ function on the torus. |

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the equivalence covers the full sharp range $1 < p \le \infty$ with no excess hypotheses and matches Brezis Proposition 9.3 and the note faithfully.
