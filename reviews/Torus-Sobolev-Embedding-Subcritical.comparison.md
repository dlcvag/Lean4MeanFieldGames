# Fidelity comparison: Torus-Sobolev-Embedding-Subcritical

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean)

Brezis, Theorem 9.9 (Sobolev-Gagliardo-Nirenberg), printed p. 278, and Corollary 9.10, printed p. 281; for the domain case Corollary 9.14, p. 284. Read (PDF 293, 296, 299), plus the definition of $W^{1,p}(\Omega)$ and its norm, pp. 263-264.

Theorem 9.9 is on $\Omega=\mathbb R^N$: $1\le p<N$, $1/p^*=1/p-1/N$, and $\|u\|_{p^*}\le C(p,N)\|\nabla u\|_p$ for all $u\in W^{1,p}(\mathbb R^N)$. Corollary 9.10: $W^{1,p}(\mathbb R^N)\subset L^q$ for $q\in[p,p^*]$ with continuous injection (full $W^{1,p}$ norm). Corollary 9.14 transfers this to $C^1$ bounded domains. **No statement on the torus is printed**: the note formalizes a torus version (not printed), which the Fidelity section calls "Adapted to $\mathbb T^d$ from Brezis". That wording discloses that the setting differs; I judge the torus statement by the mathematics. (A plainer wording would be "not printed in Brezis; torus analogue of Thm 9.9/Cor. 9.10".) On the torus the gradient-only inequality is false (constants), so the full $W^{1,p}$ norm is required: correct as stated.

## How the Lean encodes it

`Torus.W1p d p` is the weak-gradient graph in $L^p(\mathbb T^d)\times L^p(\mathbb T^d)^d$ (normalized Haar measure `torusMeasure d`), with the product max norm $\max(\|u\|_p,\max_i\|g_i\|_p)$ (linked note Torus-Sobolev-Space, spec `Spec/Sobolev/Torus.lean`). Tests are smooth periodic functions. This norm is equivalent to Brezis's sum norm, with constants depending on $d$ only; since the statement says "there exists $C$", the choice of equivalent norm is immaterial. `Torus.value u` is the $L^p$ class of $u$ (a function a.e.).

## Binder table (`torus_sobolev_embedding_subcritical`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | dimension $N$ (torus adaptation); includes all $d$, forced $\ge2$ by `hpd`. |
| `{p : ℝ≥0∞} [Fact (1 ≤ p)]` | typing | $1\le p$ is needed to form `W1p d p` (a Banach space). |
| `hpd : p < d` | source | $1\le p<N$ (which forces $p<\infty$, $d\ge2$). `(d : ℝ≥0∞)` is the cast of a natural number, finite, so no truncated-subtraction hazard in `d - p` since $p<d$. |
| `∃ C, 0 < C, ∀ u : W1p d p` | source | $C=C(p,N)$, depends only on $d,p$ (chosen after $d,p$, before $u$). |
| conclusion `MemLp (value u) (d*p/(d-p)) (torusMeasure d)` | source | $u\in L^{p^*}$; `d*p/(d-p)` in `ℝ≥0∞` equals $dp/(d-p)=p^*$ because $0<d-p<\infty$ (division is not by zero). |
| conclusion `eLpNorm … ≤ ofReal C * ofReal ‖u‖` | source | $\|u\|_{p^*}\le C\|u\|_{W^{1,p}}$ (with the equivalent max norm). |

## Traps

- junk values: `eLpNorm` is finite (asserted by the preceding `MemLp`); `ENNReal.ofReal ‖u‖` is exact for a norm. Exponent arithmetic in `ℝ≥0∞`: $d-p$ is a genuine subtraction since $p<d$. None arises.
- vacuity: `W1p d p` contains $0$ and smooth periodic functions; statement not vacuous.
- restriction/generalization: the torus is a different (compact, finite-measure) setting than Brezis's $\mathbb R^N$; plan.md section 14 puts Sobolev spaces on "the torus" among the allowed explicit settings (line ~997-1003). Statement is not more or less general than a source statement; it is a different, true, result.
- Own sketch of truth: multiply the periodic lift of a smooth $\varphi$ by a cutoff equal to $1$ on the unit cell, apply Theorem 9.9 on $\mathbb R^N$ with the cutoff's $W^{1,p}(\mathbb R^N)$ norm, cover by finitely many translates; extend to $W^{1,p}(\mathbb T^d)$ by density and Fatou.
- Statement stands alone given the linked notes Torus-Sobolev-Space (defines the norm) and Torus-Measure.
- Mathlib restatement: no (long project proof, module 770 lines).

Verdict: PASS

Reason: the torus statement is correctly formalized with the right hypotheses ($1\le p<d$), right exponent $p^*$, constant depending only on $d,p$, and full Sobolev norm; the Fidelity section says "adapted", not that Brezis prints it.
