# Fidelity comparison: Line-Convolution-Weak-Derivative

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean)

Brezis, Lemma 8.4, printed p. 211 (statement) and p. 212 (end of proof, via Remark 4 p. 204 and Theorem 4.15, Young's inequality). Read (PDF 226-227, 219).

Setting: $I=\mathbb R$ (the whole line; nothing to restrict). $\rho\in L^1(\mathbb R)$, $v\in W^{1,p}(\mathbb R)$, $1\le p\le\infty$. Then $\rho\star v\in W^{1,p}(\mathbb R)$ and $(\rho\star v)'=\rho\star v'$. Implicit in the source: $\rho\star v$ is defined a.e. (Theorem 4.15), and $v'$ denotes the weak derivative $g\in L^p(\mathbb R)$.

## How the Lean encodes it

The pair `(v, g)` with `MemLp v p volume`, `MemLp g p volume` and `∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ x, v x * deriv φ x = -∫ x, g x * φ x` (Lebesgue measure on $\mathbb R$, $C^1_c(\mathbb R)$ tests, as Brezis). Convolution is Mathlib's `ρ ⋆[lsmul ℝ ℝ, volume] v`, i.e. $x\mapsto\int\rho(t)v(x-t)\,dt$, with `ConvolutionExistsAt` asserted a.e. so that the junk value $0$ of a non-integrable Bochner integral is excluded.

## Binder table (`line_convolution_weak_derivative`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `hp : 1 ≤ p` (⊤ allowed) | source | $1\le p\le\infty$. |
| `hρ : MemLp ρ 1 volume` | source | $\rho\in L^1(\mathbb R)$. |
| `hv : MemLp v p volume`, `hg : MemLp g p volume` | source | $v\in L^p$, $v'=g\in L^p$. |
| `hweak` | source | $v\in W^{1,p}(\mathbb R)$ with derivative $g$. |
| conclusion 1, 2: `∀ᵐ x, ConvolutionExistsAt ρ v x …`, same for `g` | source | a.e. existence (Theorem 4.15); needed to read the statement without junk. |
| conclusion 3, 4: `MemLp (ρ ⋆ v) p`, `MemLp (ρ ⋆ g) p` | source | $\rho\star v,\rho\star v'\in L^p$. |
| conclusion 5: weak identity for $(\rho\star v,\rho\star g)$ against $C^1_c(\mathbb R)$ | source | $(\rho\star v)'=\rho\star v'$. |

No constants.

## Traps

- junk values: the Bochner integral defining the convolution is $0$ where not integrable; the statement asserts a.e. existence explicitly, so on a full-measure set the value is the genuine integral, and the weak identity is an identity of $L^p$ classes. The integrals `∫ x, (ρ⋆v) x * deriv φ x` are integrable (an $L^p$ function times a bounded compactly supported one). No junk.
- vacuity: none; hypotheses satisfiable ($v,g$ smooth compactly supported).
- restriction of source class: none (all $p\in[1,\infty]$, $\rho\in L^1$ arbitrary, whole line). Mild: Brezis states "$v\in W^{1,p}$", which the Lean unfolds exactly as the definition p. 202.
- Own sketch of truth (also the book's): for compactly supported $\rho$ move the convolution across (Fubini) and use the weak derivative identity for the translated test function; for general $\rho$ approximate in $L^1$ by compactly supported $\rho_n$ and pass to the limit using Young's inequality and Remark 4.
- Statement stands alone; mathematics true. The note's Statement uses $\star$, defined in the text, and "$\varphi\in C_c^1$".
- Mathlib restatement: no (a 1007-line module; Mathlib has no Young inequality for the weak-derivative statement).
- Fidelity section: accurate ("Exact match on $\mathbb R$").

Verdict: PASS

Reason: every hypothesis and conclusion of Lemma 8.4 is present with the same quantifiers and ranges, on the whole line as in the source; a.e. existence of the convolutions is made explicit, which is what prevents the Lean junk value from entering the statement.
