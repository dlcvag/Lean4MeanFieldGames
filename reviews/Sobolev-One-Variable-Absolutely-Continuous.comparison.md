Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.
Rechecked on 11 December 2026; the statement is unchanged.

# Audit Comparison: Sobolev-One-Variable-Absolutely-Continuous

- **Note:** `vault/AnalysisBase/Sobolev/Sobolev-One-Variable-Absolutely-Continuous.md`
- **Lean declaration:** `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevLines`
- **Fingerprint:** `104ee0b53d37a6b5a6cae202fa3c06fc623bb559209626db31dfc428782e3d0e` (previously `a316fe64ffd417e05fe7c55f382d616471872804ded427aab3e65abe066c2788`)
- **Source:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.9.1, Theorem 4.20, p. 188.

## Source Reconstruction

In Evans–Gariepy (2015), §4.9.1, Theorem 4.20 (p. 188), for $1 \le p < \infty$ (the standing exponent convention of Chapter 4 in Evans–Gariepy), if $f \in W^{1,p}_{\mathrm{loc}}(\mathbb{R})$, then its precise representative $f^*$ is absolutely continuous on every compact interval $[a, b]$ and $(f^*)' \in L^p_{\mathrm{loc}}(\mathbb{R})$ (with $(f^*)' = Df$ a.e.); conversely, if $f$ has a locally absolutely continuous representative $\bar{f}$ with $\bar{f}' \in L^p_{\mathrm{loc}}(\mathbb{R})$, then $f \in W^{1,p}_{\mathrm{loc}}(\mathbb{R})$.

When stated as an equivalence for a fixed pair $(u, g)$ in $L^p_{\mathrm{loc}}(\mathbb{R})$ between the weak derivative identity $\int u \varphi' = -\int g \varphi$ ($\forall \varphi \in C^1_c(\mathbb{R})$) and existence of a locally absolutely continuous representative $v$ with $v' = g$ a.e., the conclusion does not depend on $p$ at all, and the proof uses only local integrability ($L^p_{\mathrm{loc}}(\mathbb{R}) \subset L^1_{\mathrm{loc}}(\mathbb{R})$), which holds for all $1 \le p \le \infty$ including $p = \infty$ (since every compact $K \subset \mathbb{R}$ has finite Lebesgue measure, `MemLp f ⊤ (volume.restrict K)` implies `MemLp f 1 (volume.restrict K)`).

## Comparison

1. **Resolution of earlier objection:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/SobolevLines.lean` and `lean/AnalysisBase/Sobolev/SobolevLines.lean`. The statement now covers the full range $1 \le p \le \infty$, and the Fidelity section accurately explains the extension to $p = \infty$ from $p = 1$ via $L^\infty_{\mathrm{loc}} \subset L^1_{\mathrm{loc}}$.
2. **Note vs. Lean/Challenge:** The Lean and challenge signatures match each other verbatim. (The three missing closing braces in LaTeX subscripts and the pre-refresh generated block noted at `d630031f` were fixed in commit `1196b2ddf` without altering the Lean, challenge, or mathematical statement.)
3. **Other aspects:** The note accurately documents the omission of the precise-representative identification, the $C^1_c$ test functions, `AbsolutelyContinuousOnInterval`, and `HasDerivAt` (preventing junk derivatives). Since $p \ge 1$ gives local integrability and $\varphi$ has compact support, neither integral nor `deriv φ` relies on junk values.
4. **Coherence:** No mechanical warnings for `Sobolev-One-Variable-Absolutely-Continuous`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{p : ℝ≥0∞}` | source | Local integrability exponent $p$ in Evans–Gariepy Theorem 4.20, extended to $[1, \infty]$ per `plan.md` section 14 endpoint rule. |
| `(hp : 1 ≤ p)` | source | Lower exponent bound $1 \le p \le \infty$ ensuring local integrability. |
| `{u g : ℝ → ℝ}` | source | Function $u$ and candidate weak derivative $g$ on $\mathbb{R}$. |
| `(hu : ∀ K : Set ℝ, IsCompact K → MemLp u p (volume.restrict K))` | source | $u \in L^p_{\mathrm{loc}}(\mathbb{R})$ hypothesis in Theorem 4.20. |
| `(hg : ∀ K : Set ℝ, IsCompact K → MemLp g p (volume.restrict K))` | source | $g \in L^p_{\mathrm{loc}}(\mathbb{R})$ hypothesis in Theorem 4.20. |

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses and faithfully formalizes Evans–Gariepy §4.9.1 Theorem 4.20.
