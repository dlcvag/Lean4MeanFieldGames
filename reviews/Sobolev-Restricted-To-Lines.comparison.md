Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.
Rechecked on 11 December 2026; the statement is unchanged.

# Audit Comparison: Sobolev-Restricted-To-Lines

- **Note:** `vault/AnalysisBase/Sobolev/Sobolev-Restricted-To-Lines.md`
- **Lean declaration:** `AnalysisBase.Sobolev.sobolev_restricted_to_lines`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevLines`
- **Fingerprint:** `2a6e09c2058d429201e2dede0d809d9f6a7b1455decebf9f324277909508f29b` (previously `e9c91271ca44cbff1647a294cd245b55fa386ef26e82b3d164ea5bcb3eb4c040`)
- **Source:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.9.2, Theorem 4.21, p. 189.

## Source Reconstruction

In Evans–Gariepy (2015), §4.9.2, Theorem 4.21 (p. 189), for $1 \le p < \infty$ (the standing exponent convention of Chapter 4 in Evans–Gariepy), $f \in W^{1,p}_{\mathrm{loc}}(\mathbb{R}^n)$ if and only if $f$ has a representative (in fact, the precise representative $f^*$) that is absolutely continuous on almost every line segment parallel to each coordinate axis, with classical partial derivatives belonging to $L^p_{\mathrm{loc}}(\mathbb{R}^n)$.

When formulated for a single coordinate direction $i \in \operatorname{Fin} n$ and a prescribed pair $(u, g)$ in $L^p_{\mathrm{loc}}(\mathbb{R}^n)$ as an equivalence between the weak directional derivative identity $\int u \partial_i \varphi = -\int g \varphi$ ($\forall \varphi \in C^1_c(\mathbb{R}^n)$) and existence of a representative $v = u$ a.e. that is locally absolutely continuous along almost every line in direction $e_i$ with derivative $g$ a.e. along that line, the conclusion does not depend on $p$ at all, and the proof uses only local integrability ($L^p_{\mathrm{loc}}(\mathbb{R}^n) \subset L^1_{\mathrm{loc}}(\mathbb{R}^n)$), which holds for all $1 \le p \le \infty$ including $p = \infty$ (since every compact $K \subset \mathbb{R}^n$ has finite Lebesgue measure, `MemLp f ⊤ (volume.restrict K)` implies `MemLp f 1 (volume.restrict K)`).

## Comparison

1. **Resolution of earlier objection:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/SobolevLines.lean` and `lean/AnalysisBase/Sobolev/SobolevLines.lean`. The statement now covers the full range $1 \le p \le \infty$, and the Fidelity section accurately explains the extension to $p = \infty$ from $p = 1$ via $L^\infty_{\mathrm{loc}} \subset L^1_{\mathrm{loc}}$.
2. **Note vs. Lean/Challenge:** The Lean signature, challenge signature, and note's generated signature match verbatim. (The two missing closing braces in LaTeX subscripts noted at `90fd3c74` were fixed in commit `1196b2ddf` without altering the Lean, challenge, or mathematical statement.)
3. **Other aspects:** The directional single-coordinate formulation, base-point vs. transverse-point parameterization, omission of the precise-representative identification, $C^1_c$ tests, `AbsolutelyContinuousOnInterval`, and `HasDerivAt` are all clearly documented and prevent junk values.
4. **Coherence:** No mechanical warnings for `Sobolev-Restricted-To-Lines`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Ambient Euclidean dimension $n$ in Evans–Gariepy Theorem 4.21. |
| `{p : ℝ≥0∞}` | source | Local integrability exponent $p$ in Evans–Gariepy Theorem 4.21, extended to $[1, \infty]$ per `plan.md` section 14 endpoint rule. |
| `(hp : 1 ≤ p)` | source | Lower exponent bound $1 \le p \le \infty$ ensuring local integrability. |
| `(i : Fin n)` | source | Coordinate direction index $i$ (entails $n \ge 1$). |
| `{u g : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $u$ and candidate weak partial derivative $g$ on $\mathbb{R}^n$. |
| `(hu : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → MemLp u p (volume.restrict K))` | source | $u \in L^p_{\mathrm{loc}}(\mathbb{R}^n)$ hypothesis in Theorem 4.21. |
| `(hg : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → MemLp g p (volume.restrict K))` | source | $g \in L^p_{\mathrm{loc}}(\mathbb{R}^n)$ hypothesis in Theorem 4.21. |

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses and faithfully formalizes Evans–Gariepy §4.9.2 Theorem 4.21.
