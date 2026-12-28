# Audit comparison: `Box-Rellich-Subsequence`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.7, Theorem 1 (p. 286) and Remark (p. 289); H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 9.16 (p. 285).
- **Premises in source:**
  - A bounded open domain $U \subseteq \mathbb{R}^n$ with $C^1$ boundary (here replaced by a closed coordinate box $Q = \prod_{i=1}^n [a_i, b_i]$).
  - An exponent $1 \le p \le \infty$ (both Evans p. 289 and Brezis p. 285 include the compact embedding $W^{1,\infty}(U) \hookrightarrow C(\bar{U}) \hookrightarrow L^\infty(U)$ at $p = \infty$).
  - A bounded sequence $(u_k)$ in $W^{1,p}(U)$ (here restricted to globally $C^1$ functions with uniform bound on $\|u_k\|_{L^p(Q)} + \sum_i \|\partial_i u_k\|_{L^p(Q)}$).
- **Conclusion in source:** $(u_k)$ has a subsequence converging strongly in $L^p(U)$ (for all $1 \le p \le \infty$).

## Binder table

Target declaration: `AnalysisBase.Sobolev.box_c1_rellich_subsequence` in `Challenges.AnalysisBase.Sobolev.BoxRellich`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (includes $n = 0$). |
| `(a b : Fin n → ℝ)` | source | Coordinate endpoints of the closed box $Q = \prod_i [a_i, b_i]$ (no ordering assumed; nonpositive side lengths give zero measure). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p \in [1, \infty]$ of Rellich–Kondrachov. |
| `[Fact (1 ≤ p)]` | source | Lower bound $1 \le p \le \infty$ of Rellich–Kondrachov (and typeclass witness required by `Lp`). |
| `{u : ℕ → (Fin n → ℝ) → ℝ}` | source | Sequence of functions $u_k$. |
| `(hu_c1 : ∀ k, ContDiff ℝ 1 (u k))` | ruled | Restricts $W^{1,p}$ to globally $C^1$ functions; satisfies the restricted-statement rule decided 22 November 2026 in `plan.md` section 7 (named in title and Statement, true as written, explained in Fidelity). |
| `(hu_lp : ∀ k, MemLp (u k) p (volume.restrict (Set.Icc a b)))` | typing | Needed to form `(hu_lp (φ k)).toLp (u (φ k))` in the conclusion (automatic from continuity on the compact box `Icc a b`). |
| `{C : ℝ}` | source | Uniform bound constant $C$ on the $W^{1,p}$ norm (truncated to $C_+ = \max(C, 0)$ by `ENNReal.ofReal C`). |
| `(hC : ∀ k, eLpNorm (u k) p ... + ∑ i, eLpNorm (∂_i u_k) p ... ≤ ENNReal.ofReal C)` | source | Uniform bound on the function and coordinate-derivative $L^p$ norms on $Q$. |

## Comparison and resolution of earlier objection

- **Resolution of earlier objection:** The previous excess hypothesis `(hp : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/BoxRellich.lean` and `lean/AnalysisBase/Sobolev/BoxRellich.lean`. The theorem now covers the full range $1 \le p \le \infty$, matching Evans (p. 289) and Brezis (Theorem 9.16, p. 285), including both endpoints $p = 1$ and $p = \infty$.
- **Note vs. Lean/Challenge:** The Lean signature, challenge signature, and note's generated signature match verbatim. The note accurately documents the global $C^1$ restriction, the box domain with corners, `ENNReal.ofReal C` truncation for negative $C$, and the $n = 0$ and nonpositive-side-length edge cases.
- **Witnesses and dependencies:** The existential limit `f : Lp ℝ p (volume.restrict (Set.Icc a b))` and strictly increasing subsequence `φ : ℕ → ℕ` may depend on the sequence `u` and parameters `(n, a, b, p, C)`, matching the sequential compactness statement in the sources.
- **Coherence warnings:** None reported by `mfg.py coherence` for `Box-Rellich-Subsequence`.

## Verdict

Theorem verdict: **PASS**. With `(hp : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses and faithfully formalizes the sequential Rellich compactness theorem for $C^1$ functions on a box.
