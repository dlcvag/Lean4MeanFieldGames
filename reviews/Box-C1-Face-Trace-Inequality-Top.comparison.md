Verdict: PASS

# Audit Comparison: Box-C1-Face-Trace-Inequality-Top

- **Note:** `vault/AnalysisBase/Sobolev/Box-C1-Face-Trace-Inequality-Top.md`
- **Lean declaration:** `AnalysisBase.Sobolev.box_c1_face_trace_le_top`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.BoxTrace`
- **Fingerprint:** `dfd7864e449537ec4c7012c920459cb2eacfd828e213117847474634a1999787`
- **Sources:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1, step 1 of the proof, p. 272 (contextual finite-exponent source; tagged `project-lemma` as the $p = \infty$ endpoint companion to `Box-C1-Face-Trace-Inequality`).

## Source Reconstruction & Proof Sketch

This note is the $p = \infty$ endpoint companion to `Box-C1-Face-Trace-Inequality` (whose finite-exponent constants $\ell_i^{-1/p}$ and $\ell_i^{1 - 1/p}$ specialize at $p = \infty$ to $1$ and $\ell_i = b_i - a_i$).

**Proof sketch:** Let $Q = \prod_{j=0}^n [a_j, b_j]$ with $a \le b$ and $a_i < b_i$, $Q_i = \prod_{j \neq i} [a_j, b_j]$, and $c \in [a_i, b_i]$.
- If $a_j = b_j$ for some $j \neq i$, then $\operatorname{volume}(Q_i) = 0$, so the left-hand `eLpNorm ... ⊤` is $0 \le \text{RHS}$.
- Otherwise $a_j < b_j$ for every $j \in \{0, \ldots, n\}$, so $Q$ is the closure of its nonempty open interior $\prod_j (a_j, b_j)$. Since $u$ is continuous on $Q$, for every $x \in Q$ and $\varepsilon > 0$, $\{z \in Q : |u(z)| > |u(x)| - \varepsilon\}$ meets the open interior in a nonempty open set of positive Lebesgue measure, hence $|u(x)| \le \|u\|_{L^\infty(Q)}$ for every $x \in Q$ (including $x = \iota_i(c, y)$ for every $y \in Q_i$). Taking the essential supremum over $y \in Q_i$ gives $\|u(\iota_i(c, \cdot))\|_{L^\infty(Q_i)} \le \|u\|_{L^\infty(Q)} \le \|u\|_{L^\infty(Q)} + (b_i - a_i) \|\partial_i u\|_{L^\infty(Q)}$.
- Note that `hi : a i < b i` is genuinely necessary: if $a_i = b_i$ and $a_j < b_j$ for all $j \neq i$ (or $n = 0$), then $\operatorname{volume}(Q) = 0$ (so $\text{RHS} = 0$) while $\operatorname{volume}(Q_i) > 0$ (so for $u \equiv 1$, $\text{LHS} = 1 > 0$).

## Comparison

1. **Restricted-statement & project-lemma check:** Tagged `project-lemma` as the $p = \infty$ endpoint of `Box-C1-Face-Trace-Inequality`. Title, Statement, and Fidelity explicitly state that it is a local $C^1$ coordinate-box estimate at $p = \infty$ and explain both the relation to Evans §5.5 Theorem 1 and why the derivative term is retained to match the finite-exponent constants. Satisfies the 22 November 2026 rulings (`decided 22 November 2026 in plan.md section 7`).
2. **Note vs. Lean:** Exact match. Every binder and the `eLpNorm ... ⊤` inequality match `Challenges/AnalysisBase/Sobolev/BoxTrace.lean` verbatim.
3. **Constants:** Explicit constants `1` and `b i - a i`, independent of `u` and `c`.
4. **Vacuity, junk values, and edge cases:**
   - `hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x` ensures `fderiv ℝ u x` is the genuine Fréchet derivative everywhere on the box (no junk 0).
   - `n = 0`, degenerate transverse sides ($a_j = b_j$ for $j \neq i$), and both faces $c = a_i, b_i$ as well as interior slices are all handled cleanly.
5. **Coherence:** No coherence warnings for `Box-C1-Face-Trace-Inequality-Top`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | ruled | Transverse dimension (box in $\mathbb{R}^{n+1}$ restricting Evans's general domain; decided 22 November 2026 in plan.md section 7). |
| `{a b : Fin (n + 1) → ℝ}` | ruled | Opposite corners of the coordinate box $[a, b]$ (decided 22 November 2026 in plan.md section 7). |
| `(hab : a ≤ b)` | ruled | Nonemptiness of the closed box $[a, b]$ (decided 22 November 2026 in plan.md section 7). |
| `(i : Fin (n + 1))` | ruled | Normal coordinate direction of the face/slice (decided 22 November 2026 in plan.md section 7). |
| `(hi : a i < b i)` | ruled | Strict positivity of the normal side length $b_i - a_i > 0$ (genuinely necessary since $a_i = b_i$ makes the box measure 0 while the face measure can be positive; decided 22 November 2026 in plan.md section 7). |
| `{u : (Fin (n + 1) → ℝ) → ℝ}` | source | Real-valued function on $\mathbb{R}^{n+1}$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | ruled | Restriction to $C^1$ functions near the box as a stepping-stone estimate (decided 22 November 2026 in plan.md section 7). |
| `{c : ℝ}` | ruled | Slice coordinate in the $i$-th direction (decided 22 November 2026 in plan.md section 7). |
| `(hc : c ∈ Set.Icc (a i) (b i))` | ruled | Slice lies within $[a_i, b_i]$ (includes both faces and interior slices; decided 22 November 2026 in plan.md section 7). |
