# Fidelity audit: `AG-W11-Convergence`

Rechecked on 11 December 2026: the Lean definition `CrowdCollision.TendstoW11` is unchanged since commit `91c73343`, and the prose `## Statement` in `vault/Papers/AshrafyanGomes2026/AG-W11-Convergence.md` was revised in `b9e8a6d39` to qualify weak-gradient uniqueness and equivalence with the paper's convergence to open sets `Ω` (noting the empty-interior non-uniqueness behavior). Every row of the binder table and every definition verdict still holds.

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-W11-Convergence.md`
- **Lean declaration:** `CrowdCollision.TendstoW11` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:300-307`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:322-329`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 (`sec:notation`, line 394), Lemma 5.1 (line 1182), Proposition 5.2 (line 1274), Corollary 5.3 (line 1321), Theorem 5.5 (line 1409), equation `eq:J_rel_definition` (line 1674), Theorem 5.6 (line 1751)
- **Fingerprint:** `34f8e5d3f78525de6eda2e121c1dd3df652f677154d7309b0fe6e0fde3bf55bd`

## Premises from the source (before reading Lean)

Throughout Section 5 (Lemma 5.1, Proposition 5.2, Corollary 5.3, Theorem 5.5, equation `eq:J_rel_definition`, Theorem 5.6), the paper writes $\psi_n \to \psi$ in $W^{1,1}(\Omega)$ for strong Sobolev norm convergence on a planar open domain $\Omega \subset \mathbb{R}^2$:
- $\psi \in W^{1,1}(\Omega)$ and $\psi_n \in W^{1,1}(\Omega)$ for every $n \in \mathbb{N}$ (each function and its weak gradient $D\psi = (h_1, h_2)$, $D\psi_n = (g_{1,n}, g_{2,n})$ belong to $L^1(\Omega)$);
- $\|\psi_n - \psi\|_{W^{1,1}(\Omega)} = \int_\Omega |\psi_n - \psi|\,dx\,dy + \int_\Omega |D\psi_n - D\psi|\,dx\,dy \to 0$ as $n \to \infty$ (equivalently with the $\ell^1$ gradient norm $|g_{1,n} - h_1| + |g_{2,n} - h_2|$, since $|v|_2 \le |v|_1 \le \sqrt{2}\,|v|_2$ on $\mathbb{R}^2$).

Key soundness checks for Lean: every $\psi_n$, $\psi$, and weak-gradient component must be explicitly required to be integrable on $\Omega$ (so the Bochner integral cannot collapse to a junk `0` for non-integrable functions), and the weak-gradient relation `HasWeakGrad` must bind $(g_{1,n}, g_{2,n})$ to $\psi_n$ and $(h_1, h_2)$ to $\psi$.

## Binder and hypothesis table

`CrowdCollision.TendstoW11` takes three arguments and uses no project-defined structures or bundles as parameters (it relies on `HasWeakGrad` from `MainTheorems.lean:118`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Section 2, line 394; Section 5, lines 1182, 1274, 1409, 1674). |
| `ψs : ℕ → ℝ × ℝ → ℝ` | `source` | Sequence $\{\psi_n\}_{n \in \mathbb{N}}$ of functions (lines 1180–1182, 1273, 1408, 1673). |
| `ψ : ℝ × ℝ → ℝ` | `source` | Target limit function $\psi$ (lines 1182, 1273, 1408, 1673). |

## Definition evaluation

1. **Body:**
   - `∃ (g₁ g₂ : ℕ → ℝ × ℝ → ℝ) (h₁ h₂ : ℝ × ℝ → ℝ), (IntegrableOn ψ Ω ∧ IntegrableOn h₁ Ω ∧ IntegrableOn h₂ Ω ∧ HasWeakGrad Ω ψ h₁ h₂) ∧ (∀ n, IntegrableOn (ψs n) Ω ∧ IntegrableOn (g₁ n) Ω ∧ IntegrableOn (g₂ n) Ω ∧ HasWeakGrad Ω (ψs n) (g₁ n) (g₂ n)) ∧ Filter.Tendsto (fun n => ∫ p in Ω, (|ψs n p - ψ p| + |g₁ n p - h₁ p| + |g₂ n p - h₂ p|)) Filter.atTop (nhds 0)`.
   - Requires $\psi \in W^{1,1}(\Omega)$ and $\psi_n \in W^{1,1}(\Omega)$ for every $n$ with genuine weak gradients `HasWeakGrad Ω ψ h₁ h₂` and `HasWeakGrad Ω (ψs n) (g₁ n) (g₂ n)`.
   - Because all six functions $\psi, \psi_n, h_1, h_2, g_{1,n}, g_{2,n}$ are `IntegrableOn` on $\Omega$, the nonnegative integrand $|\psi_n - \psi| + |g_{1,n} - h_1| + |g_{2,n} - h_2|$ is guaranteed integrable on $\Omega$ for every $n$, completely eliminating any junk-integral fallback.
   - Using $|g_{1,n} - h_1| + |g_{2,n} - h_2|$ instead of $\sqrt{(g_{1,n} - h_1)^2 + (g_{2,n} - h_2)^2}$ gives an equivalent norm within a factor of $\sqrt{2}$ pointwise, hence defines the exact same convergence notion.
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → (ℕ → ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop`, matching the package's function and domain types.
3. **Representative independence and well-definedness:**
   - Depends only on the a.e. equivalence classes of $\psi_n$ and $\psi$ on $\Omega$: `IntegrableOn`, `HasWeakGrad`, and the integral over `Ω` are all invariant under changing functions on null sets or outside $\Omega$.
   - On any open set $\Omega$ (the setting of every theorem in the paper), weak gradients are unique a.e. on $\Omega$ (by testing against $C_c^\infty(\Omega)$), so the existential quantifier over weak gradients $(g_1, g_2, h_1, h_2)$ is independent of representative choice. (On degenerate non-open sets with empty interior, `IsTestFn Ω` is empty and weak gradients are non-unique; all downstream theorems assume `IsOpen Ω`.)
4. **Characterization of what the source means (not merely consistency):**
   - Strictly characterizes strong convergence $\psi_n \to \psi$ in $W^{1,1}(\Omega)$ on open sets $\Omega \subset \mathbb{R}^2$: it holds iff $\psi_n, \psi \in W^{1,1}(\Omega)$ for all $n$ and $\|\psi_n - \psi\|_{W^{1,1}(\Omega)} \to 0$.
5. **Independence of arbitrary choices:**
   - Pure `Prop` using existential quantification over weak gradients (unique a.e. on open sets); no `Classical.choose`, division, or junk/fallback values.

## Comparison checks

- **Source against note:** Faithful. The note accurately states strong $W^{1,1}(\Omega)$ convergence, notes that membership in $W^{1,1}(\Omega)$ for $\psi$ and every $\psi_n$ is part of the predicate (making the integrand genuinely integrable), and transparently documents the $\ell^1$-vs.-Euclidean norm equivalence in Fidelity.
- **Note against Lean:** Exact match between prose, `MainTheorems.lean:300-307`, and `Spec/Definitions.lean:322-329`. Docstring matches the body.
- **Vacuity and junk values:** Non-vacuous (`ψs n = 0, ψ = 0` passes with `g₁ = g₂ = h₁ = h₂ = 0`; `ψs n = 1, ψ = 0` on a nonempty bounded open $\Omega$ fails; non-$W^{1,1}$ functions fail). No junk integrals are possible because integrability of all terms is conjoined.
- **Readability:** Clear, direct, and standard Sobolev convergence predicate.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1168 notes, 0 problems` with zero mechanical warnings for `AG-W11-Convergence` (no zero-argument `Prop` definitions in its closure).
