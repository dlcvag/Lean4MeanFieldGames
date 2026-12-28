# Fidelity comparison: `AG-Strict-Recovery`

Rechecked on 12 December 2026 against fingerprint `36327c1249144fa7ce0a8d856c00530e5168004935683450b43c8a998e8ebe10`: the note prose and the signature of `CrowdCollision.strict_recovery` (`MainTheorems.lean:649-656`, `Recovery.lean:37-43`) are unchanged since `117d61e1`. The fingerprint refreshed because the dependency `CrowdCollision.TD2WeakStar` was strengthened in commit `4e90aedcf` to include the uniform total variation bound `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)`, directly matching full $(C_0(\Omega; \mathbb{R}^2))^*$ weak-$*$ convergence. Every binder row and verdict remains PASS.

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Strict-Recovery.md`
- **Lean declaration:** `CrowdCollision.strict_recovery` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (lines 649–656; proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Recovery.lean:37-43`)
- **Challenge config:** `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026` (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Theorem 5.5, `thm:TD_strict_recovery`, lines 1398–1658)
- **Fingerprint:** `36327c1249144fa7ce0a8d856c00530e5168004935683450b43c8a998e8ebe10` (earlier audit at `117d61e1`: `95e7e4ac9d76650ae51aa140a456af8ff89c3366037578828373c69e89e999e7`)

## Premises reconstructed from the source

From Theorem 5.5 (`thm:TD_strict_recovery`, lines 1398–1420) and the remark immediately following its proof (lines 1647–1658):

- **Stated hypotheses in Theorem 5.5 (lines 1400–1401):**
  - Assumptions A2 (`ass:dense_boundary`: $\Omega \subset \mathbb{R}^2$ bounded, open, connected, simply connected with Lipschitz boundary) and A3 (`ass:dense_lifting`: $\psi_b \in \mathcal{A}$).
  - $\psi \in \mathcal{B}$, i.e., $\psi \in W^{1,1}(\Omega)$, $|TD^2\psi|(\Omega) < \infty$, and $\psi - \psi_b \in W^{1,1}_0(\Omega)$.
- **Source remark on generality (lines 1647–1650):** The proof applies to every $\psi \in \mathcal{X}_T(\Omega)$ on an arbitrary bounded open set $\Omega$ (and in fact never uses boundedness of $\Omega$, only openness).
- **Conclusion (lines 1401–1419):** For every $\psi \in \mathcal{B}$, there exists a sequence $\{\psi_k\}_{k \in \mathbb{N}} \subset \mathcal{A} \cap C^\infty(\Omega)$ such that:
  1. $\psi_k \in \mathcal{A}$ and $\psi_k \in C^\infty(\Omega)$ for every $k$;
  2. $\psi_k - \psi \in W^{1,1}_0(\Omega)$ for every $k$;
  3. $\psi_k \to \psi$ strongly in $W^{1,1}(\Omega)$;
  4. $TD^2\psi_k \overset{*}{\rightharpoonup} TD^2\psi$ weak-$*$ in $\mathcal{M}(\Omega; \mathbb{R}^2)$;
  5. $|TD^2\psi_k|(\Omega) \to |TD^2\psi|(\Omega)$ (`eq:TD_strict_recovery_variation`);
  6. Consequently, $J[\psi_k] \to \mathcal{J}[\psi]$.

## Lean statement

```lean
theorem strict_recovery {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : ψ ∈ classB Ω ψb) :
    ∃ ψs : ℕ → ℝ × ℝ → ℝ,
      (∀ k, ψs k ∈ classA Ω ψb ∧ ContDiffOn ℝ ∞ (ψs k) Ω ∧ MemW110 Ω (fun p => ψs k p - ψ p)) ∧
      TendstoW11 Ω ψs ψ ∧ TD2WeakStar Ω ψs ψ ∧
      Tendsto (fun k => TD2Variation Ω (ψs k)) atTop (𝓝 (TD2Variation Ω ψ)) ∧
      Tendsto (fun k => ENNReal.ofReal (energyA Ω (ψs k))) atTop (𝓝 (energyB Ω ψ)) := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Theorem 5.5, line 1400; remark at line 1648). |
| `(hΩ : IsOpen Ω)` | source | $\Omega$ is open (part of Assumption A2, line 615, and line 1648; remaining A2–A3 hypotheses are omitted, making the Lean theorem strictly stronger — verified in the proof sketch below per `plan.md` section 14). |
| `{ψb : ℝ × ℝ → ℝ}` | typing | Boundary lifting $\psi_b$ parametrizing $\mathcal{B} = \text{classB }\Omega\ \psi_b$ and $\mathcal{A} = \text{classA }\Omega\ \psi_b$ (Theorem 5.5, lines 1400–1403; `CONVENTIONS.md`). |
| `{ψ : ℝ × ℝ → ℝ}` | typing | Element $\psi$ of $\mathcal{B}$ to be approximated (Theorem 5.5, line 1401). |
| `(hψ : ψ ∈ classB Ω ψb)` | source | Stated verbatim in Theorem 5.5 (line 1401): $\psi \in \mathcal{B}$, i.e., `MemW11 Ω ψ`, `TD2Variation Ω ψ < ⊤`, and `MemW110 Ω (fun p => ψ p - ψb p)`. |

## Generalization check (`plan.md` section 14)

The Lean statement omits boundedness, connectedness, simple connectedness, Lipschitz boundary (the rest of Assumption A2), and `ψb ∈ classA Ω ψb` (Assumption A3), assuming only `IsOpen Ω` and `ψ ∈ classB Ω ψb`. This strictly strengthens Theorem 5.5 and holds on every open set $\Omega \subseteq \mathbb{R}^2$:

- **Proof sketch on arbitrary open $\Omega \subseteq \mathbb{R}^2$:**
  - If $\Omega = \emptyset$, the constant zero sequence satisfies every conjunct trivially (`classA ∅ ψb`, `ContDiffOn ℝ ∞ _ ∅`, `MemW110 ∅`, `TendstoW11 ∅`, `TD2WeakStar ∅` with zero measures, and variations/energies identically $0$).
  - For any nonempty open $\Omega \subseteq \mathbb{R}^2$ (bounded or unbounded, possibly disconnected or non-Lipschitz), $\Omega$ is a $\sigma$-compact manifold admitting a countable locally finite nonnegative smooth partition of unity $\{\varphi_i\}_{i \ge 1} \subset C_c^\infty(\Omega)$ with $\sum_i \varphi_i = 1$ on $\Omega$. Since $\psi \in W^{1,1}(\Omega)$ and $\mu := TD^2\psi$ is a finite Radon vector measure on $\Omega$ (`TD2Variation Ω ψ < ⊤`), extending $\psi$ and $\mu$ by zero to $\mathbb{R}^2$ and mollifying locally with radii $\delta_{k,i} > 0$ satisfying $B_{\delta_{k,i}}(\operatorname{supp}\varphi_i) \subset \Omega$ (no boundedness of $\Omega$ needed; when $\Omega = \mathbb{R}^2$ any $\delta_{k,i} > 0$ works) and the three bounds (5.16)–(5.18) yields $\psi_k = \sum_i \varphi_i \psi_{\delta_{k,i}} \in C^\infty(\Omega)$ with $\|\psi_k - \psi\|_{W^{1,1}(\Omega)} \le 1/k$ and $\psi_k - \psi \in W^{1,1}_0(\Omega)$ (as a convergent series of compactly supported $W^{1,1}(\Omega)$ functions, each in $W^{1,1}_0(\Omega)$). By linearity of $W^{1,1}_0(\Omega)$, $\psi_k - \psi_b = (\psi_k - \psi) + (\psi - \psi_b) \in W^{1,1}_0(\Omega)$ without needing $\psi_b \in \mathcal{A}$. The product rule and Tonelli's theorem against the finite measure $|\mu|$ (valid on unbounded $\Omega$) yield $\|TD^2\psi_k\|_{L^1(\Omega)} \le (1 + 1/k)|\mu|(\Omega) + 1/k < \infty$, giving $\psi_k \in \mathcal{A}$, $\limsup_k |TD^2\psi_k|(\Omega) \le |TD^2\psi|(\Omega)$, and combined with $W^{1,1}$-lower semicontinuity, $|TD^2\psi_k|(\Omega) \to |TD^2\psi|(\Omega)$, $J[\psi_k] \to \mathcal{J}[\psi]$, and weak-$*$ convergence $TD^2\psi_k \overset{*}{\rightharpoonup} TD^2\psi$.

*(Minor note on prose: `AG-Strict-Recovery.md` line 33 states that line 1647 of the paper remarks the proof uses only that $\Omega$ is open; strictly speaking, line 1647 writes "an arbitrary bounded open set $\Omega$". As verified above, boundedness is indeed unused in the proof.)*

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to all six conclusions of Theorem 5.5.**
   - `ψs k ∈ classA Ω ψb` and `ContDiffOn ℝ ∞ (ψs k) Ω`: For open `Ω`, `ContDiffOn ℝ ∞ f Ω` (where `∞ = (⊤ : ℕ∞) : WithTop ℕ∞`) is smooth $C^\infty(\Omega)$ on the open set $\Omega$, without requiring smoothness up to $\partial\Omega$, matching lines 1403 and 1654–1658.
   - `MemW110 Ω (fun p => ψs k p - ψ p)`: matches $\psi_k - \psi \in W^{1,1}_0(\Omega)$ (line 1406).
   - `TendstoW11 Ω ψs ψ`: matches strong convergence $\psi_k \to \psi$ in $W^{1,1}(\Omega)$ (lines 1408–1409).
   - `TD2WeakStar Ω ψs ψ` together with `Tendsto (fun k => TD2Variation Ω (ψs k)) atTop (𝓝 (TD2Variation Ω ψ))`: Commit `4e90aedcf` strengthened `TD2WeakStar` (now audited PASS in `AG-TD2-Weak-Star`) to include the uniform total variation bound `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)`, so `TD2WeakStar Ω ψs ψ` directly characterizes full weak-$*$ convergence in $\mathcal{M}(\Omega; \mathbb{R}^2) = (C_0(\Omega; \mathbb{R}^2))^*$, and the variation limit captures strict variation convergence (`eq:TD_strict_recovery_variation`).
   - `Tendsto (fun k => ENNReal.ofReal (energyA Ω (ψs k))) atTop (𝓝 (energyB Ω ψ))`: Because `ψs k ∈ classA Ω ψb`, `energyA Ω (ψs k)` evaluates on the non-junk branch with a nonnegative real value equal to $\pi^{-1} \int_\Omega |TD^2\psi_k|$, and `energyB Ω ψ < ⊤`. Since `ENNReal.ofReal` is a homeomorphism from $[0, \infty)$ onto $[0, \infty) \subset \text{ENNReal}$, this is equivalent to $J[\psi_k] \to \mathcal{J}[\psi]$ in $\mathbb{R}$.
2. **Witness dependencies.** The existential sequence `ψs : ℕ → ℝ × ℝ → ℝ` is introduced after `Ω`, `hΩ`, `ψb`, `ψ`, and `hψ`, so `ψs` may depend on `Ω`, `ψb`, and `ψ`, matching Theorem 5.5 ("for every $\psi \in \mathcal{B}$, there exists a sequence $\{\psi_k\}$...").
3. **Non-vacuity.** The hypotheses are satisfied for every open $\Omega$ and every $\psi \in \mathcal{B}$ (e.g., $\Omega = (0,1)^2$, $\psi_b = 0$, $\psi = 0$, or any Assumption A2–A3 instance with $\psi = \psi_b$).
4. **Challenge configuration and mechanical checks.** `CrowdCollision.strict_recovery` is listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json` (line 31) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports `1328 notes, 0 problems` on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
