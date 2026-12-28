# Fidelity comparison: `AG-Relaxed-Existence`

Rechecked on 11 December 2026; the statement is unchanged.

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Existence.md`
- **Lean declaration:** `CrowdCollision.relaxed_existence` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (lines 636–638)
- **Challenge config:** `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026` (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Theorem 5.4, `thm:relaxed_dense_existence`, lines 1356–1385)
- **Fingerprint:** `712ad5553ab6b748487b23f1bb79cee7e016dae5f9a417b3b36eac05d1a077fd`

## Premises reconstructed from the source

From Theorem 5.4 (`thm:relaxed_dense_existence`, lines 1356–1385), together with Assumptions A2 (`ass:dense_boundary`, lines 612–620) and A3 (`ass:dense_lifting`, lines 726–742) and Section 5's definitions of $\mathcal{B}$ (`eq:relaxed_class_B`) and $\mathcal{J}$ (`eq:relaxed_energy`):

- **Domain $\Omega \subset \mathbb{R}^2$** (Assumption A2): bounded, open, connected, simply connected planar domain with Lipschitz boundary.
- **Boundary lifting $\psi_b : \Omega \to \mathbb{R}$** (Assumption A3): $\psi_b \in \mathcal{A}$, i.e., $\psi_b \in W^{1,1}(\Omega)$ with $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$ (representing the boundary data $g_b$ in the paper's convention documented in `examples/AshrafyanGomes2026/CONVENTIONS.md`).
- **Conclusion:** There exists $\psi \in \mathcal{B}$ such that $\mathcal{J}[\psi] \le \mathcal{J}[\chi]$ for every $\chi \in \mathcal{B}$, where $\mathcal{B} = \{\varphi \in W^{1,1}(\Omega) : TD^2\varphi \in \mathcal{M}(\Omega; \mathbb{R}^2),\, \varphi - \psi_b \in W^{1,1}_0(\Omega)\}$ and $\mathcal{J}[\varphi] = \pi^{-1} |TD^2\varphi|(\Omega)$. Since $\psi_b \in \mathcal{A} \subseteq \mathcal{B}$, $\mathcal{B}$ is nonempty and the attained minimum is finite ($\mathcal{J}[\psi] \le \mathcal{J}[\psi_b] < +\infty$).

## Lean statement

```lean
theorem relaxed_existence {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb) :
    ∃ ψ ∈ classB Ω ψb, ∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Theorem 5.4, line 1358; Assumption A2, line 612). |
| `{ψb : ℝ × ℝ → ℝ}` | typing | Boundary lifting $\psi_b$ on $\Omega$ (Theorem 5.4, line 1359; Assumption A3, line 726; `CONVENTIONS.md`). |
| `(hA : DenseAssumptions Ω ψb)` | source | Bundles Assumptions A2 and A3 (`ass:dense_boundary` and `ass:dense_lifting`, cited verbatim in Theorem 5.4, lines 1358–1359); fields checked individually below. |
| `hA.isOpen : IsOpen Ω` | source | Assumption A2 (`ass:dense_boundary`, line 615): $\Omega$ is open. |
| `hA.bounded : Bornology.IsBounded Ω` | source | Assumption A2 (`ass:dense_boundary`, line 615): $\Omega$ is bounded. |
| `hA.connected : IsConnected Ω` | source | Assumption A2 (`ass:dense_boundary`, line 615): a domain in $\mathbb{R}^2$ is connected (and nonempty, matching `IsConnected`). |
| `hA.simplyConnected : SimplyConnectedSpace Ω` | source | Assumption A2 (`ass:dense_boundary`, line 615): $\Omega$ is simply connected. |
| `hA.lipschitz : HasLipschitzBoundary Ω` | source | Assumption A2 (`ass:dense_boundary`, line 615): $\Omega$ has a Lipschitz boundary. |
| `hA.lifting : ψb ∈ classA Ω ψb` | source | Assumption A3 (`ass:dense_lifting`, lines 726–742): $\psi_b \in W^{1,1}(\Omega)$ with $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$ and trivial trace difference $\psi_b - \psi_b = 0 \in W^{1,1}_0(\Omega)$. |

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to Theorem 5.4.** The conclusion `∃ ψ ∈ classB Ω ψb, ∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ` states directly that `energyB Ω` ($\mathcal{J}$) attains its minimum on `classB Ω ψb` ($\mathcal{B}$).
2. **Finiteness of the minimum and `ENNReal` codomain.** Although `energyB Ω` takes values in `ENNReal`, every member `φ ∈ classB Ω ψb` satisfies `TD2Variation Ω φ < ⊤` by definition of `classB`, so `energyB Ω φ = ENNReal.ofReal π⁻¹ * TD2Variation Ω φ < ⊤` for all competitors and for the minimizer `ψ`. Because `hA.lifting : ψb ∈ classA Ω ψb` implies `ψb ∈ classB Ω ψb` (an $L^1$ density of $TD^2\psi_b$ yields finite total variation `TD2Variation Ω ψb < ⊤`), `classB Ω ψb` is nonempty and the attained minimum is finite.
3. **Witness dependencies.** The existential witness `ψ` is introduced after `Ω`, `ψb`, and `hA`, and before the universal quantifier `∀ χ ∈ classB Ω ψb`, so `ψ` may depend on `(Ω, ψb)` and is independent of `χ`. No spurious quantifier nesting or unintended constant witness occurs.
4. **Non-vacuity.** The hypotheses are satisfied by concrete instances such as the unit square $\Omega = (0,1)^2$ with $\psi_b = 0$, where `0 ∈ classB Ω 0` minimizes `energyB Ω` with value `0`. The statement does not depend on `TD2WeakStar` or any other defective auxiliary definition.
5. **Challenge configuration and mechanical checks.** `CrowdCollision.relaxed_existence` is listed as a target in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json` with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch, and no 0-argument `Prop` declarations are involved. The note prose in `AG-Relaxed-Existence.md` accurately states Theorem 5.4 and distinguishes attainment from Theorem 5.6's relaxation identity.

Verdict: PASS
