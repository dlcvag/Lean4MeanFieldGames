# Fidelity comparison: `AG-Relaxation-Identity`

Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.relaxation_identity_min` (`MainTheorems.lean:473-475`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the two previously audited targets `relaxation_identity` and `iInf_energyB_eq_iInf_energyA` verbatim as one conjunction with no change in hypotheses or conclusions.

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Relaxation-Identity.md`
- **Lean declaration:** `CrowdCollision.relaxation_identity_min` (`MainTheorems.lean:473-475`, proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean` from `relaxation_identity` and `iInf_energyB_eq_iInf_energyA`)
- **Challenge config:** `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026` (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Theorem 5.6, `thm:relaxed_dense_relaxation_identity`, lines 1664–1783)
- **Fingerprint:** `0f046db53c84481d08bc38308bf6c569bff17d9806037505ca885ef756e391bd`

## Premises reconstructed from the source

From Section 5.4 and Theorem 5.6 (`thm:relaxed_dense_relaxation_identity`, lines 1664–1783):

- **Definitions (lines 1664–1686):** For $\psi \in W^{1,1}(\Omega)$,
  - $J_{\mathrm{rel}}[\psi] := \inf\{\liminf_{k\to\infty} J[\psi_k] : \psi_k \in \mathcal{A},\ \psi_k \to \psi \text{ in } W^{1,1}(\Omega)\}$, with the convention $\inf \emptyset = +\infty$ (`eq:J_rel_definition`).
  - $\overline{\mathcal{J}}[\psi] := \mathcal{J}[\psi]$ if $\psi \in \mathcal{B}$ and $+\infty$ if $\psi \notin \mathcal{B}$.
- **Stated hypotheses of Theorem 5.6 (lines 1694–1696):** Assumptions A2 (`ass:dense_boundary`) and A3 (`ass:dense_lifting`).
- **Conclusions (lines 1695–1707):**
  1. (`eq:relaxation_identity_pointwise`) For every $\psi \in W^{1,1}(\Omega)$, $J_{\mathrm{rel}}[\psi] = \overline{\mathcal{J}}[\psi]$.
  2. (`eq:relaxed_min_equals_unrelaxed_inf`) Consequently, $\min_{\psi \in \mathcal{B}} \mathcal{J}[\psi] = \inf_{\psi \in \mathcal{A}} J[\psi]$ (where attainment of the minimum on $\mathcal{B}$ comes from Theorem 5.4, cited explicitly at line 1770 of the proof).

## Lean statements

```lean
theorem relaxation_identity {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 Ω ψ) : relaxEnergy Ω ψb ψ = extEnergyB Ω ψb ψ := by
  sorry

theorem iInf_energyB_eq_iInf_energyA {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
    ⨅ ψ ∈ classB Ω ψb, energyB Ω ψ = ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `relaxation_identity`: `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Theorem 5.6, line 1694). |
| `relaxation_identity`: `(hΩ : IsOpen Ω)` | source | $\Omega$ is open (part of Assumption A2, line 615; remaining A2–A3 hypotheses are omitted, making the Lean theorem strictly stronger — verified in the proof sketch below per `plan.md` section 14). |
| `relaxation_identity`: `{ψb : ℝ × ℝ → ℝ}` | typing | Boundary lifting $\psi_b$ parametrizing $\mathcal{A}$ and $\mathcal{B}$ (Theorem 5.6, line 1695; `CONVENTIONS.md`). |
| `relaxation_identity`: `{ψ : ℝ × ℝ → ℝ}` | typing | Function $\psi$ on $\Omega$ (Theorem 5.6, line 1696). |
| `relaxation_identity`: `(hψ : MemW11 Ω ψ)` | source | Stated verbatim in Theorem 5.6 (line 1696): "for every $\psi \in W^{1,1}(\Omega)$". |
| `iInf_energyB_eq_iInf_energyA`: `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Theorem 5.6, line 1694). |
| `iInf_energyB_eq_iInf_energyA`: `(hΩ : IsOpen Ω)` | source | $\Omega$ is open (part of Assumption A2, line 615; remaining A2–A3 hypotheses are omitted, making the infimum equality strictly stronger — verified below per `plan.md` section 14). |
| `iInf_energyB_eq_iInf_energyA`: `(ψb : ℝ × ℝ → ℝ)` | typing | Boundary lifting $\psi_b$ parametrizing $\mathcal{A}$ and $\mathcal{B}$ (Theorem 5.6, lines 1695 and 1704–1706; `CONVENTIONS.md`). |

## Generalization check (`plan.md` section 14)

Both targets omit boundedness, connectedness, simple connectedness, Lipschitz boundary (the rest of Assumption A2), and `ψb ∈ classA Ω ψb` (Assumption A3), assuming only `IsOpen Ω`. Both generalized statements hold for every open set $\Omega \subseteq \mathbb{R}^2$ and every $\psi_b : \mathbb{R}^2 \to \mathbb{R}$:

- **Proof sketch for `relaxation_identity` on arbitrary open $\Omega$ and arbitrary $\psi_b$:**
  - *Lower bound (`extEnergyB Ω ψb ψ ≤ relaxEnergy Ω ψb ψ`):* Let $\{\psi_k\} \subset \mathcal{A}$ satisfy `TendstoW11 Ω ψs ψ`, and set $L := \liminf_{k\to\infty} \mathrm{ofReal}(J[\psi_k]) \in [0,\infty]$. If $L = \top$, the inequality is trivial. Otherwise $L < \top$; passing to a subsequence $\{\psi_{k_j}\}$ with $\mathrm{ofReal}(J[\psi_{k_j}]) \to L < \top$, the energies and hence total variations `TD2Variation Ω (ψ_{k_j}) = π J[ψ_{k_j}]` are uniformly bounded. Since $\psi_{k_j} - \psi_b \in W^{1,1}_0(\Omega)$ (the $W^{1,1}(\Omega)$-closure of $C_c^\infty(\Omega)$) and $\psi_{k_j} \to \psi$ in $W^{1,1}(\Omega)$, a diagonal approximation in $C_c^\infty(\Omega)$ yields $\psi - \psi_b \in W^{1,1}_0(\Omega)$ for any open $\Omega$ and any $\psi_b$. For every test field $\Phi \in C_c^\infty(\Omega; \mathbb{R}^2)$ with $|\Phi| \le 1$, $L^1(\Omega)$ convergence $\psi_{k_j} \to \psi$ gives `TD2Pairing Ω (ψ_{k_j}) Φ → TD2Pairing Ω ψ Φ`, so taking $\sup_\Phi$ yields lower semicontinuity `TD2Variation Ω ψ ≤ liminf_j TD2Variation Ω (ψ_{k_j}) = π L < ⊤`. Together with `hψ : MemW11 Ω ψ`, this gives $\psi \in \mathcal{B}$ and `extEnergyB Ω ψb ψ = energyB Ω ψ ≤ L`. Taking the infimum over all admissible sequences gives `extEnergyB Ω ψb ψ ≤ relaxEnergy Ω ψb ψ`.
  - *Upper bound (`relaxEnergy Ω ψb ψ ≤ extEnergyB Ω ψb ψ`):* If $\psi \notin \mathcal{B}$, `extEnergyB Ω ψb ψ = ⊤` and the bound is trivial. If $\psi \in \mathcal{B}$, `strict_recovery` (which holds on every open $\Omega$ and for every $\psi_b$) supplies $\{\psi_k\} \subset \mathcal{A}$ with `TendstoW11 Ω ψs ψ` and `ENNReal.ofReal (energyA Ω (ψs k)) → energyB Ω ψ`, hence `relaxEnergy Ω ψb ψ ≤ energyB Ω ψ = extEnergyB Ω ψb ψ`.
- **Proof sketch for `iInf_energyB_eq_iInf_energyA` on arbitrary open $\Omega$ and arbitrary $\psi_b$:**
  - *Direction `≤`:* Every $\psi \in \mathcal{A}$ lies in $\mathcal{B}$ with `energyB Ω ψ = ENNReal.ofReal (energyA Ω ψ)` (`energyB_eq_energyA`, valid for any open $\Omega$), so $\inf_{\mathcal{B}} \mathcal{J} \le \inf_{\mathcal{A}} \mathrm{ofReal}(J)$.
  - *Direction `≥`:* For every $\psi \in \mathcal{B}$, `strict_recovery` yields $\{\psi_k\} \subset \mathcal{A}$ with `ENNReal.ofReal (energyA Ω (ψs k)) → energyB Ω ψ`. Since $\inf_{\mathcal{A}} \mathrm{ofReal}(J) \le \mathrm{ofReal}(J[\psi_k])$ for all $k$, taking $k \to \infty$ gives $\inf_{\mathcal{A}} \mathrm{ofReal}(J) \le \mathcal{J}[\psi]$ for all $\psi \in \mathcal{B}$, hence $\inf_{\mathcal{A}} \mathrm{ofReal}(J) \le \inf_{\mathcal{B}} \mathcal{J}$.
  - *Empty-class edge case:* If `classB Ω ψb = ∅`, then `classA Ω ψb ⊆ classB Ω ψb` is also empty, and both `⨅` in `ENNReal` evaluate to `⊤`, matching $\inf \emptyset = +\infty$.

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to Theorem 5.6 and coordination with Theorem 5.4.**
   - `relaxation_identity` matches `eq:relaxation_identity_pointwise` ($J_{\mathrm{rel}}[\psi] = \overline{\mathcal{J}}[\psi]$) directly, using `relaxEnergy` (audited PASS in `AG-Relaxation-Energy`, with $\inf \emptyset = \top$ in `ENNReal`) and `extEnergyB` (audited PASS in `AG-Extended-Energy-B`).
   - `iInf_energyB_eq_iInf_energyA` captures the infimum equality of `eq:relaxed_min_equals_unrelaxed_inf`. In the paper, writing $\min_{\psi \in \mathcal{B}} \mathcal{J}[\psi]$ on the left relies on Theorem 5.4 (`thm:relaxed_dense_existence`, cited explicitly at line 1770 of the proof). Because Theorem 5.4 is formalized separately as `CrowdCollision.relaxed_existence` (`AG-Relaxed-Existence`, requiring A2–A3 via `DenseAssumptions`), stating the infimum equality for arbitrary open $\Omega$ here without repeating attainment is faithful, non-weakening (combining `relaxed_existence` with `iInf_energyB_eq_iInf_energyA` immediately yields attainment of $\min_{\mathcal{B}} \mathcal{J} = \inf_{\mathcal{A}} J$ under A2–A3), and clearly documented in `AG-Relaxation-Identity.md`.
2. **No junk values.** On `classA Ω ψb`, `energyA` takes its non-junk branch with a nonnegative real value equal to $\pi^{-1} \int_\Omega |TD^2\psi|$, so `ENNReal.ofReal (energyA Ω ψ)` is faithful.
3. **Witness dependencies.** Neither declaration introduces existential witnesses or constants; both are universal identities in `ENNReal`.
4. **Non-vacuity and dependency check.** Both statements are non-vacuous on standard domains (e.g., $\Omega = (0,1)^2$, $\psi_b = 0$, $\psi = 0$, where both sides equal $0$, and $\psi \in W^{1,1}(\Omega) \setminus \mathcal{B}$, where both sides of `relaxation_identity` equal $\top$). Neither statement depends on `TD2WeakStar`.
5. **Challenge configuration and mechanical checks.** `CrowdCollision.relaxation_identity_min` is listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json` with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports `1859 notes, 0 problems` on this branch and no 0-argument `Prop` declarations are involved.
