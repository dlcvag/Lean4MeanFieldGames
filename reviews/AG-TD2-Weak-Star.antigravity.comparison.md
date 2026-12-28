# Fidelity audit: `AG-TD2-Weak-Star`

Re-audited on 12 December 2026 against fingerprint `7468a57479b29507995685037afd5d69269eb72cca332af5c4287f2ae2065341` after commit `4e90aedcf` added the uniform total variation bound `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)` to `CrowdCollision.TD2WeakStar` (`docs/SPEC_CHANGES.md`, 12 December 2026) and updated `vault/Papers/AshrafyanGomes2026/AG-TD2-Weak-Star.md` accordingly.

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-TD2-Weak-Star.md`
- **Lean declaration:** `CrowdCollision.TD2WeakStar` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:327-334`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:349-356`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 (`sec:notation`, lines 396–401), Lemma 5.1 (line 1188), Proposition 5.2 (line 1276), Theorem 5.5 (line 1412)
- **Fingerprint:** `7468a57479b29507995685037afd5d69269eb72cca332af5c4287f2ae2065341` (earlier audit at `a0a749f6`: `7b9c56027fd90192ed0c9bd658bf32ec84e601b6924326577a1e7cb0056dcfe3`)

## Premises from the source (reconstructed before reading Lean)

In Section 2 (`sec:notation`, lines 396–401), the paper defines $\mathcal{M}(\Omega; \mathbb{R}^2)$ as the space of finite $\mathbb{R}^2$-valued Radon measures on $\Omega$ with Euclidean total variation norm $|\mu|(\Omega)$, and defines weak-$*$ convergence $\mu_n \stackrel{*}{\rightharpoonup} \mu$ in $\mathcal{M}(\Omega; \mathbb{R}^2)$ in duality with $C_0(\Omega; \mathbb{R}^2)$:
$$\forall \Phi \in C_0(\Omega; \mathbb{R}^2), \qquad \int_\Omega \Phi \cdot d\mu_n \longrightarrow \int_\Omega \Phi \cdot d\mu.$$
For an open set $\Omega \subseteq \mathbb{R}^2$ and finite Radon measures $\mu_n, \mu \in \mathcal{M}(\Omega; \mathbb{R}^2)$, this is strictly equivalent to the conjunction of:
1. **uniform boundedness of total variations:** $\sup_n |\mu_n|(\Omega) < \infty$, and
2. **convergence against compactly supported continuous fields:** $\int_\Omega \Phi \cdot d\mu_n \to \int_\Omega \Phi \cdot d\mu$ for every $\Phi \in C_c(\Omega; \mathbb{R}^2)$.

Indeed, (1) and (2) imply convergence against every $\Phi \in C_0(\Omega; \mathbb{R}^2)$ by approximating $\Phi$ uniformly by $\Phi^j \in C_c(\Omega; \mathbb{R}^2)$ and bounding the remainder by $(\sup_n |\mu_n|(\Omega) + |\mu|(\Omega)) \|\Phi - \Phi^j\|_\infty$. Conversely, weak-$*$ convergence in $C_0(\Omega; \mathbb{R}^2)^*$ implies (2) directly since $C_c \subseteq C_0$, and implies (1) by the uniform boundedness principle on the Banach space $C_0(\Omega; \mathbb{R}^2)$.

## Binder and hypothesis table

`CrowdCollision.TD2WeakStar` takes three arguments and uses no project-defined structures or bundles as parameters (it builds on `RepresentsTD2` and `measurePairing` from `AG-TD2-Measure`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | source | Planar domain $\Omega \subset \mathbb{R}^2$ (Section 2, line 400; Lemma 5.1, line 1189). |
| `ψs : ℕ → ℝ × ℝ → ℝ` | source | Sequence $\{\psi_n\}$ of stream functions (line 1188). |
| `ψ : ℝ × ℝ → ℝ` | source | Limit stream function $\psi$ (line 1188). |

No `excess` hypotheses appear.

## Five separate definition verdicts

1. **Body — PASS:**
   - `TD2WeakStar Ω ψs ψ` asserts existence of `μs : ℕ → VectorMeasure (ℝ × ℝ) Plane` and `μ : VectorMeasure (ℝ × ℝ) Plane` such that:
     - `∀ n, RepresentsTD2 Ω (ψs n) (μs n)` and `RepresentsTD2 Ω ψ μ` (finite Euclidean total variation on `ℝ × ℝ`, zero variation on `Ωᶜ`, and distributional pairing identity against `IsTestFn Ω`);
     - `∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C` (uniform finite bound on total variations `|μ_n|(ℝ²) = |μ_n|(Ω)`);
     - for every `Φ₁ Φ₂ : ℝ × ℝ → ℝ` with `Continuous Φ₁`, `Continuous Φ₂`, `HasCompactSupport Φ₁`, `HasCompactSupport Φ₂`, `tsupport Φ₁ ⊆ Ω`, `tsupport Φ₂ ⊆ Ω`, `Filter.Tendsto (fun n => measurePairing (μs n) Φ₁ Φ₂) Filter.atTop (nhds (measurePairing μ Φ₁ Φ₂))`.
   - Using `tsupport Φᵢ ⊆ Ω` avoids the `HasCompactSupport` boundary trap, and `RepresentsTD2` guarantees finite total variation so every `measurePairing` on compactly supported continuous fields is a genuine integral.
2. **Carrier / type — PASS:**
   - `Set (ℝ × ℝ) → (ℕ → ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop`, matching the package's types cleanly.
3. **Well-definedness independently of representatives — PASS:**
   - For locally integrable $\psi_n, \psi$ on open $\Omega$ (in particular $\psi_n, \psi \in W^{1,1}(\Omega)$), the representing measures `μs n` and `μ` are unique (`RepresentsTD2` + density of $C_c^\infty(\Omega)$ in $C_0(\Omega)$) and depend only on the Lebesgue-a.e. equivalence classes of $\psi_n, \psi$ on $\Omega$.
4. **Characterization vs consistency — PASS:**
   - For locally integrable $\psi_n, \psi$ on open $\Omega$ (in particular $\psi_n, \psi \in \mathcal{X}_T(\Omega)$), `TD2WeakStar Ω ψs ψ` is an exact characterization of the paper's weak-$*$ convergence $TD^2\psi_n \stackrel{*}{\rightharpoonup} TD^2\psi$ in $\mathcal{M}(\Omega; \mathbb{R}^2) = C_0(\Omega; \mathbb{R}^2)^*$, by uniform approximation of $C_0$ by $C_c$ and the uniform boundedness principle.
5. **Arbitrary choice / junk values — PASS:**
   - Pure `Prop` using existential quantification over representing measures (unique on open $\Omega$ for locally integrable inputs); no `Classical.choose`, division, or junk fallback on compactly supported continuous test fields. The off-domain caveat for non-integrable $\psi_n, \psi$ inherited from `RepresentsTD2` is explicitly stated in `## Statement` (line 22).

## Comparison checks

- **Source against note:** Faithful. The note's title, summary, `## Statement`, `## Why it matters`, and `## Fidelity` accurately match Section 2 (lines 400–401) and Section 5, accurately explain the equivalence between $C_0$-duality and $(C_c\text{-convergence} + \text{uniform variation bound})$ (including the explicit counterexample $\psi_n = (n+2)^2 \max(x - 1 + \frac{1}{n+2}, 0)$ on $(0, 1)^2$ showing why the uniform bound is necessary), and document the 12 December 2026 spec change.
- **Note against Lean:** Exact match between `vault/Papers/AshrafyanGomes2026/AG-TD2-Weak-Star.md`, `MainTheorems.lean:327-334`, and `Spec/Definitions.lean:349-356`, including docstrings.
- **Vacuity and junk values:** Non-vacuous (`ψs n = 0, ψ = 0` passes with `μs n = 0, μ = 0, C = 0`; any constant smooth sequence on bounded open $\Omega$ passes with `C = |TD²ψ|(Ω) < ∞`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1328 notes, 0 problems` with zero mechanical warnings for `AG-TD2-Weak-Star` (no zero-argument `Prop` definitions in its closure).
