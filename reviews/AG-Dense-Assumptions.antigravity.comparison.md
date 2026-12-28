# Fidelity audit: `AG-Dense-Assumptions`

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Dense-Assumptions.md`
- **Lean declarations:** `CrowdCollision.DenseAssumptions`, `CrowdCollision.DenseAssumptions.mk` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:282-288`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:304-310`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 (`sec:notation`, line 362), Assumption A2 (`ass:dense_boundary`, lines 611–620), Assumption A3 (`ass:dense_lifting`, lines 726–740)
- **Fingerprint:** `e3d70f74d255644b6e3ad580e17c347bee4151b59e695bb4cc0d3a8d8f75734d`

## Premises from the source (before reading Lean)

- **Assumption A2 (`ass:dense_boundary`, lines 611–620):** $\Omega \subset \mathbb{R}^2$ is a bounded, simply connected domain (standing convention from Section 2, line 362: open and connected) with Lipschitz boundary $\Gamma = \partial\Omega$, and a prescribed signed boundary flux $j \in L^1(\Gamma)$ satisfies $\int_\Gamma j\,ds = 0$, inducing a boundary primitive $\bar j \in W^{1,1}(\Gamma)$ (lines 626–635).
- **Assumption A3 (`ass:dense_lifting`, lines 726–740):** There is a fixed lifting $\psi_b \in W^{1,1}(\Omega)$ satisfying $TD^2 \psi_b \in L^1(\Omega; \mathbb{R}^2)$ (in the sense of distributions) and $\psi_b = \bar j$ on $\Gamma$ (in the trace sense).
- **Role of $(j, \bar j)$ vs. $\psi_b$:** Every variational class and result in Sections 4.3 and 5 ($\mathcal{A}$, $\mathcal{B}$, Proposition 5.2, Corollary 5.3, Theorem 5.4) depends on the boundary data solely through the fixed lifting $\psi_b$ (via $\psi - \psi_b \in W^{1,1}_0(\Omega)$ and $\psi_b \in \mathcal{A}$). Dropping the auxiliary boundary flux $j$ and its primitive $\bar j \in W^{1,1}(\Gamma)$ from the assumption bundle accepts a strictly broader class of pairs $(\Omega, \psi_b)$ and therefore makes downstream theorems taking this bundle as a hypothesis at least as strong as the paper's statements.

## Binder and hypothesis table

Every parameter and every field of `structure DenseAssumptions` (and hence every argument of its constructor `DenseAssumptions.mk`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Assumption A2, line 613), represented on `ℝ × ℝ` per package convention. |
| `ψb : ℝ × ℝ → ℝ` | `source` | Fixed lifting $\psi_b$ of the boundary data (Assumption A3, line 730). |
| `isOpen : IsOpen Ω` | `standing` | "Domain" in Section 2 (line 362) and Assumption A2 (line 613) denotes an open connected subset of $\mathbb{R}^2$ (also implied by `lipschitz`). |
| `bounded : Bornology.IsBounded Ω` | `source` | Boundedness of $\Omega$ (Assumption A2, line 613); boundedness in `ℝ × ℝ` (supremum norm) is equivalent to Euclidean boundedness. |
| `connected : IsConnected Ω` | `standing` | Connectedness and nonemptiness of a domain (Section 2, line 362; Assumption A2, line 613; also implied by `simplyConnected`). |
| `simplyConnected : SimplyConnectedSpace Ω` | `source` | Simple connectivity of $\Omega$ (Assumption A2, lines 613–614); in Mathlib `SimplyConnectedSpace` means equivalence of `FundamentalGroupoid Ω` to `Discrete Unit` (nonempty, path-connected, trivial $\pi_1$), matching the standard topological definition. |
| `lipschitz : HasLipschitzBoundary Ω` | `source` | Lipschitz boundary $\Gamma = \partial\Omega$ (Assumption A2, line 614; audited in `AG-Lipschitz-Boundary`). |
| `lifting : ψb ∈ classA Ω ψb` | `source` | Unfolds to `MemW11 Ω ψb ∧ (∃ g₁ g₂, HasTD2Density Ω ψb g₁ g₂) ∧ MemW110 Ω (fun p => ψb p - ψb p)`. Since `fun p => ψb p - ψb p` is identically `0`, the third conjunct holds tautologically (`φ n = 0` witnesses `MemW110 Ω 0`), so this field is equivalent to $\psi_b \in W^{1,1}(\Omega)$ and $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$ (Assumption A3, lines 730–732). |

## Definition evaluation

1. **Body:**
   - Conjuncts `isOpen`, `bounded`, `connected`, `simplyConnected`, `lipschitz` faithfully capture all geometric hypotheses of Assumption A2 on $\Omega$.
   - Conjunct `lifting : ψb ∈ classA Ω ψb` is strictly equivalent to $\psi_b \in W^{1,1}(\Omega)$ and $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$: the zero function $0 = \psi_b - \psi_b$ always satisfies `MemW110 Ω 0` via the constant test sequence $\varphi_n \equiv 0$ (whose `tsupport` is $\emptyset \subseteq \Omega$).
   - `DenseAssumptions.mk` is the standard constructor bundling these six `Prop` fields.
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → Prop`, matching the package types for $\Omega$ and stream functions $\psi_b$.
3. **Representative independence and well-definedness:**
   - `DenseAssumptions Ω ψb` depends only on the values of $\psi_b$ a.e. on $\Omega$: both `MemW11 Ω ψb` (`IntegrableOn` and `HasWeakGrad`) and `HasTD2Density Ω ψb g₁ g₂` (`TD2Pairing`) integrate exclusively over `Ω` with respect to Lebesgue measure, and `ψb - ψb = 0` identically. Changing $\psi_b$ on a null set or outside $\Omega$ preserves the predicate.
4. **Characterization of what the source means (not merely consistency):**
   - Characterizes the domain hypotheses of A2 and the Sobolev/$L^1$-$TD^2$ lifting hypotheses of A3 on $(\Omega, \psi_b)$.
   - As documented in the note's Fidelity section, `examples/AshrafyanGomes2026/CONVENTIONS.md` ("Boundary data"), and `docs/SPEC_CHANGES.md` (10 December 2026), the auxiliary boundary flux $j \in L^1(\Gamma)$ with $\int_\Gamma j\,ds = 0$ and the trace regularity $\psi_b|_\Gamma = \bar j \in W^{1,1}(\Gamma)$ are not encoded because downstream theorems depend only on the lifting $\psi_b$; since `DenseAssumptions` is used as a hypothesis bundle, omitting the extra trace-regularity restriction on $\psi_b|_\Gamma$ strictly strengthens every theorem that assumes it while remaining faithful to the paper's variational formulation.
5. **Independence of arbitrary choices:**
   - Pure conjunction of six `Prop` fields; no `Classical.choose`, division, or junk/fallback values.

## Comparison checks

- **Source against note:** Faithful and completely transparent. The title ("Assumptions A2 and A3 on $\Omega$ and $\psi_b$"), Statement, and Fidelity section explicitly explain the lifting-based reading of A2–A3 and the omission of $(j, \bar j)$, as well as why $\psi_b - \psi_b \in W^{1,1}_0(\Omega)$ is automatic.
- **Note against Lean:** Exact match between the note's bullets, `MainTheorems.lean:282-288`, and `Spec/Definitions.lean:304-310`. Docstring accurately describes the structure.
- **Vacuity and junk values:** Non-vacuous (e.g., $\Omega = B_1(0)$ or $(0, 1)^2$ with $\psi_b \equiv 0$, or any smooth $\psi_b$ on a neighborhood of $\overline\Omega$, satisfies all six fields). No junk values occur; values of $\psi_b$ outside $\Omega$ do not affect the predicate.
- **Readability:** Clear, idiomatic `Prop`-valued structure grouping A2 and A3 cleanly.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1162 notes, 0 problems` with zero mechanical warnings for `AG-Dense-Assumptions` (no zero-argument `Prop` definitions in its closure).
