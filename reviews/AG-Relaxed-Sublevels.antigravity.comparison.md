# Fidelity audit: `AG-Relaxed-Sublevels`

Verdict: PASS

Rechecked on 21 December 2026; the statement is unchanged (moved unchanged to Challenges.Papers.AshrafyanGomes2026.Supplementary).

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Sublevels.md`
- **Lean declaration:** `CrowdCollision.relaxed_sublevels` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:624-632`, proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedSublevels.lean:43-51`, listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json`)
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Corollary 5.3 (`cor:relaxed_sublevels`, lines 1310–1354)
- **Fingerprint:** `673216b847c6fbe6883e46c4e02e773af65b0d24f375d5a6a1dbb7276e819058`

## Premises from the source (before reading Lean)

In Corollary 5.3 (`cor:relaxed_sublevels`, lines 1310–1327):
- **Assumptions:** Under Assumptions A2 (`ass:dense_boundary`) and A3 (`ass:dense_lifting`), let $M \ge 0$ be a finite nonnegative real number ($M \in [0, \infty)$), and define
  $$\mathcal{B}_M := \{\psi \in \mathcal{B} : \mathcal{J}[\psi] \le M\}, \qquad \widehat{\mathcal{B}}_M := \{\psi \in \mathcal{B}_M : P_0\psi = 0\}.$$
- **Conclusions:**
  1. $\widehat{\mathcal{B}}_M$ is compact in the strong $W^{1,1}(\Omega)$ topology (equivalently, sequentially compact in the $W^{1,1}(\Omega)$ norm metric).
  2. If $\Omega$ is not a disk, then $\widehat{\mathcal{B}}_M = \mathcal{B}_M$.
  3. If $\Omega$ is a disk, every nonempty $\mathcal{B}_M$ is unbounded in $W^{1,1}(\Omega)$ (and the proof notes $\|\psi + t q_0\|_{W^{1,1}(\Omega)} \ge \lvert t \rvert \|q_0\|_{W^{1,1}(\Omega)} - \|\psi\|_{W^{1,1}(\Omega)} \to +\infty$, with unboundedness already holding in $L^1(\Omega)$).

## Binder and hypothesis table

Every binder, hypothesis, and every field of `CrowdCollision.DenseAssumptions`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Assumption A2, line 613; Corollary 5.3, line 1312). |
| `ψb : ℝ × ℝ → ℝ` | `source` | Fixed boundary lifting $\psi_b$ (Assumption A3, line 730; Corollary 5.3, line 1313). |
| `hA : DenseAssumptions Ω ψb` — field `isOpen : IsOpen Ω` | `standing` | Openness of a domain (Section 2, line 362; Assumption A2, line 613). |
| `hA : DenseAssumptions Ω ψb` — field `bounded : Bornology.IsBounded Ω` | `source` | Boundedness of $\Omega$ (Assumption A2, line 613). |
| `hA : DenseAssumptions Ω ψb` — field `connected : IsConnected Ω` | `standing` | Connectedness and nonemptiness of a domain (Section 2, line 362; Assumption A2, line 613). |
| `hA : DenseAssumptions Ω ψb` — field `simplyConnected : SimplyConnectedSpace Ω` | `source` | Simple connectivity of $\Omega$ (Assumption A2, lines 613–614). |
| `hA : DenseAssumptions Ω ψb` — field `lipschitz : HasLipschitzBoundary Ω` | `source` | Lipschitz boundary $\partial\Omega$ (Assumption A2, line 614). |
| `hA : DenseAssumptions Ω ψb` — field `lifting : ψb ∈ classA Ω ψb` | `source` | $\psi_b \in W^{1,1}(\Omega)$ and $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$ (Assumption A3, lines 730–732). |
| `M : ENNReal` | `source` | Nonnegative sublevel bound $M \ge 0$ (Corollary 5.3, line 1313). |
| `hM : M < ⊤` | `source` | Finiteness $M < \infty$ of the real parameter $M \ge 0$ in Corollary 5.3 (line 1313). |
| `ψs : ℕ → ℝ × ℝ → ℝ` (conjunct 1) | `source` | Sequence $\{\psi_n\} \subset \widehat{\mathcal{B}}_M$ for sequential compactness (lines 1321–1322, 1330). |
| `∀ n, ψs n ∈ classB Ω ψb ∧ energyB Ω (ψs n) ≤ M ∧ kernelProj Ω (ψs n) = 0` (conjunct 1) | `source` | Membership $\psi_n \in \widehat{\mathcal{B}}_M$ (lines 1318–1320, 1330). |
| `∃ c R, 0 < R ∧ Ω = euclDisk c R` (conjunct 2) | `source` | Assumption that $\Omega$ is a disk (line 1325). |
| `ψ ∈ classB Ω ψb` and `energyB Ω ψ ≤ M` (conjunct 2) | `source` | Witness $\psi \in \mathcal{B}_M$ showing $\mathcal{B}_M$ is nonempty (lines 1325–1326, 1341). |
| `C : ℝ` (conjunct 2) | `source` | Arbitrary lower bound witnessing unboundedness $\int_\Omega \lvert \chi(p) \rvert\,dp > C$ of $\mathcal{B}_M$ in $L^1(\Omega)$, hence in $W^{1,1}(\Omega)$ (lines 1325–1326). |

## Resolution of prior objection

The previous `FAIL` objection at commit `4575e37d` pointed out that `M : ENNReal` lacked a finiteness hypothesis, making sequential compactness of $\widehat{\mathcal{B}}_M$ false at `M = ⊤`. The statement in `MainTheorems.lean:624-632` (moved unchanged to `Supplementary.lean`) and `RelaxedSublevels.lean:43-51` now includes `(hM : M < ⊤)`, and `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Sublevels.md` now restricts $M \in [0, \infty)$ accordingly. This completely resolves the prior objection.

## Constants and witness dependencies

- In conjunct 1, the strictly increasing subsequence index map `φ : ℕ → ℕ` and limit `ψ ∈ classB Ω ψb` may depend on `Ω`, `ψb`, `M`, and `ψs`, matching Corollary 5.3.
- In conjunct 2, `χ ∈ classB Ω ψb` may depend on `Ω`, `ψb`, `M`, `ψ`, and `C`, matching Corollary 5.3.

## Comparison checks

- **Source against note:** Faithful. Assumptions A2–A3, finite $M \in [0, \infty)$, sequential compactness of $\widehat{\mathcal{B}}_M$ in $W^{1,1}(\Omega)$, and unboundedness of nonempty $\mathcal{B}_M$ on disks match Corollary 5.3 (`cor:relaxed_sublevels`, lines 1310–1354). Off disks $P_0 = 0$ by definition so $\widehat{\mathcal{B}}_M = \mathcal{B}_M$, as documented in the note.
- **Note against Lean:** Exact match between `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Sublevels.md`, `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:624-632`, and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedSublevels.lean:43-51`.
- **Vacuity and junk values:** Non-vacuous (e.g., $\Omega = (0, 1)^2$ or $B_1(0)$, $\psi_b = 0$, $M = 1$, $\psi_n = 0$). In conjunct 2, $\chi \in \mathcal{B}_M \subset W^{1,1}(\Omega)$ ensures `IntegrableOn χ Ω`, so $\int_\Omega \lvert \chi(p) \rvert\,dp$ is never a junk integral.
- **Readability and weak targets:** Clear and faithful; unboundedness in $L^1(\Omega)$ strengthens the $W^{1,1}(\Omega)$ unboundedness stated in Corollary 5.3, and the strengthening is documented in Fidelity.
- **Challenge configuration:** `CrowdCollision.relaxed_sublevels` is listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1859 notes, 0 problems` with zero mechanical warnings for `AG-Relaxed-Sublevels` (no zero-argument `Prop` definitions in its closure).
