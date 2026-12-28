# Fidelity audit: `AG-Relaxed-Compactness`

Rechecked on 13 December 2026 against fingerprint `cf741e8dfcf229273fc57547d5514634d4393a21cb624e769cbdf1fdc40b51bb` (since `cd2d32da`): `CrowdCollision.relaxed_compactness` is now proved in `Papers.AshrafyanGomes2026.RelaxedCompactness` (`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedCompactness.lean:58-71`), matching the unchanged challenge signature at `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:637-648` verbatim (shifted from lines 611–622 only by unrelated normal/arclength additions in `Spec/Definitions.lean` and `MainTheorems.lean`). The note's `## Statement` and all 8 Lean dependencies are unchanged (only `task`, `## Proof idea`, and the `Dependence` bullet of `## Fidelity` were updated for the completed proof). Every binder row and the verdict remain PASS.

Rechecked on 12 December 2026 against fingerprint `aef00bfab3ffa3026f74f91ae54ce942d9a395a12ca86fdc02e8402ed5fc6421`: the note prose and the signature of `CrowdCollision.relaxed_compactness` (`MainTheorems.lean:611-622`) are unchanged since `e4c46bf0`. The fingerprint refreshed because the dependency `CrowdCollision.TD2WeakStar` was strengthened in commit `4e90aedcf` to include the uniform total variation bound `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)`, making the weak-$*$ conclusion directly equivalent to $(C_0(\Omega; \mathbb{R}^2))^*$ weak-$*$ convergence. Every binder row and verdict remains PASS.

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Compactness.md`
- **Lean declaration:** `CrowdCollision.relaxed_compactness` (`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedCompactness.lean:58-71`; challenge at `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:637-648`, listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`)
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Proposition 5.2 (`prop:relaxed_dense_compactness`, lines 1248–1308; equation `eq:relaxed_normalization_invariance`)
- **Fingerprint:** `cf741e8dfcf229273fc57547d5514634d4393a21cb624e769cbdf1fdc40b51bb` (earlier audits at `cd2d32da`: `aef00bfab3ffa3026f74f91ae54ce942d9a395a12ca86fdc02e8402ed5fc6421`, and at `e4c46bf0`: `34a17b9744fd671acbaa2165b14e11b05e07c79217d640e5bf9526240cfaf5a8`)

## Premises from the source (before reading Lean)

In Proposition 5.2 (`prop:relaxed_dense_compactness`, lines 1248–1281):
- **Assumptions:** Under Assumptions A2 (`ass:dense_boundary`: $\Omega \subset \mathbb{R}^2$ bounded, simply connected open Lipschitz domain) and A3 (`ass:dense_lifting`: fixed lifting $\psi_b \in W^{1,1}(\Omega)$ with $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$), let $\{\psi_n\} \subset \mathcal{B}$ satisfy $\sup_n |TD^2\psi_n|(\Omega) < +\infty$, and set $\widehat\psi_n := \psi_n - P_0\psi_n$.
- **Conclusions:**
  1. For every $n$: $\widehat\psi_n \in \mathcal{B}$, $TD^2\widehat\psi_n = TD^2\psi_n$ (as distributions), and $\mathcal{J}[\widehat\psi_n] = \mathcal{J}[\psi_n]$.
  2. There exist a strictly increasing subsequence index map $\varphi : \mathbb{N} \to \mathbb{N}$ and $\psi \in \mathcal{B}$ with $P_0\psi = 0$ such that $\widehat\psi_{\varphi(n)} \to \psi$ strongly in $W^{1,1}(\Omega)$ and $TD^2\psi_{\varphi(n)} \stackrel{*}{\rightharpoonup} TD^2\psi$ in $\mathcal{M}(\Omega; \mathbb{R}^2)$.
  3. If $\Omega$ is not a disk, then $\widehat\psi_n = \psi_n$ (immediate from the definition of $P_0$).

## Binder and hypothesis table

Every binder, hypothesis, and every field of `CrowdCollision.DenseAssumptions`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Assumption A2, line 613; Proposition 5.2, line 1250). |
| `ψb : ℝ × ℝ → ℝ` | `source` | Fixed boundary lifting $\psi_b$ (Assumption A3, line 730; Proposition 5.2, line 1251). |
| `hA : DenseAssumptions Ω ψb` — field `isOpen : IsOpen Ω` | `standing` | "Domain" in Section 2 (line 362) and Assumption A2 (line 613) means an open connected subset. |
| `hA : DenseAssumptions Ω ψb` — field `bounded : Bornology.IsBounded Ω` | `source` | Boundedness of $\Omega$ (Assumption A2, line 613). |
| `hA : DenseAssumptions Ω ψb` — field `connected : IsConnected Ω` | `standing` | Connectedness and nonemptiness of a domain (Section 2, line 362; Assumption A2, line 613). |
| `hA : DenseAssumptions Ω ψb` — field `simplyConnected : SimplyConnectedSpace Ω` | `source` | Simple connectivity of $\Omega$ (Assumption A2, lines 613–614). |
| `hA : DenseAssumptions Ω ψb` — field `lipschitz : HasLipschitzBoundary Ω` | `source` | Lipschitz boundary $\partial\Omega$ (Assumption A2, line 614). |
| `hA : DenseAssumptions Ω ψb` — field `lifting : ψb ∈ classA Ω ψb` | `source` | $\psi_b \in W^{1,1}(\Omega)$ and $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$ (Assumption A3, lines 730–732; audited in `AG-Dense-Assumptions`). |
| `ψs : ℕ → ℝ × ℝ → ℝ` | `source` | Sequence $\{\psi_n\}_{n \in \mathbb{N}}$ (line 1252). |
| `hψs : ∀ n, ψs n ∈ classB Ω ψb` | `source` | $\{\psi_n\} \subset \mathcal{B}$ (line 1252). |
| `hbd : ∃ M : ENNReal, M < ⊤ ∧ ∀ n, TD2Variation Ω (ψs n) ≤ M` | `source` | $\sup_n \lvert TD^2\psi_n \rvert(\Omega) < +\infty$ (line 1254); equivalent to `⨆ n, TD2Variation Ω (ψs n) < ⊤` in `ENNReal`. |

## Constants and witness dependencies

- In the existential conclusion `∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ ∈ classB Ω ψb, ...`, the strictly increasing subsequence index map `φ` and the limit function `ψ` may depend on `Ω`, `ψb`, and the sequence `ψs`, matching Proposition 5.2 verbatim.
- `StrictMono φ` properly prevents degenerate (e.g., constant) index maps.
- Inside `TD2WeakStar`, the representing measures of `ψs (φ n)` and `ψ` are unique by `representsTD2_iff`.

## Comparison checks

- **Source against note:** Faithful. Every hypothesis (A2–A3 via `DenseAssumptions`, $\psi_n \in \mathcal{B}$, $\sup_n |TD^2\psi_n|(\Omega) < \infty$) and every conclusion (invariance `eq:relaxed_normalization_invariance`, strict subsequence, $\psi \in \mathcal{B}$ with $P_0\psi = 0$, strong $W^{1,1}$ convergence of $\widehat\psi_{\varphi(n)}$, and weak-$*$ convergence of $TD^2\psi_{\varphi(n)}$) matches Proposition 5.2. The remark that $\widehat\psi_n = \psi_n$ off disks holds by definition of `kernelProj` and is noted in Fidelity.
- **Note on `TD2WeakStar` dependency:** Commit `4e90aedcf` strengthened `TD2WeakStar` (now audited PASS in `AG-TD2-Weak-Star`) to include the uniform total variation bound `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)`, so `TD2WeakStar Ω (fun n => ψs (φ n)) ψ` is directly equivalent to weak-$*$ convergence in $(C_0(\Omega; \mathbb{R}^2))^*$ and `relaxed_compactness` carries the full strength of Proposition 5.2.
- **Note against Lean:** Exact match between prose Statement, `MainTheorems.lean:637-648`, and `RelaxedCompactness.lean:58-71`.
- **Vacuity and junk values:** Non-vacuous (e.g., $\Omega = B_1(0)$ or $(0, 1)^2$, $\psi_b = \psi_n = 0$, $M = 0$, $\varphi = \mathrm{id}$, $\psi = 0$). All stream functions lie in `classB Ω ψb ⊆ MemW11 Ω`, so no junk integrals occur.
- **Readability and weak targets:** Clear, faithful statement of the full Proposition 5.2.
- **Challenge configuration:** `CrowdCollision.relaxed_compactness` is listed in `MainTheorems.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1517 notes, 0 problems` with zero mechanical warnings for `AG-Relaxed-Compactness` (no zero-argument `Prop` definitions in its closure).
