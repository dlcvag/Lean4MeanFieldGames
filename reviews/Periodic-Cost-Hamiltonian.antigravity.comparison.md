# Fidelity audit: `Periodic-Cost-Hamiltonian`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Cost-Hamiltonian.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall`
  - `PDEBase.HamiltonJacobi.PeriodicContinuousBall`
  - `PDEBase.HamiltonJacobi.evalHamiltonian`
- **Spec file:** `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean` (lines 41–64)
- **Challenge:** none (definition note)
- **Fingerprint:** `eccce48690f7587ff212941265ba8a5767c0a74548a6bf56a9a5eac04d8e1927` (earlier audits at `b888cb21`: `380b96018853ab9b769e09d104c8f1cabfdaa989ab7b14f52c42090cef0f6e43`; at `abf0499c`: `3c5777818c32882043fa3cbd6922250a44bf57d1b7f63c9898ba59516ae75db5`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Section 6.1 (`chapter-convextorus.tex`, lines 95–110 for $H_\phi$ and lines 111–123 for the space $C(\mathbb{T}^n \times \overline{B}_h)$).

Rechecked on 12 December 2026 against fingerprint `eccce48690f7587ff212941265ba8a5767c0a74548a6bf56a9a5eac04d8e1927`. The Lean declarations in `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean` (lines 41–64) and `lean/AnalysisBase/Spec/Domains/Torus.lean` are unchanged since `abf0499c`. The single-sentence prose refinement in `vault/PDEBase/HamiltonJacobi/Periodic-Cost-Hamiltonian.md` (commit `f8c2a824d`, Statement item 3) accurately separates the two non-compact/non-continuous cases of `Real.sSup` on $S_\varphi(y, p)$: when $S_\varphi(y, p)$ is nonempty and bounded above, $H_\varphi(y, p)$ is its least upper bound (not necessarily attained); only when $S_\varphi(y, p)$ is empty ($h < 0$) or not bounded above is $H_\varphi(y, p) = 0$ a convention. All binder rows and all five definition verdicts remain PASS, and `mfg.py coherence` reports `1282 notes, 0 problems`.

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `chapter-convextorus.tex` (lines 95–123):
- Fix a control radius $h > 0$, with compact velocity ball $\overline{B}_h = \{v \in \mathbb{R}^n : \lvert v \rvert \le h\}$.
- Consider the real vector space $C(\mathbb{T}^n \times \overline{B}_h)$ of continuous real-valued functions $\phi(y, v)$ on $\mathbb{T}^n \times \overline{B}_h$ (equivalently, functions continuous on $\mathbb{R}^n \times \overline{B}_h$ and $\mathbb{Z}^n$-periodic in $y$).
- For every $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$, define the associated Hamiltonian $H_\phi : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ by
  $$H_\phi(y, p) = \max_{\lvert v \rvert \le h} \bigl(p \cdot v - \phi(y, v)\bigr) \qquad \text{for all } (y, p) \in \mathbb{T}^n \times \mathbb{R}^n.$$

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` (in `IsPeriodicContinuousOnBall`, `PeriodicContinuousBall`, `evalHamiltonian`) | `{n : ℕ}` / `(n : ℕ)` | source | Spatial/velocity dimension $n$ of $\mathbb{T}^n \times \overline{B}_h$, modeled by $\mathbb{Z}^n$-periodic lifts on `EuclideanSpace ℝ (Fin n)` (explicit Euclidean periodic setting per section 14; includes $n = 0$). |
| `h` (in `IsPeriodicContinuousOnBall`, `PeriodicContinuousBall`, `evalHamiltonian`) | `(h : ℝ)` | source | Control ball radius $h$ of $\overline{B}_h$. Tran fixes $h > 0$; Lean keeps positivity unbundled in the definitions and requires `0 < h` in the theorems. |
| `φ` (in `IsPeriodicContinuousOnBall`, `evalHamiltonian`) | `(φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)` | source | Cost function $\phi(y, v)$ lifted to $\mathbb{R}^n \times \mathbb{R}^n$; only values on $\mathbb{R}^n \times \overline{B}_h$ are inspected. |
| `y` (in `evalHamiltonian`) | `(y : EuclideanSpace ℝ (Fin n))` | source | Spatial variable $y \in \mathbb{T}^n$, lifted to $\mathbb{R}^n$. |
| `p` (in `evalHamiltonian`) | `(p : EuclideanSpace ℝ (Fin n))` | source | Momentum variable $p \in \mathbb{R}^n$. |

No `excess` hypotheses appear.

## Five separate definition verdicts

### 1. Body
- **`IsPeriodicContinuousOnBall` — PASS:** `ContinuousOn φ (Set.univ ×ˢ Metric.closedBall 0 h) ∧ ∀ v ∈ Metric.closedBall 0 h, AnalysisBase.Domains.IsPeriodic (fun y => φ (y, v))`. Since `ContinuousOn` in Mathlib means continuity of the restriction to the subspace `Set.univ ×ˢ Metric.closedBall 0 h`, this captures continuity on $\mathbb{R}^n \times \overline{B}_h$ and $\mathbb{Z}^n$-periodicity in $y$ for every $v \in \overline{B}_h$.
- **`PeriodicContinuousBall` — PASS:** `Submodule ℝ (ℝⁿ × ℝⁿ → ℝ)` with `carrier := {φ | IsPeriodicContinuousOnBall h φ}` and inline proofs of closure under `0`, `+`, and scalar multiplication.
- **`evalHamiltonian` — PASS:** `sSup ((fun v => inner ℝ p v - φ (y, v)) '' Metric.closedBall 0 h)`. For $h > 0$ and `IsPeriodicContinuousOnBall h φ`, `evalHamiltonian_attained` proves this equals $\max_{\lvert v \rvert \le h} (p \cdot v - \varphi(y, v))$, matching Tran's formula verbatim.

### 2. Carrier / type
- **`IsPeriodicContinuousOnBall` — PASS:** Predicate `Prop` on total functions `ℝⁿ × ℝⁿ → ℝ`.
- **`PeriodicContinuousBall` — PASS:** `Submodule ℝ (ℝⁿ × ℝⁿ → ℝ)`. Because values for $\lvert v \rvert > h$ are unconstrained, this space is larger than $C(\mathbb{T}^n \times \overline{B}_h)$ by the subspace of functions vanishing on $\mathbb{R}^n \times \overline{B}_h$; the restriction map onto $C(\mathbb{T}^n \times \overline{B}_h)$ is linear and surjective, and the note explicitly discloses this in Statement, Behaviour, and Fidelity. Moreover, any linear functional nonnegative on `evalCone` or `evalConeZero` automatically vanishes on that kernel (since $\pm g$ both lie in the cone when $g = 0$ on $\mathbb{R}^n \times \overline{B}_h$), so duality results factor uniquely through $C(\mathbb{T}^n \times \overline{B}_h)$.
- **`evalHamiltonian` — PASS:** Curried Hamiltonian `ℝⁿ → ℝⁿ → ℝ`, matching the project's convention and section 14's explicit Euclidean setting.

### 3. Well-definedness independently of representatives
- **`IsPeriodicContinuousOnBall` — PASS:** Depends solely on the restriction of `φ` to $\mathbb{R}^n \times \overline{B}_h$ (since `ContinuousOn` is subspace continuity and periodicity is quantified over `v ∈ Metric.closedBall 0 h`).
- **`PeriodicContinuousBall` — PASS:** Carrier membership depends solely on `IsPeriodicContinuousOnBall h`; the inline closure proofs (`zero_mem'`, `add_mem'`, `smul_mem'`) live in `Prop` and do not affect the carrier or module structure.
- **`evalHamiltonian` — PASS:** Reads `φ(y, v)` only for `v ∈ Metric.closedBall 0 h`, so functions agreeing on $\mathbb{R}^n \times \overline{B}_h$ produce identical Hamiltonians; for `IsPeriodicContinuousOnBall h φ`, `y ↦ evalHamiltonian h φ y p` is $\mathbb{Z}^n$-periodic, descending cleanly to $\mathbb{T}^n \times \mathbb{R}^n$.

### 4. Characterization vs consistency
- **`IsPeriodicContinuousOnBall`, `PeriodicContinuousBall` — PASS:** Exact characterization of the functions $\mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ whose restriction to $\mathbb{R}^n \times \overline{B}_h$ represents an element of $C(\mathbb{T}^n \times \overline{B}_h)$.
- **`evalHamiltonian` — PASS:** Exact characterization of $H_\phi(y, p) = \max_{\lvert v \rvert \le h}(p \cdot v - \phi(y, v))$ for all $h > 0$ and $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$.

### 5. Arbitrary choice / junk values
- **`IsPeriodicContinuousOnBall`, `PeriodicContinuousBall` — PASS:** No `Classical.choose` and no junk values.
- **`evalHamiltonian` — PASS:** Uses `Real.sSup`, which returns Lean's junk value `0` when $h < 0$ (empty ball) or when `v ↦ p · v - φ(y, v)` is unbounded above on `closedBall 0 h`. For all $h \ge 0$ and `IsPeriodicContinuousOnBall h φ`, the image of compact nonempty `closedBall 0 h` under the continuous map `v ↦ inner ℝ p v - φ (y, v)` is compact and nonempty, so `sSup` is a genuine attained maximum. All theorems restrict to `0 < h` and `IsPeriodicContinuousOnBall h φ`, and the junk behavior outside the intended domain is explicitly documented in the note.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** `PeriodicContinuousBall n h` contains `0` (with $H_0(y, p) = h \lVert p \rVert$ for $h > 0$) and excludes functions discontinuous on $\mathbb{R}^n \times \overline{B}_h$.
- **Vault note accuracy:** The note's statement, why-it-matters, behaviour (including `evalHamiltonian_attained`, `evalHamiltonian_properties`, and the linear growth bounds $h\lvert p \rvert - M \le H_\varphi(y, p) \le h\lvert p \rvert + M$ proved in `evalHamiltonian_linear_bounds`), fidelity section (`chapter-convextorus.tex`, lines 105–109 and 111–123; `docs/SPEC_CHANGES.md` entry of 11 December 2026 explaining the inline closure proofs), and vacuity check all accurately match `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean` and Tran (2021).
- **Coherence:** `mfg.py coherence` on this branch reports `1282 notes, 0 problems`.
