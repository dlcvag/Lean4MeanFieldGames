# Fidelity audit: `Almost-Periodic-Hamiltonian`

- **Note:** `vault/PDEBase/HamiltonJacobi/Almost-Periodic-Hamiltonian.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace`
  - `PDEBase.HamiltonJacobi.translateInSpace`
- **Spec file:** `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean` (lines 29–56)
- **Challenge:** none (definition note)
- **Fingerprint:** `518210948515bc8b8a553609b41bc04da5b4a645c8e0c8fe6bd2126913505efe`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 5.3 (`def: almost periodic H`, `chapter-almostperiodic.tex`, lines 95–102).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `chapter-almostperiodic.tex` (lines 95–102):
- **Definition 5.3 (`def: almost periodic H`):** Let $H = H(y, p) \in C(\mathbb{R}^n \times \mathbb{R}^n)$. We say that $H$ is *almost periodic in $y$* if for each $R > 0$, the family of functions $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$.
- Auxiliary operation: for a function $h \in \mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$ and $z \in \mathbb{R}^n$, its spatial translate is $(y, p) \mapsto h(y + z, p)$.

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` (in `IsAlmostPeriodicInSpace`) | `{n : ℕ}` | source | Dimension $n$ of $\mathbb{R}^n \times \mathbb{R}^n$ (explicit Euclidean setting per section 14; includes $n = 0$, where $\mathbb{R}^0$ is a singleton and every $H$ is constant and almost periodic in space). |
| `H` (in `IsAlmostPeriodicInSpace`) | `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Hamiltonian $H(y, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. Continuity $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ is implied by the body (since the open cylinders $\mathbb{R}^n \times B(0, R)$ cover $\mathbb{R}^n \times \mathbb{R}^n$), so the extension agrees exactly with Tran's domain. |
| `n` (in `translateInSpace`) | `{n : ℕ}` | source | Dimension $n$ in $\mathbb{R}^n \times \overline{B}(0, R)$ (explicit Euclidean setting per section 14). |
| `R` (in `translateInSpace`) | `{R : ℝ}` | source | Radius $R$ of the closed momentum ball $\overline{B}(0, R)$ in Definition 5.3 (`IsAlmostPeriodicInSpace` quantifies over $R > 0$). |
| `h` (in `translateInSpace`) | `(h : (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ)` | source | Bounded continuous function on $\mathbb{R}^n \times \overline{B}(0, R)$ representing the restriction of $H$. |
| `z` (in `translateInSpace`) | `(z : EuclideanSpace ℝ (Fin n))` | source | Spatial translation vector $z \in \mathbb{R}^n$ in $H(\cdot + z, \cdot)$. |

No `excess` hypotheses appear.

## Five separate definition verdicts

### 1. Body
- **`IsAlmostPeriodicInSpace` — PASS:** `∀ R : ℝ, 0 < R → ∃ h : (ℝⁿ × closedBall 0 R) →ᵇ ℝ, (∀ y p, h (y, p) = H y p.1) ∧ UniformContinuous h ∧ IsCompact (closure (Set.range (translateInSpace h)))`.
  - If `IsAlmostPeriodicInSpace H` holds, then for every $(y_0, p_0) \in \mathbb{R}^n \times \mathbb{R}^n$ taking $R = \lVert p_0 \rVert + 1 > 0$ shows $H$ agrees with a uniformly continuous function $h$ on the open neighborhood $\mathbb{R}^n \times B(0, R)$ of $(y_0, p_0)$, so $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$.
  - For every $R > 0$, $h \in \mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$ agrees with $H$, and every translate `translateInSpace h z` belongs to $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$ (since $(y, p) \mapsto (y + z, p)$ is an isometry of the product metric, which induces the same uniform structure as the Euclidean product metric). Because $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$ is a closed subspace of $C_b(\mathbb{R}^n \times \overline{B}(0, R))$ with the same supremum norm, compactness of the closure in $C_b$ is equivalent to relative compactness in $\mathrm{BUC}$. Thus the body is logically equivalent to Definition 5.3.
- **`translateInSpace` — PASS:** `BoundedContinuousFunction.mkOfBound ⟨fun q => h (q.1 + z, q.2), ...⟩ (2 * ‖h‖) ...` defines $(y, p) \mapsto h(y + z, p)$ in $C_b(\mathbb{R}^n \times \overline{B}(0, R))$, with pointwise evaluation `translateInSpace h z q = h (q.1 + z, q.2)` by `rfl`.

### 2. Carrier / type
- **`IsAlmostPeriodicInSpace` — PASS:** Predicate `Prop` on curried `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` (matching the project's convention for Hamiltonians and section 14's explicit Euclidean setting), using `Metric.closedBall 0 R` (closed ball, matching $\overline{B}(0, R)$ in Tran) with Mathlib's product metric (uniformly equivalent to the Euclidean metric on $\mathbb{R}^n \times \mathbb{R}^n$).
- **`translateInSpace` — PASS:** Maps `(ℝⁿ × closedBall 0 R) →ᵇ ℝ` and `ℝⁿ` into `(ℝⁿ × closedBall 0 R) →ᵇ ℝ`.

### 3. Well-definedness independently of representatives
- **`IsAlmostPeriodicInSpace` — PASS:** Although the body uses `∃ h`, the equation `∀ y p, h (y, p) = H y p.1` determines `h` uniquely by `BoundedContinuousFunction.ext`; the existential merely witnesses that the restriction of `H` to `ℝⁿ × closedBall 0 R` is bounded and continuous. No quotient or representative choice is involved.
- **`translateInSpace` — PASS:** Equality in `BoundedContinuousFunction` is pointwise extensional; the oscillation bound `2 * ‖h‖` and proof fields of `mkOfBound` do not affect the value.

### 4. Characterization vs consistency
- **`IsAlmostPeriodicInSpace` — PASS:** Exact biconditional characterization of Tran's Definition 5.3 (`H ∈ C(ℝⁿ × ℝⁿ)` and for every $R > 0$, $\{H(\cdot + z, \cdot) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n \times \overline{B}(0, R))$).
- **`translateInSpace` — PASS:** Exact definition of spatial translation on $C_b(\mathbb{R}^n \times \overline{B}(0, R))$.

### 5. Arbitrary choice / junk values
- **`IsAlmostPeriodicInSpace` — PASS:** No `Classical.choose` and no junk values. Because $R > 0$, $0 \in \overline{B}(0, R)$ and $\mathbb{R}^n \times \overline{B}(0, R)$ is nonempty for every $n \in \mathbb{N}$, so the uniform norm on $C_b(\mathbb{R}^n \times \overline{B}(0, R))$ is always the genuine supremum of $\lvert h(y, p) \rvert$.
- **`translateInSpace` — PASS:** Marked `noncomputable` only because `2 * ‖h‖` references the `Real.sSup`-based norm as a bound witness; the resulting function `(y, p) ↦ h (y + z, p)` involves no arbitrary choice or junk values (even for $R < 0$, where the domain is empty and both `h` and `translateInSpace h z` are the unique empty function).

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfied by $H(y, p) = \lVert p \rVert$, continuous $\mathbb{Z}^n$-periodic Hamiltonians, and [[Quasi-Periodic-Hamiltonian-Example]]; falsified for $n \ge 1$ by $H(y, p) = \lVert p \rVert - \arctan(y_1)$, whose spatial translates restricted to $p = 0$ have no uniformly convergent subsequence.
- **Vault note accuracy:** The note's statement, why-it-matters, behaviour (including `isAlmostPeriodicInSpace_iff_totallyBounded`), fidelity section (Definition 5.3, `def: almost periodic H`, `chapter-almostperiodic.tex`, lines 95–102; `translateInSpace_apply`; `docs/SPEC_CHANGES.md` entry of 11 December 2026), and vacuity check all accurately match `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean` and Tran (2021).
- **Coherence:** `mfg.py coherence` on this branch reports `1193 notes, 0 problems`.
