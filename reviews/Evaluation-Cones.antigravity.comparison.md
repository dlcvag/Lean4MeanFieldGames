# Fidelity audit: `Evaluation-Cones`

- **Note:** `vault/PDEBase/HamiltonJacobi/Evaluation-Cones.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.evalSet`
  - `PDEBase.HamiltonJacobi.evalCone`
  - `PDEBase.HamiltonJacobi.evalSetZero`
  - `PDEBase.HamiltonJacobi.evalConeZero`
- **Spec file:** `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean` (lines 70–97)
- **Challenge:** none (definition note)
- **Fingerprint:** `21784381a72375b85a372075fc9d611629d7c775bcafea34a22b10c538d137f8`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Sections 6.1 and 6.2 (`chapter-convextorus.tex`, lines 105–123 for $\mathcal{F}_\lambda$ and $\mathcal{G}_{z, \lambda}$; lines 315–323 for $\mathcal{F}_0$ and $\mathcal{G}_0$).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `chapter-convextorus.tex` (lines 105–123 and 315–323):
- Fix $h > 0$. For $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$, set $H_\phi(y, p) = \max_{\lvert v \rvert \le h} (p \cdot v - \phi(y, v))$ for $(y, p) \in \mathbb{T}^n \times \mathbb{R}^n$.
- For $\lambda > 0$, define $\mathcal{F}_\lambda \subset C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n)$ by
  $$\mathcal{F}_\lambda = \{ (\phi, u) \in C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n) : u \text{ is a viscosity subsolution of } \lambda u + H_\phi(y, Du) \le 0 \text{ in } \mathbb{T}^n \}.$$
- For $(z, \lambda) \in \mathbb{T}^n \times (0, \infty)$, define the evaluation cone $\mathcal{G}_{z, \lambda} \subset C(\mathbb{T}^n \times \overline{B}_h)$ by
  $$\mathcal{G}_{z, \lambda} = \{ \phi - \lambda u(z) : (\phi, u) \in \mathcal{F}_\lambda \}.$$
- For $\lambda = 0$, define $\mathcal{F}_0 \subset C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n)$ by
  $$\mathcal{F}_0 = \{ (\phi, u) \in C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n) : u \text{ is a viscosity subsolution of } H_\phi(y, Du) \le 0 \text{ in } \mathbb{T}^n \},$$
  and define the cone $\mathcal{G}_0 \subset C(\mathbb{T}^n \times \overline{B}_h)$ by $\mathcal{G}_0 = \{ \phi : (\phi, u) \in \mathcal{F}_0 \}$.

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` (in `evalSet`, `evalCone`, `evalSetZero`, `evalConeZero`) | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{T}^n$, modeled by $\mathbb{Z}^n$-periodic lifts on `EuclideanSpace ℝ (Fin n)` (explicit Euclidean periodic setting per section 14; includes $n = 0$). |
| `h` (in `evalSet`, `evalCone`, `evalSetZero`, `evalConeZero`) | `(h : ℝ)` | source | Radius $h$ of the compact control ball $\overline{B}_h$. Tran assumes $h > 0$; Lean omits the positivity hypothesis from the definition binders and assumes `0 < h` in the lemmas. |
| `lam` (in `evalSet`, `evalCone`) | `(lam : ℝ)` | source | Discount parameter $\lambda$. Tran takes $\lambda > 0$ for $\mathcal{F}_\lambda, \mathcal{G}_{z, \lambda}$ and $\lambda = 0$ for $\mathcal{F}_0, \mathcal{G}_0$; defining `evalSet h lam` and `evalCone h z lam` for all `lam : ℝ` unifies both (`evalSetZero h = evalSet h 0` and `evalCone h z 0 = evalConeZero h`). |
| `z` (in `evalCone`) | `(z : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $z \in \mathbb{T}^n$, lifted to $\mathbb{R}^n$. Because every $u$ in `evalSet` is $\mathbb{Z}^n$-periodic, `evalCone h (z + k) lam = evalCone h z lam` for all $k \in \mathbb{Z}^n$. |

No `excess` hypotheses appear.

## Five separate definition verdicts

### 1. Body
- **`evalSet` — PASS:** `{p | IsPeriodicContinuousOnBall h p.1 ∧ Continuous p.2 ∧ AnalysisBase.Domains.IsPeriodic p.2 ∧ IsStaticViscositySubsolution Set.univ (fun y r q => lam * r + evalHamiltonian h p.1 y q) p.2}`. Because `Set.univ` is open, `IsStaticViscositySubsolution Set.univ` uses the ambient Fréchet superdifferential on $\mathbb{R}^n$, which for continuous $\mathbb{Z}^n$-periodic $u$ and $\mathbb{Z}^n$-periodic $H_\varphi$ is equivalent to being a viscosity subsolution of $\lambda u + H_\varphi(y, Du) \le 0$ on $\mathbb{T}^n$.
- **`evalCone` — PASS:** `{f | ∃ φ u, (φ, u) ∈ evalSet h lam ∧ f = fun q => φ q - lam * u z}`, matching $\mathcal{G}_{z, \lambda} = \{ \phi - \lambda u(z) : (\phi, u) \in \mathcal{F}_\lambda \}$.
- **`evalSetZero` — PASS:** `evalSet h 0`, where `0 * r + evalHamiltonian h p.1 y q = evalHamiltonian h p.1 y q`, matching $\mathcal{F}_0$.
- **`evalConeZero` — PASS:** `{φ | ∃ u, (φ, u) ∈ evalSetZero h}`, matching $\mathcal{G}_0 = \{ \phi : (\phi, u) \in \mathcal{F}_0 \}$ (and equal to `evalCone h z 0` for all $z$).

### 2. Carrier / type
- **`evalSet`, `evalSetZero` — PASS:** `Set ((ℝⁿ × ℝⁿ → ℝ) × (ℝⁿ → ℝ))`, encoding $C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n)$ via $\mathbb{Z}^n$-periodic lifts on $\mathbb{R}^n \times \mathbb{R}^n$ and $\mathbb{R}^n$ (explicit periodic-lift setting of section 14).
- **`evalCone`, `evalConeZero` — PASS:** `Set (ℝⁿ × ℝⁿ → ℝ)`, encoding subsets of $C(\mathbb{T}^n \times \overline{B}_h)$ via $\mathbb{Z}^n$-periodic lifts on $\mathbb{R}^n \times \mathbb{R}^n$.

### 3. Well-definedness independently of representatives
- **`evalSet`, `evalSetZero` — PASS:** Both `IsPeriodicContinuousOnBall h φ` and `evalHamiltonian h φ y q` read `φ` solely on `Set.univ ×ˢ Metric.closedBall 0 h`, so membership `(φ, u) ∈ evalSet h lam` depends only on the restriction of `φ` to $\mathbb{R}^n \times \overline{B}_h$ (and on the induced function on $\mathbb{T}^n \times \overline{B}_h$).
- **`evalCone` — PASS:** If `f₁, f₂ : ℝⁿ × ℝⁿ → ℝ` agree on $\mathbb{R}^n \times \overline{B}_h$ and `f₁ = φ₁ - lam * u z` with `(φ₁, u) ∈ evalSet h lam`, then `φ₂ := f₂ + lam * u z` agrees with `φ₁` on $\mathbb{R}^n \times \overline{B}_h$, hence `(φ₂, u) ∈ evalSet h lam` and `f₂ ∈ evalCone h z lam`. Moreover, because `u` is $\mathbb{Z}^n$-periodic, `evalCone h (z + k) lam = evalCone h z lam` for all $k \in \mathbb{Z}^n$, so `evalCone` depends on `z` only through its torus class in $\mathbb{T}^n$.
- **`evalConeZero` — PASS:** Inherits restriction-only dependence directly from `evalSetZero`.

### 4. Characterization vs consistency
- **`evalSet`, `evalCone`, `evalSetZero`, `evalConeZero` — PASS:** Each is the exact set-builder translation of Tran's $\mathcal{F}_\lambda$, $\mathcal{G}_{z, \lambda}$, $\mathcal{F}_0$, and $\mathcal{G}_0$ on periodic lifts, matching the source definitions biconditionally for all $h > 0$ (and $\lambda > 0$ where Tran requires it).

### 5. Arbitrary choice / junk values
- **`evalSet`, `evalCone`, `evalSetZero`, `evalConeZero` — PASS:** No `Classical.choose` appears. The only potential junk value is `sSup ∅ = 0` inside `evalHamiltonian h φ y q` when $h < 0$, or `sSup` of an unbounded set; membership in `evalSet` enforces `IsPeriodicContinuousOnBall h φ`, which makes `v ↦ inner ℝ q v - φ (y, v)` continuous on compact `closedBall 0 h`, so for all $h \ge 0$ the image is nonempty and compact and `evalHamiltonian` is a genuine attained maximum (`evalHamiltonian_attained`). All theorems restrict to `0 < h`, and this is explicitly disclosed in the note's vacuity check.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** For $h > 0$, $(0, 0) \in \mathcal{F}_\lambda$ and $0 \in \mathcal{G}_{z, \lambda}, \mathcal{G}_0$; meanwhile for constant $\varphi \equiv -1$, $H_\varphi(y, 0) = 1 > 0$, so $(-1, 0) \notin \mathcal{F}_0$, showing the sets are nonempty and proper.
- **Vault note accuracy:** The note's statement, why-it-matters (Lemmas 6.1, 6.2, 6.5; Theorems 6.3, 6.6; Proposition 6.7), behaviour (`pair_zero_mem_evalSet_of_nonneg`, $(\pm v \cdot D\psi, \pm \psi) \in \mathcal{F}_0$, $\mathcal{G}_0 = \mathcal{G}_{z, 0}$), fidelity section (`chapter-convextorus.tex`, lines 111–123 and 314–323; `docs/SPEC_CHANGES.md` entry of 11 December 2026), and vacuity check all accurately match `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean` and Tran (2021).
- **Coherence:** `mfg.py coherence` on this branch reports `1193 notes, 0 problems`.
