# Fidelity audit: `Projected-Aubry-Set-Strict-Subsolution-Characterization`

- **Note:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Strict-Subsolution-Characterization.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.not_mem_projectedAubrySet_iff`
- **Challenge module:** `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean` (lines 103–109)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 7.37 (`prop: another characterization of Aubry`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1640–1643; proof lines 1645–1657), generalized via Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decisions 1, 2, and 9 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 891).

## Source statement

Proposition 7.37 (`prop: another characterization of Aubry`) states, under `eq: H weak KAM`: for $y \in \mathbb{T}^n$, $y \notin \mathcal{A}$ if and only if there exists a subsolution $w \in \mathrm{Lip}(\mathbb{T}^n)$ to $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$ that is strict at $y$, i.e., there exists $q \in D^- w(y)$ such that $H(y, q) < \overline{H}(0)$.

By Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584) and owner decision 9 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 891), `eq: H weak KAM` is relaxed to $H \in C(\mathbb{T}^n \times \mathbb{R}^n)$ convex in $p$ and coercive uniformly in $x$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Hamiltonian $H(x, p)$. |
| `hH.continuous : Continuous (Function.uncurry H)` | `standing` | Continuity of $H$, from Remark 7.34 (`chapter-weakkam.tex`, lines 1576–1584), strictly weaker than `eq: H weak KAM`. |
| `hH.periodic : ∀ (k : Fin n → ℤ) y p, H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p` | `standing` | $\mathbb{Z}^n$-periodicity of $H(\cdot, p)$, expressing $H$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, lines 17–21, 1576–1584). |
| `hH.coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | `standing` | Uniform coercivity in $p$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `hconv : ∀ x, ConvexOn ℝ Set.univ (H x)` | `standing` | Convexity of $p \mapsto H(x, p)$ (`chapter-weakkam.tex`, lines 1576–1584). |
| `{c : ℝ}` | `source` | Critical level $\overline{H}(0)$. |
| `hc : IsCellConstant H 0 c` (`∃ v, Continuous v ∧ IsPeriodic v ∧ IsCellSolution H 0 c v`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Uniquely characterizes $c = \overline{H}(0)$ without naming `effectiveHamiltonian` in a challenge. |
| `(y : EuclideanSpace ℝ (Fin n))` | `source` | Arbitrary point $y \in \mathbb{T}^n$ in the lift. |

## Conclusion audit

- **Lean conclusion:**
  $$y \notin \mathrm{projectedAubrySet}\ H\ c \;\leftrightarrow\; \exists w \in \mathrm{periodicLipschitzSubsolutions}\ H\ c,\; \exists q \in \mathrm{frechetSubdiffWithin}\ \mathrm{Set.univ}\ w\ y,\; H\ y\ q < c.$$
- Because `Set.univ` is open, `𝓝[Set.univ] y = 𝓝 y`, so `frechetSubdiffWithin Set.univ w y` equals the ambient Fréchet subdifferential $D^- w(y)$.
- Quantifier order (`∀ y, ... ↔ ∃ w, ∃ q, ...`) allows the witness subsolution $w$ and subgradient $q$ to depend on $y, H, c$, matching "for $y \in \mathbb{T}^n$, $y \notin \mathcal{A}$ iff there exists $w$ ... and $q \in D^- w(y)$".

## Mathematical truth, Remark 7.34 proof sketch, edge cases, and vacuity

- **Generalization validity (Remark 7.34):**
  1. **(→) Forward direction:** Suppose $y \notin \mathcal{A}$. By `periodicMetricSubsolution_properties` (valid under Remark 7.34), $S(\cdot, y) \in \mathrm{periodicLipschitzSubsolutions}\ H\ c$ is a static viscosity solution of $H(x, Du) - c = 0$ on $\mathbb{R}^n \setminus (y + \mathbb{Z}^n)$ and a subsolution on all of $\mathbb{R}^n$. Thus $S(\cdot, y)$ can only fail `IsCellSolution H 0 c` through the supersolution test at some lattice translate $y + k$ ($k \in \mathbb{Z}^n$). By $\mathbb{Z}^n$-periodicity of $S(\cdot, y)$ and $H$, $D^- S(\cdot, y)(y + k) = D^- S(\cdot, y)(y)$ and $H(y + k, q) = H(y, q)$, so there exists $q \in D^- S(\cdot, y)(y)$ with $H(y, q) < c$. Taking $w = S(\cdot, y)$ establishes the right-hand side (avoiding needing $\psi_y$, though $\psi_y$ also works).
  2. **(←) Converse direction:** Suppose $w \in \mathrm{periodicLipschitzSubsolutions}\ H\ c$ and $q \in D^- w(y)$ satisfies $H(y, q) < c$. Under `hH.coercive` and `hc`, `periodicLipschitzSubsolutions H c` has uniformly bounded differences, so $S(x, y) \ge w(x) - w(y)$ holds for all $x \in \mathbb{R}^n$, with equality $S(y, y) = 0 = w(y) - w(y)$ at $x = y$. Hence $q \in D^- S(\cdot, y)(y)$ directly from the definition of Fréchet subdifferential, and $H(y, 0 + q) - c = H(y, q) - c < 0$, so `S(·, y)` fails `IsCellSolution H 0 c` and therefore $y \notin \mathcal{A}$.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, $H(0, 0) = c$ from `hc`, and $0 \in \mathcal{A}$, so both sides of the equivalence are `False`.
- **Non-vacuity:** For $H(x, p) = \|p\|^2$, $c = 0$, both sides are false everywhere ($\mathcal{A} = \mathbb{R}^n$); for $n = 1$, $H(x, p) = \|p\| - (1 - \cos(2\pi x))$, $c = 0$, both sides are true on $\mathbb{R} \setminus \mathbb{Z}$ and false on $\mathbb{Z}$.
- **Note consistency & misprints:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-Strict-Subsolution-Characterization.md` accurately reflects the Lean statement and source, and explicitly logs row 73 of `paper_registry/misprints/Tran2021.md` (`chapter-weakkam.tex`, line 1653, where "for all `y`" in the proof means "for all `x`").

Verdict: PASS
