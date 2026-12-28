# Fidelity audit: `Periodic-Metric-Subsolution`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Metric-Subsolution.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.periodicMetricSubsolution`
- **Specification module:** `lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean` (lines 55–58)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Section 7.5.1, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1473–1484, with owner decisions 1 and 2 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 233, 883–884).

## Source definition

In `chapter-weakkam.tex`, lines 1476–1484, Tran defines for $x, y \in \mathbb{T}^n$:
$$S(x, y) = \sup \bigl\{ v(x) - v(y) : v \in \mathrm{Lip}(\mathbb{T}^n) \text{ is a subsolution to } H(x, Du) = \overline{H}(0) \text{ in } \mathbb{T}^n \bigr\},$$
with the second slot $y$ serving as the fixed vertex and the first slot $x$ as the evaluation point.

## Binder and parameter audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Hamiltonian $H(x, p)$ lifted from $\mathbb{T}^n \times \mathbb{R}^n$ to $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(c : ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Critical level parameter $c$ standing in for $\overline{H}(0)$; theorems pin $c = \overline{H}(0)$ via `IsCellConstant H 0 c`. |
| `(x y : EuclideanSpace ℝ (Fin n))` | `source` | Points $x, y \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$, preserving exact slot order ($y$ is the vertex, $x$ is the variable). |

## Definition audit

1. **Body:**
   $$\mathrm{sSup}\bigl( (\lambda v \mapsto v\ x - v\ y)\ ''\ \mathrm{periodicLipschitzSubsolutions}\ H\ c \bigr).$$
   Matches $\sup \{ v(x) - v(y) : v \in \mathrm{Lip}(\mathbb{T}^n) \text{ subsolution of } H(x, Dv) = c \}$ verbatim, with $x$ first and vertex $y$ second (`v x - v y`). **Verdict on body:** PASS.
2. **Carrier / type:** Real-valued function `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` given `H` and `c`, matching the library's lift representation of functions on $\mathbb{T}^n \times \mathbb{T}^n$ (`IsPeriodic`, owner decision 1 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 233, 883). **Verdict on carrier:** PASS.
3. **Well-definedness independent of representatives:** Every $v \in \mathrm{periodicLipschitzSubsolutions}\ H\ c$ satisfies `IsPeriodic v`, so $v(x + k_1) - v(y + k_2) = v(x) - v(y)$ holds identically for every $k_1, k_2 \in \mathbb{Z}^n$; thus $S(x, y)$ depends only on the torus equivalence classes $[x], [y] \in \mathbb{T}^n$. **Verdict on representative independence:** PASS.
4. **Exact characterization:** Under `IsPeriodicCoerciveHamiltonian H` and `IsCellConstant H 0 c` ($c = \overline{H}(0)$), `periodicLipschitzSubsolutions H c` is nonempty (contains a continuous periodic cell solution, which is Lipschitz by coercivity) and every member shares a uniform Lipschitz constant $R$, so periodicity bounds $v(x) - v(y) \le R \sqrt{n}$. Thus `Real.sSup` computes the genuine supremum defining Tran's $S(x, y)$, with exact slot orientation matching $S(\cdot, y)$ as a cone with vertex $y$. **Verdict on characterization:** PASS.
5. **Arbitrary choice / junk values:** Uses `Real.sSup` (no `Classical.choose` or `Classical.epsilon`). `Real.sSup` returns Lean's fallback `0` if the image set is empty or unbounded above (e.g., if $c < \overline{H}(0)$ or $H$ is not coercive). At every level $c = \overline{H}(0)$ with `IsPeriodicCoerciveHamiltonian H`, the set is nonempty and bounded above, so the junk value is never reached; moreover, this convention is documented explicitly in both the Lean docstring and the vault note and matches `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.7. **Verdict on arbitrary choice:** PASS.

## Edge cases and note consistency

- For $n = 0$, $\mathbb{R}^0 = \{0\}$ and $S\ 0\ 0 = 0$ whenever $H\ 0\ 0 \le c$ (since $v\ 0 - v\ 0 = 0$ on a nonempty singleton) and $0$ otherwise.
- `vault/PDEBase/HamiltonJacobi/Periodic-Metric-Subsolution.md` prose, metadata, and `## Fidelity` accurately match the Lean definition (minor non-blocking line-number offset: `## Fidelity` line 30 writes `1474–1477` / `1471–1473`, which in the TeX file sit at `1476–1479` / `1473–1475`).

Verdict: PASS
