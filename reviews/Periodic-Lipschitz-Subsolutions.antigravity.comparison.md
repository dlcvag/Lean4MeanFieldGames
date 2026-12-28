# Fidelity audit: `Periodic-Lipschitz-Subsolutions`

- **Note:** `vault/PDEBase/HamiltonJacobi/Periodic-Lipschitz-Subsolutions.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions`
- **Specification module:** `lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean` (lines 43–47)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Section 7.5.1, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1473–1479, with owner decisions 1 and 2 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884).

## Source definition

In `chapter-weakkam.tex`, lines 1473–1479, $S(x, y)$ takes its supremum over the class
$$\bigl\{ v \in \mathrm{Lip}(\mathbb{T}^n) : v \text{ is a subsolution to } H(x, Du(x)) = \overline{H}(0) \text{ in } \mathbb{T}^n \bigr\}.$$
As in Chapter 4 of the library, $\mathrm{Lip}(\mathbb{T}^n)$ is modeled by Lipschitz $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and viscosity subsolution on $\mathbb{T}^n$ is tested on $\mathbb{R}^n$.

## Binder and parameter audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Hamiltonian $H(x, p)$ lifted from $\mathbb{T}^n \times \mathbb{R}^n$ to $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(c : ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Level parameter $c$ standing in for $\overline{H}(0)$ so `Spec/` need not invoke `effectiveHamiltonian`; theorems pin $c = \overline{H}(0)$ via `IsCellConstant H 0 c`. |

## Definition audit

1. **Body:**
   $$\{v \text{ satisfying } (\exists K : \mathrm{NNReal},\; \mathrm{LipschitzWith}\ K\ v) \land \mathrm{IsPeriodic}\ v \land \mathrm{IsStaticViscositySubsolution}\ \mathrm{Set.univ}\ (\lambda x\, \_ \, p \mapsto H\ x\ p - c)\ v\}.$$
   - `∃ K : NNReal, LipschitzWith K v` captures Lipschitz continuity on $\mathbb{R}^n$ (and hence continuity, satisfying Definition 1.9's $v \in C(\mathbb{T}^n)$).
   - `IsPeriodic v` (`∀ (k : Fin n → ℤ) x, v (x + k) = v x`) captures functions on $\mathbb{T}^n$.
   - `IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) v` uses `frechetSuperdiffWithin Set.univ = frechetSuperdiff`, requiring $H(x, p) - c \le 0$ for every $x \in \mathbb{R}^n$ and $p \in D^+ v(x)$.
   - **Verdict on body:** PASS.
2. **Carrier / type:** `Set (EuclideanSpace ℝ (Fin n) → ℝ)`. This matches the library's lift representation of functions on $\mathbb{T}^n$ (`AnalysisBase.Domains.IsPeriodic`, owner decision 1 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 883). **Verdict on carrier:** PASS.
3. **Well-definedness independent of representatives:** Every $v$ in the set satisfies `IsPeriodic v`, so it descends uniquely to $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$; because $\mathbb{R}^n \to \mathbb{T}^n$ is a local isometry and $H(\cdot, p)$ is $\mathbb{Z}^n$-periodic in the theorems using this class, both the Lipschitz property and Fréchet superdifferentials depend only on the torus class $x \bmod \mathbb{Z}^n$. **Verdict on representative independence:** PASS.
4. **Exact characterization:** Membership in `periodicLipschitzSubsolutions H c` is equivalent to $v \in \mathrm{Lip}(\mathbb{T}^n)$ being a static viscosity subsolution of $H(x, Dv) - c = 0$ on $\mathbb{T}^n$ (not merely necessary or sufficient). **Verdict on characterization:** PASS.
5. **Arbitrary choice / junk values:** Pure set comprehension with no `Classical.choose`, `Classical.epsilon`, `sSup`, or fallback branch. When $c < \overline{H}(0)$ no periodic subsolution exists and the set accurately evaluates to $\emptyset$; at $c = \overline{H}(0)$ it is nonempty (e.g., $v = 0$ for $H(x, p) = \|p\|^2$, $c = 0$). **Verdict on arbitrary choice:** PASS.

## Edge cases and note consistency

- For $n = 0$, $\mathbb{R}^0 = \{0\}$, `IsPeriodic v` is automatic, and `periodicLipschitzSubsolutions H c` consists of functions $v : \{0\} \to \mathbb{R}$ when $H\ 0\ 0 \le c$ and is empty when $H\ 0\ 0 > c$.
- `vault/PDEBase/HamiltonJacobi/Periodic-Lipschitz-Subsolutions.md` prose and metadata match the Lean definition (minor non-blocking note: `## Fidelity` line 30 refers to lines `1474–1477` and `1471–1473`, which in the TeX file sit at `1476–1479` and `1473–1475`).

Verdict: PASS
