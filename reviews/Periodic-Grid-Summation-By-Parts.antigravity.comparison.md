Verdict: PASS

## Source & Premises Reconstruction

The note `vault/NumericsBase/Schemes/Periodic-Grid-Summation-By-Parts.md` is tagged `project-lemma` with `sources: []` (per `plan.md`, section 7). Its statement defines the scope:
- With the forward and backward differences $D_\pm$ and the inner product $\langle \cdot, \cdot \rangle_h$ of `[[Periodic-Grid-Difference-Operators]]`, on the periodic grid $\mathbb{Z}/N$ with $N \ge 1$ (`[NeZero N]`) and mesh $h = 1/N$, for all grid functions $y, z$:
  1. $D_- D_+ y = D_+ D_- y$ (for every $N \in \mathbb{N}$: `periodicBackwardDiff_forwardDiff_comm`).
  2. $(D_- D_+ y)_i = (y_{i+1} - 2y_i + y_{i-1})/h^2 = (\Delta_h y)_i$ (`periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`, for $N \ge 1$).
  3. $\langle y, D_- z \rangle_h = -\langle D_+ y, z \rangle_h$ (`periodicGridInner_backwardDiff`) and $\langle y, D_+ z \rangle_h = -\langle D_- y, z \rangle_h$ (`periodicGridInner_forwardDiff`).
  4. $\langle y, -D_- D_+ y \rangle_h = \|D_+ y\|_h^2$ (`periodicGridInner_neg_laplacian`).
  5. $\|D_- y\|_h^2 = \|D_+ y\|_h^2$ (`periodicGridInner_backwardDiff_self`).

## Comparison: Vault Note vs. Lean Declarations

All six declarations in `Challenges/NumericsBase/Schemes/PeriodicGridPoincare.lean` match the vault statement literally:
- `periodicBackwardDiff_forwardDiff_comm {N : ℕ} (y : ZMod N → ℝ) : periodicBackwardDiff N (periodicForwardDiff N y) = periodicForwardDiff N (periodicBackwardDiff N y)`
- `periodicBackwardDiff_forwardDiff_eq_periodicLaplacian {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (i : ZMod N) : periodicBackwardDiff N (periodicForwardDiff N y) i = periodicLaplacian (1 / (N : ℝ)) y i`
- `periodicGridInner_backwardDiff {N : ℕ} [NeZero N] (y z : ZMod N → ℝ) : periodicGridInner N y (periodicBackwardDiff N z) = -periodicGridInner N (periodicForwardDiff N y) z`
- `periodicGridInner_forwardDiff {N : ℕ} [NeZero N] (y z : ZMod N → ℝ) : periodicGridInner N y (periodicForwardDiff N z) = -periodicGridInner N (periodicBackwardDiff N y) z`
- `periodicGridInner_neg_laplacian {N : ℕ} [NeZero N] (y : ZMod N → ℝ) : periodicGridInner N y (-(periodicBackwardDiff N (periodicForwardDiff N y))) = periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y)`
- `periodicGridInner_backwardDiff_self {N : ℕ} [NeZero N] (y : ZMod N → ℝ) : periodicGridInner N (periodicBackwardDiff N y) (periodicBackwardDiff N y) = periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y)`

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{N : ℕ}` (in all six declarations) | ruled (plan.md, section 7, project lemma) | Grid size $N \in \mathbb{N}$ stated in the note. |
| `[NeZero N]` (in items 2–5) | ruled (plan.md, section 7, project lemma) | Encodes $N \ge 1$ stated in the note for finite-grid sums and $h = 1/N \ne 0$. |
| `(y : ZMod N → ℝ)` (in all six declarations) | ruled (plan.md, section 7, project lemma) | Grid function $y$ on $\mathbb{Z}/N$ stated in the note. |
| `(z : ZMod N → ℝ)` (in `periodicGridInner_backwardDiff`, `periodicGridInner_forwardDiff`) | ruled (plan.md, section 7, project lemma) | Second grid function $z$ on $\mathbb{Z}/N$ stated in item (3). |
| `(i : ZMod N)` (in `periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`) | ruled (plan.md, section 7, project lemma) | Pointwise grid index $i \in \mathbb{Z}/N$ matching $(D_- D_+ y)_i = (\Delta_h y)_i$. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** `[NeZero N]` keeps $N \ge 1$ in items (2)–(5), so `ZMod N` is finite (never `ZMod 0 = ℤ`) and `1 / (N : ℝ) ≠ 0`, avoiding division-by-zero junk in `periodicGridInner` and `periodicLaplacian (1 / (N : ℝ))`. Item (1) uses no sums or division by `N` (`N * (...) = N * (...)` holds trivially for `N = 0` as well).
- **Non-vacuity:** Non-vacuous; for $N = 3$ and $y(0) = 1, y(1) = 0, y(2) = -1$ (and $z = y$), $D_+ y$, $D_- y$, and $D_- D_+ y$ are nonzero and verify every identity non-trivially.
- **Proof sketch:**
  - (1) Both sides at index $i$ expand to $N^2 (y_{i+1} - 2 y_i + y_{i-1})$ using $(i + 1) - 1 = i = (i - 1) + 1$ in `ZMod N`.
  - (2) Expanding `periodicBackwardDiff N (periodicForwardDiff N y) i` gives $N^2 (y_{i+1} - 2y_i + y_{i-1}) = (y_{i+1} - 2y_i + y_{i-1}) / (1 / N)^2 = \text{periodicLaplacian}\,(1/N)\,y\,i$ since `(N : ℝ) ≠ 0`.
  - (3) Reindexing the finite sum over `ZMod N` via the bijection `i ↦ i + 1` gives $\sum_i y_i z_{i-1} = \sum_i y_{i+1} z_i$, whence $\langle y, D_- z \rangle_h = \sum_i y_i (z_i - z_{i-1}) = \sum_i (y_i - y_{i+1}) z_i = -\langle D_+ y, z \rangle_h$, and similarly for $\langle y, D_+ z \rangle_h = -\langle D_- y, z \rangle_h$.
  - (4) Apply `periodicGridInner_backwardDiff` with $z = D_+ y$ and pull the minus sign across the inner product.
  - (5) Apply `periodicGridInner_forwardDiff` with $z = D_- y$, commute $D_+ D_- y = D_- D_+ y$ via (1), and apply (4).
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Periodic-Grid-Summation-By-Parts`.
