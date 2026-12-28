# Fidelity audit: `Projected-Aubry-Set-By-Loops`

- **Note:** `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-By-Loops.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.projectedAubrySetByLoops`
- **Specification module:** `lean/PDEBase/Spec/HamiltonJacobi/AubrySetLoops.lean` (lines 73–76)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 7.44 (`eq: def y in Aubry`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 1952–1959), with owner decisions 1, 2, and 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 886).

## Source definition (premises first)

Definition 7.44 (`chapter-weakkam.tex`, lines 1952–1959) states: for some fixed $\delta > 0$, a point $y \in \mathbb{T}^n$ lies in $\mathcal{A}$ if
$$\inf \Bigl\{ \int_0^t \bigl(L(\gamma(s), \gamma'(s)) + \overline{H}(0)\bigr)\,ds : \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n) \text{ for } t > \delta,\; \gamma(0) = \gamma(t) = y \Bigr\} = 0.$$

## Binder and parameter audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(x, v)$ (`chapter-weakkam.tex`, line 1955). |
| `(c : ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Level parameter $c$ standing in for $\overline{H}(0)$; theorems pin $c = \overline{H}(0)$ via `IsCellConstant (hamOfTonelli L) 0 c`. |
| `(δ : ℝ)` | `source` | Duration threshold $\delta$ (`chapter-weakkam.tex`, line 1958); parameterized so Theorem 7.42 / Remark 7.43 prove independence of $\delta > 0$. |

## Definition audit

1. **Body:**
   $$\{ y \in \mathbb{R}^n : \mathrm{IsGLB}\ (\mathrm{loopActionValues}\ L\ c\ \delta\ y)\ 0 \}.$$
   - `IsGLB S 0` means `0 ∈ lowerBounds S ∧ ∀ a ∈ lowerBounds S, a ≤ 0`: if $S = \emptyset$, then `lowerBounds ∅ = Set.univ` contains `1` with `¬(1 ≤ 0)`, so `IsGLB ∅ 0` is `False`; if $S$ is unbounded below, `0 ∉ lowerBounds S` so `IsGLB S 0` is `False`. Thus `IsGLB (loopActionValues L c δ y) 0` holds if and only if `loopActionValues L c δ y` is nonempty, every loop action is `≥ 0`, and loop actions approach `0` arbitrarily closely, matching `inf {...} = 0` faithfully (owner decision 4 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 886).
   - **Verdict on body:** PASS.
2. **Carrier / type:** `Set (EuclideanSpace ℝ (Fin n))`, representing $\mathcal{A} \subseteq \mathbb{T}^n$ by its $\mathbb{Z}^n$-invariant lift in $\mathbb{R}^n$ (owner decision 1 in `docs/proposals/TRAN-CH7-STATEMENTS.md`, line 883). **Verdict on carrier / type:** PASS.
3. **Well-definedness independent of representatives:** Whenever $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic, `loopActionValues L c δ (y + m) = loopActionValues L c δ y` for every $m \in \mathbb{Z}^n$, so `y ∈ projectedAubrySetByLoops L c δ ↔ y + m ∈ projectedAubrySetByLoops L c δ`. **Verdict on representative independence:** PASS.
4. **Exact characterization:** For periodic Tonelli $L$, $c = \overline{H}(0)$, and $\delta > 0$, characterizes Definition 7.44 identically (and equals `projectedAubrySet (hamOfTonelli L) c` independently of $\delta > 0$ by Theorem 7.42 / Remark 7.43). **Verdict on characterization:** PASS.
5. **Arbitrary choice / junk values:** Uses `IsGLB` directly, with no `Real.sInf`, `Classical.choose`, or `Classical.epsilon`; empty sets (`IsGLB ∅ 0` false since `1 ∈ lowerBounds ∅`) and unbounded-below sets (`0 ∉ lowerBounds`) are both strictly excluded. **Verdict on arbitrary choice:** PASS.

## Edge cases and note consistency

- For $n = 0$, $c = -L(0, 0)$, and $\delta > 0$, `loopActionValues L c δ 0 = {0}`, so `projectedAubrySetByLoops L c δ = {0}`.
- `vault/PDEBase/HamiltonJacobi/Projected-Aubry-Set-By-Loops.md` prose, metadata, and `## Fidelity` accurately match the Lean definition, including recording row 74 of `paper_registry/misprints/Tran2021.md` ($t > \delta$ vs $T \ge \delta$).

Verdict: PASS
