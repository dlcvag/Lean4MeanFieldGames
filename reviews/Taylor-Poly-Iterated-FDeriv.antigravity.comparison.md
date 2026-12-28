Verdict: PASS

# Audit comparison: `Taylor-Poly-Iterated-FDeriv`

- **Note:** `vault/AnalysisBase/Holder/Taylor-Poly-Iterated-FDeriv.md`
- **Lean declarations:** `AnalysisBase.Holder.contDiff_taylorPoly`, `iteratedFDeriv_taylorPoly_eq_zero`, `iteratedFDeriv_taylorPoly_succ`, `iteratedFDeriv_taylorPoly_const`, `iteratedFDeriv_taylorPoly_const_diag`, `iteratedFDeriv_taylorPoly_diag`, `taylorPoly_self`, `taylorPoly_add_smul`
- **Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets` (`Challenges/AnalysisBase/Holder/TaylorJets.lean:42-99`)
- **Source:** None (`sources: []`, `tags: ["analysis", "holder-spaces", "project-lemma"]`). Audited as a project lemma (`plan.md` section 7).
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Intended mathematical statements (project lemma, no printed source)

For real normed spaces $E, F$, an arbitrary function $u : E \to F$, $x_0 \in E$, and $k \in \mathbb{N}$, writing $T = T_k u(x_0; \cdot)$:
1. $T$ is $C^n$ for every $n \in \mathbb{N} \cup \{\infty, \omega\}$ (`WithTop ℕ∞`), and $T(x_0) = u(x_0)$.
2. $D^m T(x) = 0$ for all $x \in E$ and $m > k$ (in particular $m = k + 1$).
3. $D^k T(x) = D^k T(x_0)$ for all $x \in E$, and $D^k T(x)[w, \dots, w] = D^k u(x_0)[w, \dots, w]$ for all $x, w \in E$.
4. For all $i \le k$ and $w \in E$, $D^i T(x_0)[w, \dots, w] = D^i u(x_0)[w, \dots, w]$.
5. For all $w \in E$ and $s \in \mathbb{R}$, $T(x_0 + s w) = \sum_{j=0}^{k} \frac{s^j}{j!} D^j u(x_0)[w, \dots, w]$.

## Proof sketch (`plan.md` section 7)

Each summand of $T(x)$ is $x \mapsto \frac{1}{j!} M_j(x - x_0, \dots, x - x_0)$ where $M_j = D^j u(x_0)$ is a continuous $j$-linear map $E^j \to F$.
- **Smoothness (`contDiff_taylorPoly`):** Every continuous $j$-linear map evaluated on the diagonal is analytic (`ContDiff ℝ ω`, hence `ContDiff ℝ n` for every `n : WithTop ℕ∞`), because it is a bounded homogeneous polynomial of degree $j$; translating by $x_0$, scaling by $(j!)^{-1}$, and summing over `range (k + 1)` preserves `ContDiff ℝ n`.
- **Higher derivatives vanish (`iteratedFDeriv_taylorPoly_eq_zero`, `_succ`):** By induction on $j$, the $m$-th Fréchet derivative of $h \mapsto M_j(h, \dots, h)$ vanishes identically for $m > j$ (at each step the derivative is a sum of $(j-1)$-linear maps in $h$ evaluated on the diagonal). Since `iteratedFDeriv` is linear on smooth functions, summing over $j \le k < m$ gives `D^m T(x) = 0`; `_succ` is the case $m = k + 1$.
- **Constancy of $D^k T$ (`iteratedFDeriv_taylorPoly_const`):** Since $T$ is smooth, $D^k T$ is differentiable everywhere with `fderiv ℝ (iteratedFDeriv ℝ k T) x = 0` (from `D^{k+1} T = 0`). On the convex space $E$, a differentiable map with zero derivative is constant (`is_const_of_fderiv_eq_zero`).
- **Ray formula (`taylorPoly_add_smul`):** Plugging $x = x_0 + s w$ gives $x - x_0 = s w$; by $j$-linearity of `iteratedFDeriv ℝ j u x₀`, $D^j u(x_0)[s w, \dots, s w] = s^j D^j u(x_0)[w, \dots, w]$.
- **Value at $x_0$ (`taylorPoly_self`):** Taking $w = 0, s = 0$ (or `x = x₀`), only the $j = 0$ term survives, giving $u(x_0)$.
- **Diagonal jets (`iteratedFDeriv_taylorPoly_diag`):** Since $T$ is smooth, `iteratedDeriv_comp_add_smul` identifies `D^i T(x₀)[w]^i` with the $i$-th derivative at $s = 0$ of $s \mapsto T(x_0 + s w)$. By `taylorPoly_add_smul`, this is a polynomial in $s$ whose $i$-th derivative at $0$ picks out the $j = i$ term: $(i!)^{-1} \cdot i! \cdot D^i u(x_0)[w]^i = D^i u(x_0)[w]^i$.
- **Constant diagonal $k$-th jet (`iteratedFDeriv_taylorPoly_const_diag`):** Combine `iteratedFDeriv_taylorPoly_const` with `iteratedFDeriv_taylorPoly_diag` at $i = k$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` (all 8) | ruled (plan.md section 7, project lemma) | Domain and codomain spaces |
| `[NormedAddCommGroup E] [NormedSpace ℝ E]` (all 8) | typing | Real normed space structure on `E` |
| `[NormedAddCommGroup F] [NormedSpace ℝ F]` (all 8) | typing | Real normed space structure on `F` |
| `(k : ℕ) (u : E → F) (x₀ : E)` (all 8) | ruled (plan.md section 7, project lemma) | Order, function, and base point (no smoothness needed; statements are about the polynomial itself) |
| `{n : WithTop ℕ∞}` (`contDiff_taylorPoly`) | ruled (plan.md section 7, project lemma) | Arbitrary regularity `n ∈ ℕ ∪ {∞, ω}` |
| `{m : ℕ}`, `(hm : k < m)` (`_eq_zero`) | ruled (plan.md section 7, project lemma) | Derivative order strictly above `k` |
| `(x : E)` (`_eq_zero`, `_succ`, `_const`, `_const_diag`) | ruled (plan.md section 7, project lemma) | Evaluation point |
| `(w : E)` (`_add_smul`, `_diag`, `_const_diag`), `(s : ℝ)` (`_add_smul`) | ruled (plan.md section 7, project lemma) | Direction vector and ray parameter |
| `{i : ℕ}`, `(hi : i ≤ k)` (`_diag`) | ruled (plan.md section 7, project lemma) | Jet order at most `k` |

## Constants, witnesses, and checks

- **Constants and witnesses:** Pure equalities/smoothness facts with no existential witnesses or unspecified constants.
- **Vacuity and junk values:** Non-vacuous for all `E, F, k, u, x₀`. No smoothness of `u` is required because `T` itself is always analytic (`contDiff_taylorPoly`), and both sides of `_diag` use the same `D^i u(x₀)` value (junk or true); `## Fidelity` states this clearly and notes that equality of full multilinear maps (not just diagonals) is not claimed.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1865 notes, 0 problems` with no warnings for `Taylor-Poly-Iterated-FDeriv`.
