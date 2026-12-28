Verdict: PASS

# Audit comparison: `Taylor-Poly-Comp-Affine`

- **Note:** `vault/AnalysisBase/Holder/Taylor-Poly-Comp-Affine.md`
- **Lean declarations:** `AnalysisBase.Holder.taylorPoly_comp_affine`, `AnalysisBase.Holder.taylorPoly_comp_smul`
- **Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets` (`Challenges/AnalysisBase/Holder/TaylorJets.lean:144-158`)
- **Source:** None (`sources: []`, `tags: ["analysis", "holder-spaces", "project-lemma"]`). Audited as a project lemma (`plan.md` section 7).
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Intended mathematical statements (project lemma, no printed source)

For real normed spaces $E, F, G$, an arbitrary function $u : E \to F$, and $k \in \mathbb{N}$:
1. For any continuous linear equivalence $L : G \simeq_L E$, translation vector $b \in E$, and points $z_0, z \in G$, writing $A(y) = b + L y$,
   $$T_k (u \circ A)(z_0; z) = T_k u(A z_0; A z).$$
2. For any $\rho \ne 0$ in $\mathbb{R}$ and $x_0, y \in E$,
   $$T_k (w \mapsto u(x_0 + \rho w))(0; y) = T_k u(x_0; x_0 + \rho y).$$

## Proof sketch (`plan.md` section 7)

- **Part 1 (`taylorPoly_comp_affine`):** Write $v(y) = u(b + L y)$. Because translation $x \mapsto b + x$ is a homeomorphism and $L : G \simeq_L E$ is a continuous linear equivalence, differentiability at every order $j$ transfers identically in both directions between $v$ at $z_0$ and $u$ at $b + L z_0$ — even when $u$ is not smooth (both sides give the zero fallback in the same orders). By `iteratedFDeriv_comp_add_left` and `ContinuousLinearEquiv.iteratedFDeriv_comp_right`, for every $j \in \mathbb{N}$ and $h \in G$,
  $$D^j v(z_0)[h, \dots, h] = D^j u(b + L z_0)[L h, \dots, L h].$$
  Setting $h = z - z_0$ and noting $L(z - z_0) = (b + L z) - (b + L z_0)$, every summand of `taylorPoly k v z₀ z` matches the corresponding summand of `taylorPoly k u (b + L z₀) (b + L z)`.
- **Part 2 (`taylorPoly_comp_smul`):** Specialize Part 1 to $G = E$, $L = \mathrm{ContinuousLinearEquiv.smulOfNeZero}\;\rho\;h\rho$, $b = x_0$, $z_0 = 0$, and $z = y$, noting $L(0) = 0$ and $L(y) = \rho y$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` (both), `{G : Type*}` (Part 1) | ruled (plan.md section 7, project lemma) | Domain, codomain, and reparametrized domain spaces |
| `[NormedAddCommGroup E] [NormedSpace ℝ E]` (both) | typing | Real normed space structure on `E` |
| `[NormedAddCommGroup F] [NormedSpace ℝ F]` (both) | typing | Real normed space structure on `F` |
| `[NormedAddCommGroup G] [NormedSpace ℝ G]` (Part 1) | typing | Real normed space structure on `G` |
| `(L : G ≃L[ℝ] E)`, `(b : E)` (Part 1) | ruled (plan.md section 7, project lemma) | Invertible continuous linear map (needed for exact chain rule without smoothness) and translation vector |
| `{ρ : ℝ}`, `(hρ : ρ ≠ 0)` (Part 2) | ruled (plan.md section 7, project lemma) | Nonzero rescaling factor (`## Fidelity` notes `ρ = 0` also holds trivially but isn't covered) |
| `(k : ℕ) (u : E → F)` (both) | ruled (plan.md section 7, project lemma) | Order and arbitrary function (no smoothness needed) |
| `(z₀ z : G)` (Part 1), `(x₀ y : E)` (Part 2) | ruled (plan.md section 7, project lemma) | Base and evaluation points |

## Constants, witnesses, and checks

- **Constants and witnesses:** Pure equalities with no existential witnesses or unspecified constants.
- **Vacuity and junk values:** Non-vacuous for all real normed spaces `E, F, G`, all `k : ℕ`, and any `u` (e.g., `u(x) = x^2`, `L = 2 • id`). Because `L` is a continuous linear equivalence, the `iteratedFDeriv` zero fallback occurs at the exact same orders on both sides, so the equality is exact with no smoothness hypothesis.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1865 notes, 0 problems` with no warnings for `Taylor-Poly-Comp-Affine`.
