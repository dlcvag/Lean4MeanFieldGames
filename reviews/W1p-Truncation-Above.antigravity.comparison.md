# Fidelity audit: `W1p-Truncation-Above`

- **Note:** `vault/AnalysisBase/Sobolev/W1p-Truncation-Above.md`
- **Lean declaration:** `AnalysisBase.Sobolev.w1p_posPartAbove` (`lean/AnalysisBase/Interface/Sobolev/Boundary.lean:152-154`), an `abbrev` for `TauCeti.W1p.posPartAbove` (`TauCeti/Analysis/Sobolev/W1p/ChainRule.lean:913`, TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`)
- **Challenge:** none (interface definition note, tagged `project-lemma`)
- **Source:** none (`sources: []`; standard Sobolev truncation above a level, e.g. Stampacchia's truncation lemma, recorded as a project definition restating TauCeti through the interface layer)
- **Fingerprint:** `845da78d4021c0e98863be0037a66b61eaf8b771abe6f4a5c455b348ccd1416d`

Verdict: PASS

## Premises from the mathematical setting (reconstructed before reading Lean)

For an open subset $\Omega$ of a finite-dimensional real inner product space $E$ equipped with an additive Haar measure $\mu$ (a positive scalar multiple of Lebesgue measure, matching `docs/SPEC_CHANGES.md`, 25 November 2026 owner ruling), an exponent $1 \le p < \infty$, and a level $k \ge 0$:
- Given $u \in W^{1,p}(\Omega)$ (an equivalence class of $\mu|_{\Omega}$-a.e. equal functions in $L^p(\Omega)$ with weak gradient $\nabla u \in L^p(\Omega; E)$), the truncation of $u$ above $k$ is the unique element $(u - k)^+ \in W^{1,p}(\Omega)$ whose value is $\max(u(x) - k, 0)$ for $\mu$-a.e. $x \in \Omega$ and whose weak gradient is $\mathbf{1}_{\{u > k\}} \nabla u$ for $\mu$-a.e. $x \in \Omega$.
- Taking $k \ge 0$ guarantees $0 \le \max(u - k, 0) \le \lvert u \rvert$ pointwise, so $(u - k)^+ \in L^p(\Omega)$ holds even when $\mu(\Omega) = \infty$ (whereas for $k < 0$ and $u = 0$ on $\Omega = E$ with $\dim E \ge 1$, the constant $-k > 0$ fails to belong to $L^p(E)$).
- At $k = 0$, $(u - 0)^+$ reduces to the positive part $u^+$.
- Truncation also preserves $W^{1,\infty}(\Omega)$, so omitting $p = \infty$ requires an explicit justification in `## Fidelity` (`plan.md` section 7).

## Binder and hypothesis table

Every binder and hypothesis of `AnalysisBase.Sobolev.w1p_posPartAbove`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type u_1}` | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on the setting of the TauCeti Sobolev spaces) | Ambient space $E$, replacing $\mathbb{R}^n$ for Sobolev declarations reached through the TauCeti interface. |
| `[MeasurableSpace E]` | typing | Measurable space structure needed to form `MeasureTheory.Measure E`. |
| `[NormedAddCommGroup E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on the setting of the TauCeti Sobolev spaces) | Normed additive group structure underlying the real inner product space $E$. |
| `[InnerProductSpace ℝ E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on the setting of the TauCeti Sobolev spaces) | Real inner product structure on $E$ identifying weak gradients with vectors in $E$. |
| `[FiniteDimensional ℝ E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on the setting of the TauCeti Sobolev spaces) | Finite-dimensionality of $E$, ensuring $E \cong \mathbb{R}^n$ and nontrivial compactly supported test functions. |
| `[BorelSpace E]` | typing | Identifies the measurable structure on $E$ with the Borel $\sigma$-algebra of its norm topology. |
| `{mu : MeasureTheory.Measure E}` | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on the setting of the TauCeti Sobolev spaces) | Ambient measure $\mu$ on $E$. |
| `[mu.IsAddHaarMeasure]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on the setting of the TauCeti Sobolev spaces) | Additive Haar measure on $E$ (a positive scalar multiple of Lebesgue measure). |
| `{Omega : TopologicalSpace.Opens E}` | standing | Open set $\Omega \subseteq E$ on which $W^{1,p}(\Omega)$ is defined. |
| `{p : ENNReal}` | standing | Integrability exponent $p$ of $W^{1,p}(\Omega)$. |
| `[Fact (1 ≤ p)]` | standing | Lower bound $1 \le p$ required by `AnalysisBase.Sobolev.W1p`. |
| `(hp : p ≠ ⊤)` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas and endpoints) | Finite exponent $p < \infty$; `## Fidelity` explicitly records that $p = \infty$ also holds mathematically but is omitted because `TauCeti.W1p.hasWeakFDerivOn_posPartAbove` covers $p < \infty$ only. |
| `{k : ℝ}` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas) | Real truncation threshold $k$ of the project definition $(u - k)^+$. |
| `(hk : 0 ≤ k)` | ruled (plan.md section 7, 22 November 2026 ruling on project lemmas) | Nonnegativity $k \ge 0$, guaranteeing $0 \le (u - k)^+ \le \lvert u \rvert \in L^p(\Omega)$ on arbitrary open sets $\Omega$ (including infinite-measure ones); disclosed and justified in `## Fidelity`. |
| `(u : ↥(AnalysisBase.Sobolev.W1p mu Omega p))` | standing | Input Sobolev function $u \in W^{1,p}(\Omega)$ (equivalence class of a.e.-equal $L^p$ value-gradient jets satisfying `HasWeakFDerivOn`). |

No `excess` hypotheses appear.

## Independent existence and uniqueness proof sketch (project definition)

Given $1 \le p < \infty$, $k \ge 0$, and $u \in W^{1,p}(\Omega)$:
1. **$L^p$ membership:** Since $k \ge 0$, for every $x \in \Omega$, $0 \le \max(u(x) - k, 0) \le \max(u(x), 0) \le \lvert u(x) \rvert$, and $\lVert \mathbf{1}_{\{u > k\}}(x) \nabla u(x) \rVert \le \lVert \nabla u(x) \rVert$. Measurability and domination by $u, \nabla u \in L^p(\Omega)$ place both $(u - k)^+$ and $\mathbf{1}_{\{u > k\}} \nabla u$ in $L^p(\Omega)$.
2. **Weak gradient:** For $\varepsilon > 0$, define $F_\varepsilon \in C^1(\mathbb{R})$ by $F_\varepsilon(t) = \sqrt{(t - k)^2 + \varepsilon^2} - \varepsilon$ for $t > k$ and $F_\varepsilon(t) = 0$ for $t \le k$. Then $F_\varepsilon(0) = 0$ (since $k \ge 0$), $0 \le F_\varepsilon'(t) \le 1$, $\lvert F_\varepsilon(t) \rvert \le \lvert t \rvert$, $F_\varepsilon(t) \to \max(t - k, 0)$, and $F_\varepsilon'(t) \to \mathbf{1}_{\{t > k\}}$ pointwise as $\varepsilon \to 0^+$. By the $C^1$ weak chain rule for $W^{1,p}(\Omega)$ ($1 \le p < \infty$), for every test function $\varphi \in C_c^\infty(\Omega)$ and direction $v \in E$,
   $$\int_\Omega F_\varepsilon(u) \, \partial_v \varphi \, d\mu = -\int_\Omega \langle F_\varepsilon'(u) \nabla u, v \rangle \, \varphi \, d\mu.$$
   Since $u, \nabla u \in L^p(\Omega) \subseteq L^1_{\mathrm{loc}}(\Omega)$ and $\varphi$ has compact support in $\Omega$, dominated convergence as $\varepsilon \to 0^+$ yields $\int_\Omega (u - k)^+ \, \partial_v \varphi \, d\mu = -\int_\Omega \langle \mathbf{1}_{\{u > k\}} \nabla u, v \rangle \, \varphi \, d\mu$.
3. **Uniqueness:** On an open set $\Omega \subseteq E$ with an additive Haar measure $\mu$ on finite-dimensional $E$, weak gradients are unique $\mu|_{\Omega}$-a.e. (`TauCeti.W1p.ext_value`), so $(u - k)^+$ is uniquely determined in $W^{1,p}(\Omega)$ by its a.e. value.

## Five separate definition verdicts

1. **Body — PASS:** `AnalysisBase.Sobolev.w1p_posPartAbove` (`lean/AnalysisBase/Interface/Sobolev/Boundary.lean:152-154`) is literally `abbrev w1p_posPartAbove (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) : W1p mu Omega p := TauCeti.W1p.posPartAbove hp hk u`, which calls `TauCeti.W1p.posPartAboveOfMemLp hp k u (W1p.memLp_posPartAbove hk u)` (`TauCeti/Analysis/Sobolev/W1p/ChainRule.lean:880, 913`), assembling the `W1p` element from the `MemLp.toLp` classes of `fun x => max (W1p.value u x - k) 0` and `{x | k < W1p.value u x}.indicator (W1p.gradient u)` with the verified weak-derivative proof `W1p.hasWeakFDerivOn_posPartAbove`. The interface theorems `w1p_value_posPartAbove_ae` and `w1p_gradient_posPartAbove_ae` (lines 158–170) restate the upstream characterizations verbatim.
2. **Carrier / type — PASS:** Maps `AnalysisBase.Sobolev.W1p mu Omega p` into itself (`Submodule ℝ (TauCeti.Sobolev1JetLp mu Omega p)`), matching the already-approved space `[[Sobolev-Spaces-Open-Sets]]`.
3. **Well-definedness independently of representatives — PASS:** Elements of `W1p mu Omega p` are $L^p$ equivalence classes modulo $\mu|_{\Omega}$-a.e. equality. Changing the chosen representative of `W1p.value u` on a $\mu|_{\Omega}$-null set changes `fun x => max (W1p.value u x - k) 0` only on that null set, leaving its `Lp` class unchanged, and `TauCeti.W1p.ext_value` ensures the `W1p` element is uniquely determined by its `Lp` value component. The proof arguments `hp : p ≠ ⊤` and `hk : 0 ≤ k` are propositions and do not affect the value (and `TauCeti.W1p.posPartAboveOfMemLp_eq_posPartAbove` confirms independence of the `MemLp` proof as well).
4. **Characterization vs consistency — PASS:** Exact characterization of the standard Sobolev truncation $(u - k)^+$ for $1 \le p < \infty$ and $k \ge 0$, uniquely characterized by its a.e. value $\max(u - k, 0)$ (`w1p_value_posPartAbove_ae`, `TauCeti.W1p.ext_value`), with weak gradient $\mathbf{1}_{\{u > k\}} \nabla u$ a.e. (`w1p_gradient_posPartAbove_ae`) and coinciding with the positive part $u^+$ at $k = 0$ (`TauCeti.W1p.posPartAbove_zero`).
5. **Arbitrary choice / junk values — PASS:** No `Classical.choose` and no junk values. While `W1p.value u` coerces an `Lp` equivalence class to a function representative, `MemLp.toLp` re-quotients modulo $\mu|_{\Omega}$-a.e. equality and `W1p.mk` requires verified `MemLp` and `HasWeakFDerivOn` proofs, so the resulting `W1p` element has no dependence on arbitrary choices.

## Interface claim, vacuity, prose, and coherence checks

- **Upstream interface restatement claim:** Verified (`plan.md` section 7). `lake-manifest.json` pins `TauCeti` at revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, `lean/AnalysisBase/Interface/Sobolev/Boundary.lean:152-154` defines `w1p_posPartAbove` purely as an `abbrev` for `TauCeti.W1p.posPartAbove`, and `TauCeti/Analysis/Sobolev/W1p/ChainRule.lean:913` contains that declaration.
- **Note against Lean:** Exact match in domain, space, measure, exponent $1 \le p < \infty$, threshold $k \ge 0$, a.e. value formula, a.e. weak gradient formula, $k = 0$ specialization, and named helper theorems (`w1p_value_posPartAbove_ae`, `w1p_gradient_posPartAbove_ae`).
- **Vacuity and non-triviality:** Non-vacuous and non-trivial: for $E = \mathbb{R}$, $\mu = \mathrm{volume}$, $\Omega = (-1, 1)$, $p = 2$, $k = 1/2$, and $u(x) = x \in W^{1,2}(-1, 1)$, $(u - 1/2)^+(x) = \max(x - 1/2, 0)$ has weak gradient $\mathbf{1}_{(1/2, 1)}$ a.e.; also applies at $k = 0$, $p = 1$, unbounded $\Omega = \mathbb{R}$ (for $u \in C_c^\infty(\mathbb{R})$), and $\dim E = 0$.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `1318 notes, 0 problems` (the four open-task warnings printed on this branch belong to other proved notes, not `W1p-Truncation-Above`), and there is no zero-argument `Prop` in the closure of `w1p_posPartAbove`.
