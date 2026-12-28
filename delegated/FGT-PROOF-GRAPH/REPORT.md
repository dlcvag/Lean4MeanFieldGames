# Report: `FGT-PROOF-GRAPH`

## Summary

Constructed the source-level proof dependency graph and node inventory for Ferreira, Gomes, and Tada (2021),
*Existence of Weak Solutions to Time-Dependent Mean-Field Games* (`literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`, 3,571 lines, SHA-256 `efde4e289f2892bc7c20d59b406a3417d85cd44a6aa2e378d046f17e75266d12`):

- `paper_registry/analysis/FerreiraGomesTada2021-graph.md`: Complete node inventory (188 nodes: all 122 active `\label{...}` declarations in exact source-line order, plus 66 standing, project `P.*`, sibling `S.*`, external `ext:*`, unlabelled proof-step `step:*`, `SOURCE_GAP` `gap:*`, and bibliography `cite:*` nodes), code-evidence review, closure analysis for `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, and `frtm2`, comparison with `FerreiraGomesUcer2025` and `GomesUcer2026`, `SOURCE_GAP` and author-observation review, and exact closure membership table with a reproducible validation script.
- `paper_registry/analysis/FerreiraGomesTada2021-graph.csv`: 349 directed `and` edges (`from,to,kind,where,note`) pointing from prerequisite to dependent step.

## Key Findings

1. **Closures of `MT` and `TOP`**:
   - **`MT` (Theorem 1.7, regularized existence and uniqueness)**: 75 nodes in its transitive closure, including 7 `SOURCE_GAP` nodes (`gap:Morrey-cylinder`, `gap:GagliardoNirenberg-cylinder`, `gap:Rellich-cylinder`, `gap:Schaefer-FPT`, `gap:ibp-cylinder-H2k`, `gap:local-lipschitz-composition`, `gap:terminal-shift-invariance`).
   - **`TOP` (Theorem 1.2, weak solution to the original problem `OP`)**: 97 nodes in its transitive closure (the 75 nodes of `MT` plus 22 nodes from Sections 1, 2, and 7 for spatial-mean centering `Defutild`, weak compactness `WCWS1`, Minty monotonicity `MORF`, spatial-mean gauge invariance `Equtu`, and the $\epsilon \to 0$ limit passage), adding 1 further `SOURCE_GAP` node (`gap:bochner-sobolev-reflexive` for reflexivity of $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$).
2. **Foundational requirements and what already exists**:
   - **Already in `lean/AnalysisBase/`**: cylinder measure and first-order cylinder traces/Green identities (`Sobolev/Cylinder*.lean`), torus model, periodic convolution, and slice Poincaré–Wirtinger (`Domains/Torus*.lean`, `Sobolev/TorusPoincare.lean`), $L^p$ Hölder/Young/reflexivity/weak compactness (`Lp/*.lean`, `FunctionalAnalysis/*.lean`), convex subgradient and integral weak lower semicontinuity (`Convex/*.lean`), and Minty / Stampacchia / Lax–Milgram (`Monotone/*.lean`).
   - **Still needed (`new-general`)**: higher-order space-time Sobolev spaces $H^{2k}(\Omega_T)$ ($2k > \frac{d+1}{2}+3$) on $\Omega_T = (0,T) \times \mathbb{T}^d$, Morrey's embedding (`eq:MorreyET`), higher-order Gagliardo–Nirenberg interpolation (`eqvp-4`), Rellich–Kondrachov compact embedding on the cylinder, Schaefer's fixed-point theorem (`thm:SFPT`), and the anisotropic Bochner–Sobolev space $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$.
3. **Neutral observations for the author**:
   - **Coupling regularity (`FGT-COUPLING-REGULARITY`)**: `OP`, `MP`, `fr1`, and `fr2` assume $g \in C^1(\mathbb{R}_0^+ \times \mathbb{R})$, whereas the model examples (`esth1`, `exaHg`, `Pwsu1`) use $g(m,\theta) = m^\tau + \theta$ with $\tau \in (0,1]$; in `ACC` (lines 1542–1560), local Lipschitz continuity of $g$ is invoked on $m_1 + m_0 \ge 0$, though continuity (or $\tau$-Hölder continuity) suffices for continuity of $A$.
   - **Uncentered $u_\epsilon$ in Proposition `Pwsu1` (`gap:pwsu1-uncentered-limit`)**: `eq:limHJ2` (lines 2585–2609) passes to the limit in $\int_{\Omega_T} u_\epsilon \varphi_t\,dx\,dt$ for $\varphi \ge 0$, $\varphi(0,\cdot)=0$ by citing `WCWS1` for $u_\epsilon \rightharpoonup u$ in $L^2(\Omega_T)$, whereas `WCWS1` only bounds the spatial-mean-centered $\tilde{u}_\epsilon = u_\epsilon - \langle u_\epsilon \rangle(t)$.
   - **Motivating boundary conditions `BCum` and `rmk:intparts`**: higher time-derivative boundary terms in repeated integration by parts affect only the informal PDE motivation in Remark `rmk:intparts`, not the variational Definition `DMPWS1` or the proofs of `MT` and `TOP`.

## Verification

- Verified that all 122 active `\label{...}` declarations in `FGT_Jan2020.tex` match the `Labelled nodes` table at their exact source lines.
- Verified that all 349 CSV edges have declared endpoints, zero duplicate `(from,to,kind)` triples, and form a strict DAG.
- Ran `python3 tools/mfg.py check` in the task clone.
