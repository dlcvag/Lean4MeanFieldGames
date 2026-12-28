# Fidelity Audit: `Cylinder-Rellich-Strong-Weak-Limit`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Sources (background):** Project lemma (`tags` includes `project-lemma`) combining the periodic-cylinder adaptation of Rellich–Kondrachov compactness (Evans 2010, §5.7 Theorem 1, p. 286; Brezis 2011, Theorem 9.16, pp. 285–286) with reflexivity and weak sequential compactness of Sobolev spaces for $1 < p < \infty$ (Brezis Proposition 9.1, p. 264, and Theorem 3.18, p. 69; Evans Appendix D.4 Theorem 3, p. 723).

- **Mathematical statement:** On the cylinder $Q = (0, T) \times \mathbb{T}^d$ ($d \in \mathbb{N}$, $T > 0$) with measure $\mu_{d,T} = (\mathcal{L}^1\restriction(0,T)) \otimes m_{\mathbb{T}^d}$ and reflexive exponent $1 < p < \infty$, every bounded sequence $(u_n)$ in the cylinder Sobolev graph $G = W^{1,p}(Q)$ has a subsequence $(u_{\varphi(n)})$ and a limit $v \in G$ such that $V(u_{\varphi(n)}) \to V(v)$ strongly in $L^p(Q, \mu_{d,T})$ and $u_{\varphi(n)} \rightharpoonup v$ weakly in $G$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Sobolev.cylinder_rellich_strong_weak_limit` uses `SobolevGraph d T p` (a subtype of `Jet d T p = Option (Option (Fin d)) → CylinderLp d T p` cut out by the weak time and spatial derivative identities in `weakGraph d T p`, from `[[Cylinder-Sobolev-Space]]`) and `valueMap d T p` (the value projection):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Spatial dimension $d \in \mathbb{N}$ (including $d = 0$) in the cylinder project lemma (`plan.md` section 7, decided 22 November 2026, and section 14). |
| `{T : ℝ}` | `ruled` | Time horizon of $(0, T) \times \mathbb{T}^d$ in the cylinder project lemma (`plan.md` section 7, decided 22 November 2026). |
| `(hT : 0 < T)` | `ruled` | Positivity of the time horizon so $(0, T)$ is nonempty (`plan.md` section 7, decided 22 November 2026). |
| `{p : ENNReal}` | `source` | Sobolev exponent $p$. |
| `[Fact (1 ≤ p)]` | `typing` | Typeclass instance needed for `SobolevGraph d T p` and `Lp` normed space structure; mathematically redundant with `1 < p`. |
| `(hp : 1 < p)` | `source` | Lower bound of the reflexive range ($p = 1$ fails: ramps converging in $L^1$ to an interior step function have no $W^{1,1}$ limit; counterexample given in Fidelity). |
| `(hp_top : p ≠ ⊤)` | `source` | Upper bound of the reflexive range ($p = \infty$ fails: $u_n(t, x) = \int_0^t r_n(s)\,ds$ with Rademacher $r_n$ is bounded in $W^{1,\infty}$ but has no weakly convergent subsequence in $W^{1,\infty}$; counterexample given in Fidelity). |
| `{u : ℕ → AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p}` | `ruled` | Sequence in the cylinder Sobolev graph (`SobolevGraph d T p`, whose elements are tuples of value, time derivative, and spatial derivatives in `CylinderLp d T p` satisfying the weak derivative equations; `plan.md` section 7, decided 22 November 2026). |
| `(hu : Bornology.IsBounded (Set.range u))` | `source` | Boundedness of the sequence in the Sobolev graph norm. |

### Proof sketch (for the project lemma and `d = 0`)

- For $1 < p < \infty$, `CylinderLp d T p` is reflexive and separable, so the finite product `Jet d T p` is reflexive and separable, and its closed subspace `SobolevGraph d T p` is reflexive with separable dual.
- Since `Set.range u` is bounded in `SobolevGraph d T p`, weak sequential compactness (Eberlein–Šmulian / Brezis Theorem 3.18) yields a strictly increasing $\psi : \mathbb{N} \to \mathbb{N}$ and $v \in \mathrm{SobolevGraph}\ d\ T\ p$ such that $F(u_{\psi(n)}) \to F(v)$ for every $F \in \mathrm{StrongDual}\ \mathbb{R}\ (\mathrm{SobolevGraph}\ d\ T\ p)$.
- By cylinder Rellich–Kondrachov (`Cylinder-Rellich-Subsequence`), the bounded sequence $(u_{\psi(n)})$ has a further strictly increasing subsequence $\varphi = \psi \circ \chi$ whose values `valueMap (u (φ n))` converge strongly in `CylinderLp d T p` to some $f \in \mathrm{CylinderLp}\ d\ T\ p$.
- For every $L \in \mathrm{StrongDual}\ \mathbb{R}\ (\mathrm{CylinderLp}\ d\ T\ p)$, $L \circ \mathrm{valueMap} \in \mathrm{StrongDual}\ \mathbb{R}\ (\mathrm{SobolevGraph}\ d\ T\ p)$, so $L(\mathrm{valueMap}(u_{\varphi(n)})) \to L(\mathrm{valueMap}(v))$ by weak convergence and $\to L(f)$ by strong convergence. By Hahn–Banach separation, $f = \mathrm{valueMap}(v)$.
- For $d = 0$, $\mathbb{T}^0$ is a singleton of mass $1$, so $Q \cong (0, T)$ and the same argument applies to $W^{1,p}(0, T)$.

## 3. Constants and witnesses in the conclusion

The conclusion produces existential witnesses `v : SobolevGraph d T p` and `φ : ℕ → ℕ` (strictly increasing), which may depend on `d`, `T`, `p`, and `u`. There are no quantitative constants.

## 4. Source against note

- Front matter includes `"project-lemma"` in `tags`, and Fidelity clearly states that the simultaneous strong-value / weak-graph conclusion combines the cited compactness and reflexivity results rather than restating a single theorem verbatim.
- Both excluded endpoints $p = 1$ and $p = \infty$ genuinely fail for the stated conclusion, and Fidelity documents explicit counterexamples for both (satisfying `plan.md` section 7 and section 14).

## 5. Note against Lean

Every binder, hypothesis, and conclusion matches `AnalysisBase.Sobolev.cylinder_rellich_strong_weak_limit` term-for-term:
- Strong convergence `Tendsto (fun n => valueMap d T p (u (φ n))) atTop (nhds (valueMap d T p v))` matches $\lim_{n\to\infty} \|V(u_{\varphi(n)}) - V(v)\|_{L^p} = 0$.
- Weak convergence `∀ F : StrongDual ℝ (SobolevGraph d T p), Tendsto (fun n => F (u (φ n))) atTop (nhds (F v))` matches $\lim_{n\to\infty} F(u_{\varphi(n)}) = F(v)$ for every continuous real linear functional $F$.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $d = 1$, $T = 1$, $p = 2$, constant sequence $u_n = 0$).
- **Junk values:** No raw integrals or `fderiv`s appear; `SobolevGraph` and `CylinderLp` are genuine normed spaces of a.e. classes.
- **Definitions:** `cylinderMeasure`, `SobolevGraph`, `valueMap` come from `Spec/Sobolev/Cylinder.lean` (`[[Cylinder-Measure]]`, `[[Cylinder-Sobolev-Space]]`).
- **Readability:** Clear, standard mathematical statement.
- **Weak targets:** Strong simultaneous compactness theorem for reflexive cylinder Sobolev spaces.
- **Known traps:** Weak compactness is restricted to $1 < p < \infty$ (not $L^1$ or $L^\infty$), with explicit counterexamples at both endpoints.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Cylinder-Rellich-Strong-Weak-Limit` / `cylinder_rellich_strong_weak_limit`.
