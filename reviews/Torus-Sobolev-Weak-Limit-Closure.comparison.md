# Fidelity Comparison: `Torus-Sobolev-Weak-Limit-Closure`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (§9.1, Proposition 9.1 and Remark 4(i), p. 264; Proposition 8.1, proof (a), pp. 203–204; and Theorem 3.7, p. 60), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$ and exponent $p \in [1, \infty]$ (`p : ℝ≥0∞` with $1 \le p$).
  - Family/sequence of pairs $u_n = (u_{n,1}, u_{n,2}) \in L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$ and limit pair $v = (v_1, v_2) \in L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$.
- **Hypotheses:**
  - Each pair $u_n$ satisfies the weak derivative relation in every coordinate $i \in \mathrm{Fin}\,d$: $\partial_i u_{n,1} = u_{n,2,i}$ weakly on $\mathbb{T}^d$.
  - $u_{n,1} \rightharpoonup v_1$ weakly in $L^p(\mathbb{T}^d)$ and $u_{n,2,i} \rightharpoonup v_{2,i}$ weakly in $L^p(\mathbb{T}^d)$ for every coordinate $i \in \mathrm{Fin}\,d$.
- **Conclusion:**
  The limit pair $v = (v_1, v_2)$ satisfies $\partial_i v_1 = v_{2,i}$ weakly on $\mathbb{T}^d$ for every coordinate $i \in \mathrm{Fin}\,d$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standard Sobolev exponent condition $1 \le p \le \infty$. |
| `{ι : Type*}` | `ruled` | General index type for filter limits, allowed by `section 14` of `plan.md` (see proof sketch below). |
| `{l : Filter ι}` | `ruled` | Filter replacing sequential `atTop`, allowed by `section 14` of `plan.md` (see proof sketch below). |
| `[NeBot l]` | `ruled` | Nontriviality of the filter $l$ ensuring uniqueness of limits in $\mathbb{R}$, per `section 14` of `plan.md`. |
| `{u : ι → Ambient d p}` | `ruled` | Indexed family in $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$, per the graph formulation in owner decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`). |
| `{v : Ambient d p}` | `ruled` | Candidate limit pair in $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$, per owner decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`). |
| `(hu : ∀ n i, HasWeakDeriv i (u n).1 ((u n).2 i))` | `source` | Hypothesis that each $u_n$ lies in the weak-gradient graph. |
| `(hf : ∀ F : StrongDual ℝ (Lp ℝ p (torusMeasure d)), Tendsto (fun n => F (u n).1) l (𝓝 (F v.1)))` | `source` | Weak convergence $u_{n,1} \rightharpoonup v_1$ in $L^p(\mathbb{T}^d)$ along $l$. |
| `(hg : ∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))), Tendsto (fun n => F ((u n).2 i)) l (𝓝 (F (v.2 i))))` | `source` | Weak convergence $u_{n,2,i} \rightharpoonup v_{2,i}$ in $L^p(\mathbb{T}^d)$ along $l$ for every coordinate $i$. |
| `(i : Fin d)` | `source` | Spatial coordinate index in the conclusion `∀ i, HasWeakDeriv i v.1 (v.2 i)`. |

## 3. Proof Sketch for Filter Generalization (`section 14` of `plan.md`)

For any coordinate $i \in \mathrm{Fin}\,d$ and smooth periodic test $\varphi \in \mathrm{SmoothPeriodic}\,d$, both $\varphi$ and $\partial_i \varphi$ belong to $L^\infty(\mathbb{T}^d) \subseteq L^{p'}(\mathbb{T}^d)$, so integration against $\varphi$ and against $\partial_i \varphi$ define continuous linear functionals $F_\varphi, F_{\partial_i \varphi} \in (L^p(\mathbb{T}^d))^*$. By `hu`, $F_\varphi((u_n)_{2,i}) + F_{\partial_i \varphi}((u_n)_1) = 0$ for every $n \in \iota$. By `hf` and `hg`, the left-hand side converges along $l$ to $F_\varphi(v_{2,i}) + F_{\partial_i \varphi}(v_1)$. Since $l$ is a nontrivial filter (`[NeBot l]`) and $\mathbb{R}$ is Hausdorff (`T2Space ℝ`), limits along $l$ are unique, giving $F_\varphi(v_{2,i}) + F_{\partial_i \varphi}(v_1) = 0$ for all $\varphi$, i.e. `HasWeakDeriv i v.1 (v.2 i)`.

## 4. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states the weak-limit closure of the weak-gradient relation along any nontrivial filter $l$ for $1 \le p \le \infty$, accurately citing `@Brezis2011`, §9.1, Remark 4(i) (p. 264) and Theorem 3.7 (p. 60).
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_weak_limit` in `lean/AnalysisBase/Sobolev/Torus.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no existential constants or witnesses.
- **Vacuity, Junk Values, and Definitions:**
  - `[NeBot l]` prevents vacuous filter convergence.
  - `HasWeakDeriv` bundles `Integrable` of both representatives and is invariant under a.e. equality, so no Bochner-integral junk occurs.

## 5. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `hasWeakDeriv_of_weak_limit`.
