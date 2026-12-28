Verdict: PASS

# Audit Comparison: Lp-Essential-Sup-Sequence-Real

- **Note:** `vault/AnalysisBase/Lp/Lp-Essential-Sup-Sequence-Real.md`
- **Lean declarations:** `AnalysisBase.Lp.exists_seq_runningMax_tendsto_ae_upper`, `AnalysisBase.Lp.exists_mem_ae_dominating`
- **Challenge:** `Challenges.AnalysisBase.Lp.EssentialSupSequence` (`Challenges/AnalysisBase/Lp/EssentialSupSequence.lean:22-47`)
- **Fingerprint:** `5417314d254a5880bce613a64222e3ac570b305327efd0eb701079543c1c81a2`
- **Source:** Project lemma (`project-lemma` tag in front matter, `sources: []`). No printed source states these results in this form (`plan.md` section 7, 22 November 2026 ruling).

## Source Reconstruction

The note carries the `project-lemma` tag in its front matter and `sources: []`, and its Fidelity section states plainly that no printed source states these results in this form: they are project lemmas of measure theory adapted from an earlier formalization in this project (`plan.md` section 7, 22 November 2026 ruling).

## Proof Sketch (`project-lemma` verification)

1. **`exists_seq_runningMax_tendsto_ae_upper`:** Let $\mu$ be a finite measure on $(X, \mathcal{M})$. Consider the functional
   $$J(h) = \int_X \arctan(h(x))\,d\mu(x)$$
   defined for any $\mu$-a.e. measurable $h : X \to \mathbb{R}$ since $\arctan$ is continuous and bounded by $\pi/2$ on a finite measure space, so $-\frac{\pi}{2}\mu(X) \le J(h) \le \frac{\pi}{2}\mu(X)$. Let $\mathcal{G}$ be the set of finite pointwise maxima $h_S(x) = \max_{g \in S} g(x)$ over finite nonempty $S \subseteq \mathcal{F}$. Since $\mathcal{F}$ is nonempty, $\mathcal{G}$ is nonempty and $\alpha := \sup_{h \in \mathcal{G}} J(h) \in \mathbb{R}$ is finite. Choose finite nonempty $S_m \subseteq \mathcal{F}$ with $J(h_{S_m}) > \alpha - 1/(m + 1)$ for all $m \in \mathbb{N}$, enumerate the countable nonempty union $\bigcup_{m \in \mathbb{N}} S_m$ as $(f_k)_{k \in \mathbb{N}}$ with $f_k \in \mathcal{F}$, and set
   $$M_n(x) = \max_{0 \le k \le n} f_k(x).$$
   For each $k$, `hB` gives $f_k \le B$ $\mu$-a.e., so outside a single $\mu$-null set $N = \bigcup_{k \in \mathbb{N}} \{x : f_k(x) > B(x)\}$ (no measurability of $B$ is needed) the sequence $(M_n(x))_n$ is nondecreasing and bounded above by $B(x) \in \mathbb{R}$. Setting $f^*(x) = \lim_{n \to \infty} M_n(x)$ where the limit exists in $\mathbb{R}$ (and $0$ on $N$), $f^* : X \to \mathbb{R}$ is $\mu$-a.e. measurable and $M_n(x) \to f^*(x)$ for $\mu$-a.e. $x$. Dominated convergence with dominating constant $\pi/2$ yields $J(f^*) = \lim_{n \to \infty} J(M_n) = \alpha$ (since $J(M_n) \ge J(h_{S_m})$ once $\{f_0, \dots, f_n\} \supseteq S_m$). For any $g \in \mathcal{F}$, $M_n \vee g \in \mathcal{G}$ gives $J(f^* \vee g) = \lim_{n \to \infty} J(M_n \vee g) \le \alpha = J(f^*)$, so $\int_X (\arctan(f^* \vee g) - \arctan f^*)\,d\mu = 0$ with nonnegative integrand; thus $\arctan(f^* \vee g) = \arctan f^*$ $\mu$-a.e., and strict monotonicity of $\arctan$ forces $g \le f^*$ $\mu$-a.e.

2. **`exists_mem_ae_dominating`:** Pick $u_0 \in \mathcal{U}$ from `hne`. Since $\mathcal{U} \subseteq \mathcal{S}$, $\mathcal{S}$ is nonempty, so applying item 1 to $\mathcal{S}$ gives $f_k \in \mathcal{S}$ and $f^* : X \to \mathbb{R}$ with $\max_{k \le n} f_k \to f^*$ $\mu$-a.e. and $s \le f^*$ $\mu$-a.e. for all $s \in \mathcal{S}$. Define $v_n = u_0 \vee f_0 \vee \dots \vee f_n$. By induction on $n$ using `hUmax`, every $v_n \in \mathcal{U}$. Pointwise in $x$, $n \mapsto v_n(x)$ is nondecreasing, and $\mu$-a.e. $v_n(x) = u_0(x) \vee M_n(x) \to u_0(x) \vee f^*(x)$. Hence `hUlim` places $u^* := u_0 \vee f^* \in \mathcal{U}$, and $s \le f^* \le u^*$ $\mu$-a.e. for every $s \in \mathcal{S}$.

## Comparison

1. **Project-lemma compliance (`plan.md` section 7, 22 November 2026 ruling):**
   - Front matter carries `project-lemma`; Fidelity states plainly that no printed source states these results in this form; and the proof sketch above verifies both theorems as written.
2. **Note against Lean:**
   - Every hypothesis and conclusion of `exists_seq_runningMax_tendsto_ae_upper` and `exists_mem_ae_dominating` in `Challenges/AnalysisBase/Lp/EssentialSupSequence.lean:22-47` matches items 1–2 of the Statement verbatim.
   - Fidelity correctly highlights that `(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => f k x)` is a genuine finite maximum (avoiding `⊥` default values), that `B` prevents $+\infty$ limits (no measurability on `B` is needed), and that in item 2 closure of `S` under `⊔` is not needed, monotonicity of `v n` is required pointwise everywhere, and `w : X → ℝ` is real valued.
3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** Existential witnesses `(f : ℕ → X → ℝ)` and `fs : X → ℝ` in item 1 and `ustar ∈ U` in item 2 match the Statement.
   - **Vacuity:** Non-vacuous, witnessed by a one-point space $X$ with Dirac measure $\mu$, $\mathcal{F} = \{\text{const } 0\}$, $B = \text{const } 0$, and $\mathcal{U} = \mathcal{S} = \{\text{const } 0\}$.
   - **Junk values:** Uses `Finset.sup'` on a proved nonempty `Finset.range (n + 1)`; no `fderiv`, integrals, or divisions appear in the Challenge statements.
4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Lp-Essential-Sup-Sequence-Real`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}`, `[MeasurableSpace X]` | typing | Ambient measurable space type and $\sigma$-algebra instance for real-valued functions and $\mu$. |
| `{μ : Measure X}`, `[IsFiniteMeasure μ]` | ruled (plan.md section 7) | Finite measure space $(X, \mu)$ in the project lemma. |
| `(ℱ : Set (X → ℝ))`, `(hne : ℱ.Nonempty)` | ruled (plan.md section 7) | Nonempty family of real-valued functions in `exists_seq_runningMax_tendsto_ae_upper`. |
| `(hm : ∀ f ∈ ℱ, AEMeasurable f μ)` | ruled (plan.md section 7) | A.e. measurability of members of $\mathcal{F}$ so $\int \arctan(h)\,d\mu$ is defined. |
| `(hB : ∃ B : X → ℝ, ∀ f ∈ ℱ, ∀ᵐ x ∂μ, f x ≤ B x)` | ruled (plan.md section 7) | Common a.e. real-valued upper bound preventing pointwise $+\infty$ limits on positive-measure sets. |
| `(U S : Set (X → ℝ))`, `(hUS : U ⊆ S)`, `(hne : U.Nonempty)` | ruled (plan.md section 7) | Nonempty subset $\mathcal{U} \subseteq \mathcal{S}$ in `exists_mem_ae_dominating`. |
| `(hm : ∀ s ∈ S, AEMeasurable s μ)`, `(hB : ∃ B : X → ℝ, ∀ s ∈ S, ∀ᵐ x ∂μ, s x ≤ B x)` | ruled (plan.md section 7) | A.e. measurability and uniform a.e. upper bound for members of $\mathcal{S}$. |
| `(hUmax : ∀ u ∈ U, ∀ s ∈ S, u ⊔ s ∈ U)` | ruled (plan.md section 7) | Closure of $\mathcal{U}$ under pointwise maximum with elements of $\mathcal{S}$. |
| `(hUlim : ∀ (v : ℕ → X → ℝ) (w : X → ℝ), ... → w ∈ U)` | ruled (plan.md section 7) | Closure of $\mathcal{U}$ under real-valued a.e. limits of pointwise nondecreasing sequences in $\mathcal{U}$. |
