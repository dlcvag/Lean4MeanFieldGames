# Fidelity comparison: Kolmogorov-Riesz-Tight

Auditor: claude (Anthropic family). First audit 2026-11-22 (at `dc5a7d03`). Rechecked on 6 December 2026 in the clone `delegated/P-ENDPOINT-KOLMOGOROV-RIESZ-TIGHT`, branch `work/P-ENDPOINT-KOLMOGOROV-RIESZ-TIGHT` at `2531a8ed`. The statement has changed: the hypothesis `hp_top : p ≠ ⊤` is removed from the challenge and the Lean, and the note now states $1 \le p \le \infty$. Everything else in the signature is as I audited it. This comparison is revised for the new statement.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Corollary 4.27, printed pp. 113–114, with Theorem 4.26 (printed pp. 111–113) and Remark 13 (p. 114). Reread as page images (PDF pages 126–129) from the registered copy in the main checkout's `literature/books/foundations/Brezis2011.pdf`; the clone has no `literature/` folder.

Setting: real-valued functions on $\mathbb{R}^N$ with Lebesgue measure; $(\tau_h f)(x) = f(x+h)$. Hypotheses of Corollary 4.27: $F$ is a bounded set in $L^p(\mathbb{R}^N)$ with $1 \le p < \infty$; (22) $\|\tau_h f - f\|_p \to 0$ as $|h| \to 0$ uniformly in $f \in F$, that is, for every $\varepsilon>0$ there is $\delta>0$ with $\|\tau_h f - f\|_p < \varepsilon$ for all $f \in F$ and all $h$ with $|h| < \delta$; (27) for every $\varepsilon > 0$ there is a bounded measurable $\Omega \subset \mathbb{R}^N$ with $\|f\|_{L^p(\mathbb{R}^N \setminus \Omega)} < \varepsilon$ for all $f \in F$. Conclusion: $F$ has compact closure in $L^p(\mathbb{R}^N)$, norm topology. No other hypothesis. Remark 13: the converse holds (for the stated finite exponents).

The source excludes $p = \infty$ in both Theorem 4.26 and Corollary 4.27 and says nothing about it. Its proof of Step 1 (Hölder and Fubini for $|\cdot|^p$) and of Step 3 use finite $p$. In (27) the printed tail norm is over $\mathbb{R}^n \setminus \Omega$ with a lowercase $n$; the ambient space is $\mathbb{R}^N$ throughout, so this is a misprint for $N$ (I saw it on the page).

$F$ is a set; a family indexed by an arbitrary type has the same range.

## Source against note

The note states the corollary for a family $(f_i)_{i\in\iota}$ of real functions in $L^p(\mathbb{R}^d)$, Lebesgue measure, with the three hypotheses in Brezis's form and his conclusion, for $1 \le p \le \infty$. For finite $p$ this is Corollary 4.27 exactly. The endpoint $p = \infty$ is not in the source: the note's Fidelity says so, and says it is the project's extension. It is added under the Endpoints rule of plan.md section 14 and logged in `docs/SPEC_CHANGES.md` (5 December 2026, citing rulings R12 and R15). I class it `ruled` and check it with my own sketch.

**My proof sketch at $p = \infty$.** Let $(f_i)$ be bounded by $M$ in $L^\infty(\mathbb{R}^d)$ and satisfy hypotheses 2 and 3. Fix $\varepsilon > 0$. Take $\delta$ from hypothesis 2, and a smooth $\rho \ge 0$ with $\int \rho = 1$ supported in $B(0,\delta)$. Put $g_i = \rho * f_i$. For each $y$ with $|y| < \delta$, $|f_i(x-y) - f_i(x)| \le \varepsilon$ for a.e. $x$; the function $(x,y) \mapsto f_i(x-y)-f_i(x)$ is jointly measurable for a measurable representative, so by Fubini, for a.e. $x$ the bound holds for a.e. $y$, and then $|g_i(x) - f_i(x)| \le \int \rho(y)|f_i(x-y)-f_i(x)|\,dy \le \varepsilon$. So $\|g_i - f_i\|_\infty \le \varepsilon$ for all $i$. Each $g_i$ is continuous, $|g_i| \le M$ and $|g_i(x_1) - g_i(x_2)| \le M\|\nabla\rho\|_1|x_1-x_2|$, uniformly in $i$. Take $\Omega$ from hypothesis 3 for $\varepsilon$ and a closed ball $\bar B_R \supset \Omega$. By Arzelà–Ascoli on $\bar B_R$, finitely many indices $i_1,\dots,i_n$ are such that every $g_i$ is within $\varepsilon$ of some $g_{i_k}$ uniformly on $\bar B_R$. Then a.e. on $\bar B_R$, $|f_i - f_{i_k}| \le |f_i-g_i| + |g_i-g_{i_k}| + |g_{i_k}-f_{i_k}| \le 3\varepsilon$, and a.e. off $\bar B_R \supset \Omega$, $|f_i - f_{i_k}| \le |f_i|+|f_{i_k}| < 2\varepsilon$. The essential supremum over $\mathbb{R}^d$ is the maximum of the two, so $\|f_i - f_{i_k}\|_\infty \le 3\varepsilon$. The family is totally bounded in the complete space $L^\infty(\mathbb{R}^d)$, so its closure is compact. At $d = 0$ the space is a point with unit mass, $L^\infty = \mathbb{R}$, and boundedness alone gives the conclusion. So the statement is true at $p = \infty$ for every $d$.

The hypotheses at $p=\infty$ are not vacuous: they force each $f_i$ to agree a.e. with a uniformly continuous function vanishing at infinity, and any finite family of such functions, or $\{t\varphi : |t|\le1\}$ for a fixed continuous compactly supported $\varphi$, satisfies all three.

The note also says that the converse (Remark 13) fails at $p = \infty$ and gives two singleton families: the constant $1$ (compact, not tight, in positive dimension) and the indicator of a half-space (compact, translation differences of norm 1). Both are correct, and the note claims no converse. This is explanation, not part of the target.

## Note against Lean and challenge

The challenge and the solution have the same signature (compared by reading both files; the report says `check_challenge` passed, which I did not rerun):

```lean
theorem kolmogorov_riesz_tight {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)))
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    (h_tight : ∀ ε : ℝ, 0 < ε → ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ ∀ i,
        eLpNorm (f i) p (volume.restrict Ωᶜ) < ENNReal.ofReal ε) :
    IsCompact (closure (Set.range fun i => (hf i).toLp (f i)))
```

With `p : ℝ≥0∞` and `[Fact (1 ≤ p)]` and no `hp_top`, the range is exactly $1 \le p \le \infty$, as the note says. The note's generated block still prints the old signature with `hp_top`; the export regenerates it.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | typing | Dimension $N$. $d = 0$ is a one-point space where the statement is true (checked above, also at $p=\infty$); it only enlarges the source's class. |
| `p : ℝ≥0∞` | ruled (plan.md section 14, Endpoints; docs/SPEC_CHANGES.md, 5 December 2026) | Source: $1 \le p < \infty$. The value $p = \infty$ is the project's extension, true by the proof sketch above. |
| `[Fact (1 ≤ p)]` | source | $p \ge 1$. |
| `ι`, `f : ι → ℝᵈ → ℝ` | typing | A family of real functions standing for the set $F$ (equivalent: $F$ = range). |
| `hf : ∀ i, MemLp (f i) p volume` | source | $F \subset L^p(\mathbb{R}^N)$. |
| `h_bdd : IsBounded (range (toLp (f i)))` | source | $F$ bounded in $L^p$ (the bornology of the normed space `Lp`). |
| `h_trans`: `ε`, `0 < ε` | source | the $\varepsilon$ of (22). |
| `h_trans`: `δ`, `0 < δ` | source | the $\delta$ of (22). |
| `h_trans`: `h`, `‖h‖ < δ`, `i` | source | all $h$ with $\vert h\vert  < \delta$ (Euclidean norm), all members of $F$. |
| `h_trans`: `eLpNorm (x ↦ f i (x+h) - f i x) p volume < ofReal ε` | source | $\Vert \tau_h f - f\Vert _p < \varepsilon$; the function is in $L^p$, so no junk value. At `p = ⊤` it is the essential supremum. |
| `h_tight`: `ε`, `0 < ε` | source | the $\varepsilon$ of (27). |
| `h_tight`: `Ω`, `IsBounded Ω`, `MeasurableSet Ω` | source | bounded measurable set. |
| `h_tight`: `eLpNorm (f i) p (volume.restrict Ωᶜ) < ofReal ε` | source | $\Vert f\Vert _{L^p(\mathbb{R}^N \setminus \Omega)} < \varepsilon$ for all $i$. At `p = ⊤` it is the essential supremum off $\Omega$. |
| conclusion `IsCompact (closure (range (toLp (f i))))` | source | compact closure in `Lp ℝ p volume`, norm topology, as in the book. |

Constants and witnesses: none in the conclusion; the existence quantifiers sit in the hypotheses ($\delta(\varepsilon)$, $\Omega(\varepsilon)$), as in the book.

## Traps

- Junk values: `eLpNorm` of $f_i(\cdot + h) - f_i$ and of $f_i$ on the restricted measure are finite and genuine because $f_i \in L^p$, for every $p$ including `⊤`. `ENNReal.ofReal ε` is $\varepsilon$ since $\varepsilon > 0$. The `closure` is taken in `Lp ℝ p volume`, a normed space, so it is the norm closure. No `toReal`, no integral, no division in the statement.
- Vacuity: hypotheses are satisfiable at every $p$ (examples above). Not trivially true.
- Unused hypotheses: the Lean proof uses all four. Mathematically, for $d \ge 1$ boundedness follows from the other two (chain translations from a point off $\Omega$, where the function is small); it is Brezis's own hypothesis, so it is `source`, and it is needed at $d = 0$.
- Class restriction: none. Real values as in the book; `volume` on `EuclideanSpace ℝ (Fin d)` is Lebesgue measure.
- Extra hypotheses: none. The statement stands alone.
- Mathlib restatement: no; Mathlib has no Kolmogorov–Riesz theorem.
- Fidelity section: accurate. It gives the source's range, names the endpoint as the project's, records the reading of the misprint in (27), and explains why no converse is claimed at $p=\infty$. The misprint in (27) is reported in the delegated report and is not yet in `paper_registry/misprints/`; it does not change the statement.
- Coherence: I did not rerun `mfg.py coherence` in this clone, because it waits for the machine's build slot and I was told to compile nothing. The statement has no project definition in its closure and is a theorem with arguments.

Verdict: PASS

For finite $p$ the Lean statement says what Corollary 4.27 says, binder by binder, on the book's own setting. At $p = \infty$ it is a true extension, declared as such in the note and logged in `docs/SPEC_CHANGES.md`.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit 9abcab54 on 2026-12-06T13:10Z.

No warning or problem names this note.

Last line: coherence: 1063 notes, 1 problems
