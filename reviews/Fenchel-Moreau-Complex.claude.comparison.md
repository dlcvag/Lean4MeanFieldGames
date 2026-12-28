# Fenchel-Moreau-Complex: Claude's comparison

Verdict: PASS. The note states Brezis, Proposition 11.25, the complex Fenchel–Moreau theorem, with Brezis's complex conjugate `φ*(f) = sup_x {Re⟨f, x⟩ − φ(x)}`. Brezis's `φ**` is restricted to `E`, and the Lean expresses it as the biconjugate on `E**` evaluated at `J x`, which is the same thing. Properness, convexity and lower semicontinuity are encoded faithfully for `φ : E → EReal`. Dropping completeness is allowed and true. There is no challenge, so the note is compared with the Lean alone.

## Premises from the source, written before reading the Lean

**Brezis (2011), §11.4, printed pp. 361–363.**
- Standing setting: "Throughout this section we assume that E is a vector space over C", normed. `E*` is the space of continuous `C`-linear functionals, and `E_R` is the underlying real space.
- Conjugate: for `φ : E → (−∞, +∞]`, `φ*(f) = sup_{x∈E} {Re⟨f, x⟩ − φ(x)}` for `f ∈ E*`. Brezis notes that `φ*(f) = φ_R*(I f)`.
- **Proposition 11.25.** If `φ : E → (−∞, +∞]` is convex, l.s.c. and `φ ≢ +∞`, then `φ** = φ`.
- Convexity here is real convexity: `E_R` is the only structure under which convexity makes sense.
- `φ**` means, as in Chapter 1 (p. 13, before Theorem 1.11), the restriction to `E`: `φ**(x) = sup_{f∈E*} {Re⟨f, x⟩ − φ*(f)}`.
- Quantification: for every `x ∈ E`.

**Chapter 1, Theorem 1.11 (p. 13).** Its setting is a real normed vector space (p. 1 of the chapter: "E is a normed vector space").

## Comparison

**The definitions used.**
- `complexConjugate φ f = ⨆ x, ((f x).re : EReal) − φ x`, on `StrongDual ℂ E`. This is Brezis's `φ*` exactly.
  - EReal arithmetic is sound here. When `φ x = ⊤`, the term is `⊥` and doesn't contribute to the supremum, as for `−∞` in the source. Under properness the conjugate never needs the convention `⊤ − ⊤`.
  - It is well defined, uses no choice, and its carrier is `StrongDual ℂ E → EReal`.
- `IsProper φ` is `(∀ x, φ x ≠ ⊥) ∧ ∃ x, φ x ≠ ⊤`. This is exactly "values in `(−∞, +∞]`" together with "`φ ≢ +∞`".

**Source against note.** The note:
- takes a complex normed space `E` and a proper `φ : E → [−∞, +∞]`, real-convex on its effective domain and l.s.c.;
- concludes `φ**(J x) = φ(x)` for every `x`.

`φ**(J x)` is `sup_{f ∈ E*} {Re(Jx)(f) − φ*(f)} = sup_f {Re f(x) − φ*(f)}`, which is Brezis's restricted `φ**(x)`. For a proper `φ`, real convexity on the effective domain, with `toReal` there, is equivalent to convexity of `φ` as an extended-real function: the epigraph is convex exactly when the domain is convex and the function is convex on it, and `ConvexOn` includes convexity of the domain. Completeness is dropped, and the note says so.

**Note against Lean.** The binders are:
- `φ : E → EReal`;
- `hφ : IsProper φ`;
- `hc : ConvexOn ℝ {x | φ x < ⊤} (fun x => (φ x).toReal)`, with the real structure from `NormedSpace ℂ E`;
- `hl : LowerSemicontinuous φ`;
- `x : E`.

The conclusion is `complexConjugate (complexConjugate φ) (inclusionInDoubleDual ℂ E x) = φ x`. This matches the note.

**Proof sketch of the generalization (for the `ruled` row).** Proceed as in Brezis's first method.
1. By `StrongDual.extendRCLike`, `g ↦ g_C` with `Re g_C = g` is a bijection from the real dual of `E_R` onto `E*` (Proposition 11.22). So `φ*(g_C) = φ_R*(g)`, and the complex `φ**` along `J` equals the real `φ_R**`.
2. The real Theorem 1.11 holds in any real normed space: the geometric Hahn–Banach theorem in `E_R × ℝ` needs no completeness.
3. Hence `φ** = φ`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E]`, `[NormedSpace ℂ E]` | ruled | plan.md section 14 (normed or Banach spaces as the argument requires). §11.4 concerns complex Banach spaces, completeness is dropped, and the sketch above shows it is unneeded. |
| `φ : E → EReal` | source | `φ : E → (−∞, +∞]`, with `⊥` excluded by `hφ`. |
| `hφ : IsProper φ` | source | Values in `(−∞, +∞]` and `φ ≢ +∞`. |
| `hc : ConvexOn ℝ {φ < ⊤} (toReal ∘ φ)` | source | "φ convex", as a real-convex extended function. It is equivalent, for proper `φ`, as argued above. |
| `hl : LowerSemicontinuous φ` | source | "l.s.c.", in the norm topology. |
| `x : E` | source | `φ**(x) = φ(x)` for all `x`. |

**Vacuity.** The hypotheses are satisfiable, for example by `φ ≡ 0`, or by `φ = ‖·‖`, or by indicators of closed convex sets. Properness rules out the degenerate `EReal` cases. There are no `fderiv`, integrals or division by zero.

**Constants and witnesses.** None.

**Readability.** Every hypothesis can be stated in standard mathematical language, and the note does so.

**Weak target.** No: it is the full Proposition 11.25.
