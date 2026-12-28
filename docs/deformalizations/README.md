# Deformalizations

A **deformalization** is a proof for a human reader written from a checked Lean proof. It follows the Lean proof's own steps: the same lemmas, in the same order, with the same intermediate facts. It is the reverse of formalizing a paper proof, and it is useful where the Lean proof is the only complete proof there is, as for a result the source proved by computer algebra.

It is a reading of the Lean, not a proof in its own right. Nothing in it is checked by machine, and where it and the Lean file disagree, the Lean file is right.

## Layout

One folder per paper or library chapter, named as in `lean/`, `vault/` and `examples/`:

```
docs/deformalizations/<Slug or Library/Chapter>/<Module>.tex
```

The file is named after the Lean module it reads.

## What each one contains

- **The source, pinned.** The Lean module and the commit it was read at, on the first page.
- **A named statement for every Lean declaration that carries mathematics,** with the declaration's name beside it, private helpers included.
- **Proofs that follow the Lean.** Each step of the Lean proof appears, in order. Where Lean closes a goal with an arithmetic tactic (`ring`, `linarith`, `nlinarith`, `field_simp`), the computation behind it is written out, or the identity is displayed and said to be checked by expansion.
- **Mathematical notation,** not Lean syntax, with a short dictionary where names differ.
- **A table at the end** matching statements to declarations.
- **Who wrote it and whether it was reviewed.**

A deformalization doesn't add mathematics the Lean lacks, and doesn't skip a step because it is easy. A remark on what the Lean could have done differently belongs in a remark, marked as such.

## Building

```bash
cd docs/deformalizations/GomesPimentelSanchezMorgado2015 && latexmk -pdf ParameterLemma.tex
```

The PDF and the auxiliary files are build products and aren't committed.

## List

| File | Lean module | Read at | Reviewed |
|---|---|---|---|
| `GomesPimentelSanchezMorgado2015/ParameterLemma.tex` | `Papers.GomesPimentelSanchezMorgado2015.ParameterLemma` | `4100bb73` | no |
| `GomesPimentelSanchezMorgado2016/ParameterLemma.tex` | `Papers.GomesPimentelSanchezMorgado2016.ParameterLemma` | `1127a06d` | no |
