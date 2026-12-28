---
type: "definition"
title: "The space-time rectangle"
summary: "Space-time points with time first, the closed and open rectangles over the unit interval, and the boundary."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.SpaceTime", "RankingMFPChallenge.closedRect", "RankingMFPChallenge.openRect", "RankingMFPChallenge.boundaryRect"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

A **space-time point** is a pair $z=(t,x)\in\mathbb{R}\times\mathbb{R}$, with time first. For $T\in\mathbb{R}$, define three sets:
- the **closed rectangle** $\bar\Omega:=[0,T]\times[0,1]$;
- the **open rectangle** $\Omega:=(0,T)\times(0,1)$;
- the **boundary** $\partial\Omega:=\bar\Omega\setminus\Omega$.

For $T>0$, $\bar\Omega$ is the closure of $\Omega$ and $\partial\Omega$ is its topological boundary, the four sides with their corners. For $T\le 0$ the names are only names: $\Omega$ is empty, while for $T=0$ the sets $\bar\Omega$ and $\partial\Omega$ are both $\{0\}\times[0,1]$.

A function on $\bar\Omega$ is a function on $\mathbb{R}\times\mathbb{R}$ of which only the values on $\bar\Omega$ are used.

## Why it matters

Every definition and theorem of the paper is on this rectangle.

## Fidelity

The paper sets $\Omega=(0,T)\times(0,1)$ (`main.tex`, l. 281). The Lean differs as follows.

- **Functions.** A function on $\bar\Omega$ is a total function on $\mathbb{R}\times\mathbb{R}$. No statement depends on its values outside $\bar\Omega$.
- **Boundary.** $\partial\Omega$ is defined as the closed rectangle without the open one. For $T>0$ this is the topological boundary.
- **$T$.** $T$ is any real number in the definitions, and the paper has $T>0$. For $T<0$ both rectangles are empty. For $T=0$ the open one is empty and the closed one is not, so the closed rectangle is not the closure of the open one. Every theorem assumes $T>0$.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.SpaceTime`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.SpaceTime : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
