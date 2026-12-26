# Lean 4 sandbox: algebraic geometry, algebraic topology & category theory

This is my personal sandbox for learning **Lean 4** and **Mathlib**.

I'm a mathematician (MSc in Pure Mathematics, ULB 2026). My master's thesis was on
[étale fundamental groups](https://arxiv.org/abs/2606.23906). This repo is where I learn to
turn the mathematics I know on paper into proofs a machine can check.

> **Status:** learning in progress. Expect exercises, experiments and unfinished proofs,
> not a polished library.

## What's inside

| Path | Content |
|------|---------|
| `lean_training.lean` | First steps: tactics, basic structures, small lemmas |
| `AlgebGeom/` | Exercises around algebraic geometry using Mathlib's definitions (rings, schemes, …) |
| `AlgebTop/CoveringSpaces.lean` | The category of covering spaces of a space `X` and the fibre functor to `π₁(X, x)`-sets |
| `AlgebTop/GaloisCorrespondence.lean` | Galois correspondence, fully faithful part: on connected coverings the fibre functor is fully faithful |
| `AlgebTop/GaloisClassification.lean` | Theorem 1.2.19: quotients `Y/K`, intermediate coverings, the subgroup bijection, normal subgroups and `Deck(Z) ≃ G ⧸ H` |
| `AlgebTop/CoveringSpacesTest.lean` | Examples (the covering `ℝ → S¹`) to play with |
| `PR_mathlib/` | Some places where I tried making the repos better |


## Goals

- Get fluent with Lean 4 tactics and Mathlib's conventions
- Find my way around Mathlib's algebraic geometry, algebraic topology and category theory libraries
- Work towards formalising results related to fundamental groups
- Contribute back to Mathlib ([my pull requests](https://github.com/leanprover-community/mathlib4/pulls?q=author:hispagui))

## Running it

You need [Lean 4](https://lean-lang.org/) installed, with `elan` and `lake`.

```bash
git clone https://github.com/hispagui/Lean-topology-geometry.git
cd Lean-topology-geometry
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Contact

Loris De Vos · [lorisdevos.com](https://www.lorisdevos.com) 

I also follow the Lean community on [Zulip](https://leanprover.zulipchat.com/)
