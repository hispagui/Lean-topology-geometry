# Lean 4 sandbox: algebraic geometry, algebraic topology & category theory

This is my personal sandbox for learning **Lean 4** and **Mathlib**.

I'm a mathematician (MSc in Pure Mathematics, ULB 2026). My master's thesis was on [étale fundamental groups](https://arxiv.org/abs/2606.23906). 
This repo is where I learn to turn the mathematics I know on paper into proofs a machine can check.

> **Status:** learning in progress. Expect exercises, experiments and unfinished proofs, not a polished library. And I am using Claude AI (Opus 5.6) to help me.



## What's inside

| Path | Content |
|------|---------|
| `AlgebGeom/` | Exercises around algebraic geometry using Mathlib's definitions (rings, schemes, …) |
| `CoveringSpaces/` | The Galois classification of covering spaces in topology is formalised here |
| `PR_mathlib/` | The PRs I am working on for mathlib |


## Goals

- Get fluent with Lean 4 tactics and Mathlib's conventions.
- Find my way around Mathlib's `algebraic geometry`, `algebraic topology`, `groups`, `rings` and `category theory` libraries.
- Work towards formalising results related to fundamental groups
- Contribute back to Mathlib ([my pull requests](https://github.com/leanprover-community/mathlib4/pulls?q=author:hispagui))

## How to build

1. Install Lean with [these instructions](https://lean-lang.org/install/). This gives you `elan` and `lake`.
2. Download this repository and the prebuilt Mathlib, then build:

   ```bash
   git clone https://github.com/hispagui/Lean-topology-geometry.git
   cd Lean-topology-geometry
   lake exe cache get
   lake build
   ```

`lake exe cache get` downloads several gigabytes, and saves you from compiling Mathlib yourself.
The right version of Lean is installed automatically: it is fixed in `lean-toolchain`, and the version of Mathlib
in `lakefile.toml`. Warnings about `sorry` come from the exercises in `AlgebGeom/`.

## Contact

Loris De Vos · [lorisdevos.com](https://www.lorisdevos.com) 

I also follow the Lean community on [Zulip](https://leanprover.zulipchat.com/)

## License and citation

The code is released under the [Apache 2.0 licence](LICENSE), the same as Mathlib. The files in `PR_mathlib/` are
modified copies of Mathlib files, and their authors are named at the top of each file.
To cite this repository, use [`CITATION.cff`](CITATION.cff).
