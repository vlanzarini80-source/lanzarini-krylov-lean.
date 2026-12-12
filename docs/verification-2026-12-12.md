# Verification record — 12 December 2026

This record documents the accepted finite-chain theorem. It does not claim that the full preprint is formally verified.

## Immutable inputs and evidence

- Source: [084d220044ee7595822965008f18527037d13d91](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./commit/084d220044ee7595822965008f18527037d13d91)
- Baseline: [e90f2e14246fa64bd39c6e9d7271f5ef65864958](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./commit/e90f2e14246fa64bd39c6e9d7271f5ef65864958)
- [Dedicated workflow at the certified commit](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/084d220044ee7595822965008f18527037d13d91/.github/workflows/p86-final-lean-validation.yml)
- [Final Lean source](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/084d220044ee7595822965008f18527037d13d91/experiments/p86-final/P86_Theorem81Original.lean)
- [Run 48984611496](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48984611496), job 150665097659, success
- [Artifact 16621981026](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48984611496/artifacts/16621981026), 191706 bytes; GitHub metadata records expiration 12 March 2027.

| SHA-256 item | Digest |
|---|---|
| Output ZIP (GitHub-reported; independent recalculation pending) | 623e57ca0d9a9075ed05e32be8d671ac1f86029a0aa0b0443733c185e1cc5ffc |
| Final Lean source (CI log) | 96ce203671c95d39ec3d32650b1daef877d41a7bcb96cba0bd93434cabd3fc82 |
| Final olean (CI log) | 28bf5dd4071262a47f9920fd866a62147961b00eb2dd680a704fc0ab3bc0b095 |
| Committed input ZIP (workflow verifies digest) | 2ef52149fec78336cdc2d2310e594170accca5c56e6a9636d491c548013aa7d4 |

## Final audit

The original job log reports ORIGINAL81_AUDIT_ACCEPTED 5. All five declarations have exactly the reported dependencies propext, Classical.choice and Quot.sound.

| Declaration (namespace Lanzarini) | Result |
|---|---|
| p86_original_omega | accepted |
| p86_original_prod_split | accepted |
| p86_original_coefficient | accepted |
| p86_theorem81_original | accepted |
| p86_theorem81_terminal | accepted |

The workflow checks actual module imports, compiles the final source, compares declared theorem names against printed axiom records, and rejects unexpected axioms, sorryAx and compilation errors. The accepted statement uses a punctured real neighborhood and physical residual normalization. It includes a finite boundary convention. The terminal coefficient identity alone is not a separate proof of every dynamical interpretation of Remark 8.2.

## Reproduction

Inspect the pinned workflow before executing any code. Clone the repository and check out the exact verified source:

~~~sh
git clone https://github.com/vlanzarini80-source/lanzarini-krylov-lean..git lanzarini-krylov-lean
cd lanzarini-krylov-lean
git checkout --detach 084d220044ee7595822965008f18527037d13d91
git rev-parse HEAD
sha256sum experiments/p86-final/P86_Final_Lean_Assembly_Evidenze.zip
~~~

Use Lean 4.24.0 (compiler commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The workflow is the authoritative recipe: it creates a detached baseline worktree, extracts and verifies FINAL_SHA256SUMS, applies four recorded proof-only patches, resolves dependencies and checks Mathlib revision, stages the assembly and compiles successive modules. A plain lake build on main does not reproduce this proof. The workflow downloads an elan installer from a moving upstream reference and uses ubuntu-latest; the environment is therefore not a fully hermetic snapshot. The dependency manifest is saved in CI evidence.

After downloading the output artifact, verify its archive hash against the recorded digest; extract and inspect its internal manifest, source files, dependency logs, and axiom audit JSON. Archive availability may require GitHub sign-in and is time limited. Independent replay by an external researcher is not yet documented.

## Selected research chronology

| Run | Milestone |
|---|---|
| [48103864651](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48103864651) | Finite critical wedge assembly |
| [48946938273](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48946938273) | Physical remainder and centered normalized deficit |
| [48951552731](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48951552731) | Gauge candidate failed at probability simplification |
| [48970204460](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48970204460) | Gauge and general diagonal assembly accepted |
| [48981733306](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48981733306) | Original coefficient candidate failed at product induction |
| [48984611496](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48984611496) | Corrected product induction and final original theorem accepted |

Historical runs and failed attempts remain in GitHub history. This is a selected index, not a complete provenance archive. The earlier documentation is preserved at [the previous main commit](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/c69c15e4aee992067391fd36b4e66669cf3207c7/README.md).

## Scope

The preprint is attributed to Valentino Lanzarini, with AI assistance disclosed. Lean acceptance does not establish priority, originality, peer review or the full semi-infinite theory. No mathematical source or workflow on main is changed by this documentation update.
