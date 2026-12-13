# Verification record — 13 December 2026

This record extends the [12 December record](verification-2026-12-12.md) with the finite local rigidity result. It does not claim that the entire manuscript is formally verified.

## Immutable evidence

- Author: Valentino Lanzarini; AI-assisted mathematical research and formalization.
- Preprint: https://doi.org/10.5281/zenodo.23163367
- [Verified commit 6760768a05f85f8a832cd13a3af29d1d5bf09fd1](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./commit/6760768a05f85f8a832cd13a3af29d1d5bf09fd1)
- [Lean source](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/6760768a05f85f8a832cd13a3af29d1d5bf09fd1/experiments/p86-final/P86_91_OriginalClosure.lean)
- [Pinned workflow](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/6760768a05f85f8a832cd13a3af29d1d5bf09fd1/.github/workflows/p86-final-lean-validation.yml)
- [Run 49129463028](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49129463028), job 151128887908, success, 18m 55s recorded in the run display.
- [Artifact 16682873983](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49129463028/artifacts/16682873983), 210553 bytes, expires 13 March 2027 per GitHub metadata.

| SHA-256 item | Digest |
|---|---|
| Output ZIP (GitHub-reported; independent recalculation pending) | bd2ffb1a754448a49fb162b2de4413fe35d94d228edd90f54b8fd9bbfecc9e08 |
| Final Lean source (CI log) | 1d22f04f56be2fac82e73b4557ab9001f3742524c8e0969e7dbbb34bba035196 |
| Final olean (CI log) | 39d531fb7d3e7a7ac9a920ae187babac7f53647161a7877d2b84f6ae0f629a73 |

The artifact was downloaded, but independent archive hashing could not be completed because the local execution environment returned ClientError. CI-produced hashes and the GitHub metadata digest are recorded as such.

## Final audit

The original job reports CLOSURE91_AUDIT_ACCEPTED 8. All eight public declarations below have exactly the reported dependencies propext, Classical.choice and Quot.sound.

| Declaration (namespace Lanzarini) | Result |
|---|---|
| p91_initial_four | accepted |
| p91_initial_six | accepted |
| p91_real_pair_transfer | accepted |
| p91_residual_transfer | accepted |
| p91_even_expansion | accepted |
| p91_eq6 | accepted |
| p91_eq7 | accepted |
| p86_theorem91_original | accepted |

The final theorem assumes a finite chain, initial site zero, r+3 < N and positive couplings through r+3. It proves both directions with no additional initial diagonal equality hypothesis. The deficit is the normalized residual on a punctured neighborhood of zero. The initial coefficients are derived for N at least four. The equivalence to the displayed physical quotient holds algebraically where the denominator is nonzero; an explicit formal eventual-nonzero bridge and the removable extension remain to be assembled. No claim is made for the full semi-infinite theory.

## Selected chronology

| Run | Result |
|---|---|
| [49005403555](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49005403555) | Initial rigidity candidate failed |
| [49013113671](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49013113671) | Terminal witness tactic failure |
| [49018072801](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49018072801) | Conditional induction, sufficiency and terminal witness accepted |
| [49071114046](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49071114046) | Cross-dimension locality candidate failed |
| [49078513477](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49078513477) | Six locality declarations accepted |
| [49082758029](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49082758029) | Initial coefficient evaluation timed out |
| [49086556089](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49086556089) | Polynomial projection and numerical reduction failures |
| [49129463028](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49129463028) | Original finite rigidity equivalence and coefficients accepted |

This is a selected chronology, not a complete provenance archive. The historical cumulative count is 180 audited entries (160 + 6 + 6 + 8); private helper lemmas and historical dependency replays are not added.

## Reproduction and limitations

Follow the pinned workflow, starting from the exact commit:

~~~sh
git clone https://github.com/vlanzarini80-source/lanzarini-krylov-lean..git lanzarini-krylov-lean
cd lanzarini-krylov-lean
git checkout --detach 6760768a05f85f8a832cd13a3af29d1d5bf09fd1
git rev-parse HEAD
sha256sum experiments/p86-final/P86_Final_Lean_Assembly_Evidenze.zip
~~~

Lean 4.24.0 compiler commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b; Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The workflow reconstructs the baseline, verifies the input archive, compiles dependencies and successive modules, then checks the final axiom list. A plain build on main does not reproduce this proof. The environment is not hermetic (ubuntu-latest and moving elan installer reference). Output artifact access is time limited; independent replay and specialist peer review remain separate tasks.

No mathematical source or workflow on main is changed by this documentation update. The DOI is unchanged. The semi-infinite extension and all-orders consequence remain open in the formalization.
