# Lanzarini Krylov–Jacobi

**Local Defect Hierarchies for Krylov Speed-Limit Saturation in General Real Jacobi Dynamics**

**Author:** Valentino Lanzarini · Independent Researcher  
**Research method:** AI-assisted mathematical research and Lean 4 formalization  
**Formal verification:** finite-chain Theorems 8.1 and 9.1, semi-infinite results and the all-orders corollary checked in Lean 4.24.0  
**Updated:** 16 December 2026

[Preprint DOI](https://doi.org/10.5281/zenodo.23163367) · [Verified source snapshot](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./tree/4e3a7ef600f7a3619345ba3b29da032b8aa77d51) · [GitHub Actions run](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49794734291) · [Verification job](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49794734291/job/153411111407)

## Verification update — 16 December 2026

[Commit 4e3a7ef600f7](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./commit/4e3a7ef600f7a3619345ba3b29da032b8aa77d51) on the research branch passed **53/53 workflow steps**. The P87.8zb audit verified **107 distinct declarations across 32 modules**. These comprise 74 previously checked declarations, six global gauge results and 27 new declarations. The logs report only propext, Classical.choice and Quot.sound. These counts include supporting lemmas and overlap with earlier work.

The [workflow artifact](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49794734291/artifacts/17000980733) matched the GitHub SHA-256 digest. All 847 entries in its file manifest were verified.

**Artifact SHA-256**  
`b16111e14aee01d4b8bf4fab50f4d10f50de3bc9fa5ef6ba967b7edf142a6a13`

### First change in the scalar channel

Consider two finite Jacobi matrices with the same off-diagonal entries and diagonals $a,c$ that agree at sites $0,\ldots,m-1$, where $1\le m<N$. For each matrix define $\psi(t)=e^{-itH}e_0$ and $Q(t)=-\operatorname{Re}\langle \mathcal{N}\psi(t),H\psi(t)\rangle$, where $\mathcal{N}e_j=je_j$. Write $B_m=\prod_{j=1}^m b_j$.

The Taylor coefficients of $Q_a$ and $Q_c$ agree below order $2m$. At order $2m$ their difference is

$$
\frac{Q_a^{(2m)}(0)-Q_c^{(2m)}(0)}{(2m)!}
=-\frac{(a_m-c_m)B_m^2}{2(2m-1)(m!)^2}.
$$

See the Lean proofs of [lower-order independence](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8za_PhysicalScalarCoefficients.lean), the [physical derivative identity](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8zb_Inner.lean) and the [coefficient formula](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8zb_Final.lean).

### Proposition 10.1 — endpoint clarification

The tail estimate in the manuscript source requires care at $n=s=0$. At $t=0$ the projection is the identity and the left side equals $1$, while the factor $n^{s+1}$ makes the right side zero. The [counterexample](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8za_ZeroTailBoundary.lean) and the [corrected estimate for all indices](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8zb_Tail.lean) are separate Lean results. Under the stated growth and positivity hypotheses, for $|t|\le R$ and $0<q_0=3CR<1$, the corrected bound is

$$
\left\|P_{\ge n}H^s e^{-itH}e_0\right\|
\le C_{s,q_0}\max(1,n)^{s+1}q_0^{n-s}.
$$

For $n\ge1$ the polynomial factor is unchanged. The exponent is an integer, including when $n<s$. This note leaves the archived preprint unchanged.

## Principal result: Theorem 8.1

The research studies the first local obstruction to short-time saturation of the Krylov dispersion bound for real Jacobi dynamics initialized at the basis vector $e_0$.

For a finite chain, write

$$
H e_n=b_{n+1}e_{n+1}+a_ne_n+b_ne_{n-1},\qquad b_0=0.
$$

Let $K$ and $V$ denote the expectation and variance of the coordinate number operator in the evolved state $\psi(t)=e^{-itH}e_0$. Where the denominator is nonzero, the normalized deficit is

$$
D(t)=1-\frac{K'(t)^2}{4b_1^2 V(t)}.
$$

For integer $r\geq0$, assume $b_1,\ldots,b_{r+2}>0$, $a_1=\cdots=a_{r+2}=a_0$, and $\Omega_l=0$ for $0\leq l<r$, where

$$
\Omega_l=b_{l+3}^2-3b_{l+2}^2+3b_{l+1}^2-b_l^2.
$$

The finite-chain result is the punctured short-time asymptotic formula

$$
D(t)=C_rt^{2r+6}+O(t^{2r+8}),\qquad
C_r=\frac{\prod_{j=2}^{r+2}b_j^2}{[(r+4)!]^2}
\left(4\Omega_r^2+b_{r+3}^2(a_{r+3}-a_0)^2\right).
$$

The two leading obstructions arise in distinct Gram coordinates. The terminal zero-edge case removes the diagonal contribution to the coefficient.

**Formal status:** the exact Lean statement [Lanzarini.p86_theorem81_original](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/084d220044ee7595822965008f18527037d13d91/experiments/p86-final/P86_Theorem81Original.lean) is accepted by the recorded Lean 4.24.0 workflow. It uses the actual physical residual divided by the variance factor, with a punctured neighborhood of zero and explicit finite-index and positivity hypotheses. The zero-time removable extension and a complete statement-by-statement manuscript correspondence audit remain separate tasks.

## Second principal result: Theorem 9.1 (finite local rigidity)

For a finite chain with $N>r+3$, $r\geq0$, initialized at site zero, assume $b_1,\ldots,b_{r+3}>0$. The certified statement is

$$
D_R(t)=O(t^{2r+8})
\quad\Longleftrightarrow\quad
\left(a_1=\cdots=a_{r+3}=a_0\right)
\ \land\
\left(\Omega_0=\cdots=\Omega_r=0\right),
$$

where the actual Lean definition is the normalized physical residual

$$
R(t)=b_1^2 V(t)-K'(t)^2/4,\qquad
D_R(t)=\frac{R(t)}{b_1^2 V(t)}.
$$

The asymptotics use the punctured neighborhood of zero. Where the denominator is nonzero, this expression equals the normalized deficit displayed above by algebra. The [physical bridge](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_FinitePhysicalBridge.lean) establishes the equality near zero on the punctured neighborhood. Assigning the removable value at zero is a separate question.

The proof establishes both necessity and sufficiency, without assuming the initial diagonal equalities. It derives the initial expansions (6) and (7) for arbitrary finite dimension $N\geq4$ with $b_1\ne0$:

$$
D_R(t)=\frac{(a_1-a_0)^2}{4}t^2+O(t^4),
$$

and, if $a_1=a_0$,

$$
D_R(t)=\frac{b_2^2(a_2-a_0)^2}{36}t^4+O(t^6).
$$

The calculation uses the physical matrix recurrence, locality of probability and moment derivatives between finite dimensions, and certified asymptotic normalization. The terminal-edge witness for Remark 9.2 is a four-site example with $a=(0,0,0,1)$ and $(b_1,b_2,b_3)=(1,1,0)$; it satisfies the order-eight bound despite the unequal terminal diagonal.

**Formal status:** [Lanzarini.p86_theorem91_original](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/6760768a05f85f8a832cd13a3af29d1d5bf09fd1/experiments/p86-final/P86_91_OriginalClosure.lean) and its seven publicly audited companion declarations were accepted in [run 49129463028](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49129463028). The final dependency audit reports only propext, Classical.choice and Quot.sound. See the [13 December verification record](docs/verification-2026-12-13.md).

## Verification evidence (Theorem 9.1)

| Item | Recorded value |
|---|---|
| Source commit | [6760768a05f85f8a832cd13a3af29d1d5bf09fd1](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./commit/6760768a05f85f8a832cd13a3af29d1d5bf09fd1) |
| Workflow run | [49129463028](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49129463028) |
| Job | [151128887908](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49129463028/job/151128887908) |
| Final axiom audit | 8/8 accepted |
| Toolchain | Lean 4.24.0 / Mathlib 4.24.0 |
| Artifact | [16682873983](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49129463028/artifacts/16682873983) |
| Archive SHA-256 | GitHub-reported; independent recalculation pending |

The 13 December record counted **180 cumulative audited theorem entries**, including auxiliary results, not 180 original discoveries. Private helper lemmas are not added to this historical count.

## Verification evidence (Theorem 8.1)

| Item | Recorded value |
|---|---|
| Source commit | [084d220044ee7595822965008f18527037d13d91](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./commit/084d220044ee7595822965008f18527037d13d91) |
| Development branch | [research/p86-final-lean-validation](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./tree/research/p86-final-lean-validation) |
| Workflow run | [48984611496](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48984611496) |
| Job | [150665097659](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48984611496/job/150665097659) |
| Final axiom audit | 5/5 accepted |
| Toolchain | Lean 4.24.0 / Mathlib 4.24.0 |
| Final declarations' dependencies | propext, Classical.choice, Quot.sound |
| Artifact | [16621981026](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/48984611496/artifacts/16621981026) |

The final audit contains the exact coefficient identity, the original finite theorem and terminal coefficient identity. No sorryAx was reported for these declarations. This earlier milestone accounted for 160 cumulative audited theorem entries.

## Repository organization

The default branch is the public project entry point and retains the earlier stable mathematical sources. The [verified P87.8zb development](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./tree/4e3a7ef600f7a3619345ba3b29da032b8aa77d51) is on the research branch. It has not been merged into the default branch. The dedicated workflow reconstructs the baseline, verifies and stages the committed input archive, compiles the modules, checks dependency and SHA-256 records, and audits the declarations.

For exact commands, hashes, limitations and a selected research chronology, see the [13 December verification record](docs/verification-2026-12-13.md) and [previous Theorem 8.1 record](docs/verification-2026-12-12.md). The [previous README](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/c69c15e4aee992067391fd36b4e66669cf3207c7/README.md) remains available as a historical record, not the current research status.

## Manuscript correspondence

| Manuscript result | Status |
|---|---|
| Proposition 3.1, initial diagonal obstructions | [Equation (6) for N ≥ 2, equation (7) for N ≥ 3 and the two-site terminal case](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8z_IntegratedResiduals.lean) |
| Theorem 8.1, finite local-defect hierarchy | Encoded punctured asymptotic accepted in CI |
| Remark 8.2, terminal edge | Coefficient identity accepted in CI |
| Theorem 9.1, finite local rigidity | Both directions accepted in punctured normalized residual formulation |
| Remark 9.2, terminal edge | Explicit four-site counterexample accepted in CI |
| Proposition 10.1, semi-infinite extension | [Integrated Lean statement](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8w_IntegratedProp101.lean) and corrected endpoint estimate above |
| Corollary 11.1, all-orders consequence | [Lean proofs under the stated growth and positivity hypotheses](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./blob/4e3a7ef600f7a3619345ba3b29da032b8aa77d51/experiments/p86-final/P87_8w_IntegratedCorollary.lean) |

Independent reproduction, specialist peer review and updated priority/literature assessment are not established by CI. The dispersion bound and exact-saturation quadratic family are prior work; the manuscript's narrower contribution concerns the explicit arbitrary-depth two-defect hierarchy. See Section 12 of the preprint.

## Citation and permissions

Valentino Lanzarini (2026), *Local Defect Hierarchies for Krylov Speed-Limit Saturation in General Real Jacobi Dynamics*, DOI: [10.5281/zenodo.23163367](https://doi.org/10.5281/zenodo.23163367). For formal verification, cite [4e3a7ef600f7](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./commit/4e3a7ef600f7a3619345ba3b29da032b8aa77d51) and [run 49794734291](https://github.com/vlanzarini80-source/lanzarini-krylov-lean./actions/runs/49794734291).

Copyright © 2026 Valentino Lanzarini. All rights reserved. Public access permits inspection and scientific discussion; no general open-source license is granted here. Third-party dependencies retain their respective licenses. Mathematical facts and ideas are distinct from copyright-protected expression.
