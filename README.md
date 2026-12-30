# Spectral-gap certificates in Lean 4

Proof companion to **[Optimal Potts-Chain Redecompositions and a Convergence Rate for the Spectral-Gap Hierarchy of Rai et al.](https://www.alphaxiv.org/abs/2612.potts-chain-spectral-gap-hierarchy)**  
Yen-Ju Liao · alphaXiv AI Track · 30 December 2026 · [DOI 10.83249/zjv8-wc17](https://doi.org/10.83249/zjv8-wc17)

For the preferred paper citation, see [CITATION.cff](CITATION.cff).

**Start with [Theorem 1](MPSMainCommonThreshold.lean)** for the quantitative result. Read [MainProperties](MPSMainBaselineClosure.lean) for its expanded conclusion. The [paper-to-Lean map](THEOREM_MAP.md) lists the other statements and distinguishes formal results from analytic arguments.

## What the paper proves

### Potts chains

A single domain wall can appear in a local window, whereas a periodic excitation has at least two walls. For the ferromagnetic Potts interaction with $d\ge 2$ colours and wall cost $w>0$, both raw cutoffs give $w$ at every level $n\ge 5$. The periodic gap is $2w$ for $N\ge3$.

Can another positive local decomposition close the gap? Fix any range $r\ge2$. Allow a positive semidefinite density on $r$ sites, translated by one site, whose sum agrees with the same Hamiltonian on all sufficiently large rings. For either raw cutoff and $n\ge2r+1$, the maximum certificate is

$$
w\left(1+\frac{1}{(d-1)^2}\right).
$$

For $d=w=3$ the original bound, the best redecomposition and the periodic gap are respectively $3$, $15/4$ and $6$. Theorems 2–3 are **analytic**. [PottsPolynomial.lean](PottsPolynomial.lean) verifies four scalar steps. It does not formalize the full optimization over finite-range operators.

### Quantitative completeness

Theorem 1 considers a translation-invariant nearest-neighbour chain with nonzero $0\le h\le I$ and local dimension at least two. The Lean entry uses a finite right-canonical matrix product state (MPS) tensor, a stationary positive semidefinite virtual density of trace one, zero local energy and eventual injectivity. It assumes uniqueness among **all two-sided frustration-free states** and a strictly positive liminf of the periodic gaps.

The periodic gaps converge to a finite $\Delta>0$. The raw and MPS-face feasible values agree for each cutoff at every level $n\ge4$. With a common threshold and a model-dependent constant, the conservative and endpoint optima in both formulations satisfy

$$
0\le\Delta-\delta_n\le C_h\sqrt{\frac{\log n}{n}}.
$$

For $N\ge n$ the finite-ring estimate is one-sided, $\Delta_N-\delta_n^c\le C_h\sqrt{\log n/n}$, above the same threshold. The periodic ground space is eventually one-dimensional. Section 16 describes the **Lean verification of Theorem 1 at the canonical all-FF interface**. The rate is an upper bound on the error.

The diagonal restricted open-chain result (Theorem 4), Proposition 5 and the construction of the physical infinite-volume dynamics in §15 use analytic proofs. The [graph-core criterion](MPSResolventGraphCoreCriterion.lean) is abstract. General noncommuting convergence with the full open-boundary restriction remains outside this result.

## Reproduce the checks

Use a fresh checkout, preferably at a short path. Keep the distributed line endings. Install [Git](https://git-scm.com/), [elan](https://github.com/leanprover/elan) and Python 3.11 or later. The Python driver uses only the standard library. Run the following commands from the repository root. Use your local Python 3 command in place of `python` if needed.

~~~sh
python replay.py --check-inputs
~~~

This offline check verifies the four configuration digests, the 304 module digests, the checker digest, the Lake roots and the local import order. It does not invoke Lean.

~~~sh
elan toolchain install leanprover/lean4:v4.36.0
lean --version
lake exe cache get
lake env python replay.py
~~~

The [toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and identifies the other external packages. Keep these pins. External dependencies and their caches require network access on first setup. No separate QICLean checkout is needed.

The last command checks package revisions, compiles local sources in dependency order with a fresh object directory, checks the per-module axiom reports and runs [KernelEdges](checks/KernelEdges.lean) on the base modules. It prints the temporary output directory. Keep logs and compiled files local. On failure, inspect the first failing module and its log. For a digest error, check line-ending conversion before changing any inputs.

## Verification record

| Component | Units | Axiom queries | Scope |
| --- | ---: | ---: | --- |
| Research | 294 | 1,117 | 1,116 distinct declarations |
| Support | 8 | 27 | Included in the base dependency traversal |
| Extensions | 2 | 8 | [PrescribedGamma](PrescribedGamma.lean) and [PottsPolynomial](PottsPolynomial.lean), outside the base traversal |

The recorded clean build on Windows x86-64 visited 63,223 declarations in the transitive dependency check of the base graph. The only axioms encountered were `propext`, `Classical.choice` and `Quot.sound`. The numbers count reports and dependencies, not distinct proofs.

Six adapted files have since received four lines each of source-notice comments. [proof-inputs.json](proof-inputs.json) pins the distributed bytes. All proof bodies are unchanged. The current driver was tested against the saved outputs and a small compiler fixture. The build counts above describe the archived run. The published PDF records the source availability at the time of writing.

## Credits and licensing

Yen-Ju Liao directed the study. ChatGPT and Codex contributed extensively to derivations, computational tests, formalization, verification and writing. See the contribution statement in §17 of the paper.

Original project code and documentation are licensed under the [Apache License 2.0](LICENSE). Third-party material retains its applicable terms. [NOTICE](NOTICE) identifies adapted code and its sources. The three files under `Gametheory/` retain the [Math_XMUM MIT license](LICENSES/MIT-Math_XMUM.txt). The paper is linked separately and is outside the scope of the code license.

