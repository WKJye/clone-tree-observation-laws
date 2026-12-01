# Identifiability, Information Loss, and Sampling Laws for Stopped Clone Trees

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24727195.svg)](https://doi.org/10.5281/zenodo.24727195)

## Abstract

We study what can be identified when a population is observed at the first attainment of a fixed size. For a multitype birth–death process with new clones founded at marked births, successful clocked histories identify the mutation channels and rates up to a common birth–death interchange when death-to-birth ratios coincide. At three cells the entire terminal balance distribution has a rational generating function. A neutral model and a model with unequal net growth rates can have exactly the same scalar law. We calculate information loss and attainable testing power for several observation schemes, including an exact similar test with unknown mutation probability. An ordered-tuple recursion computes the ancestry law of a uniform cell sample. For two cells a finite rational system gives exact conditional balance probabilities on every prescribed rational grid.

KJye Wang · **Preprint — Version 0.1** · [Paper PDF](manuscript/manuscript.pdf)

## Results and repository

| Sections | Material |
| --- | --- |
| §§1–2 | The stopping rule, labelled event observations, identifiability with and without times, and first-mutation-time inversion |
| §3 | Three-cell positive atoms, finite comparison of entire distributions and a neutral/selected equality in law |
| §§4–5 | Unknown mutation probability, exact similar tests, affinity bounds, missing information and a fully worked marked-clone experiment |
| §6 | Ordered cell samples, restricted clone trees, a polynomial approximation for fixed sample size and an exact two-cell resolvent |
| §7 | Reproducibility and scope |

The population model keeps live cells in ancestral clones. Cell samples retain their full rooted clone ancestry, including unary ancestors. Cohort conditioning differs between experiments and is specified in each result. The examples are mathematical models of measurement and sampling. See the [theorem map](verification/theorem_mapping.md), [scope and provenance](verification/provenance.md), [literature check](verification/literature.md) and [executed checks](verification/computational_report.md).

## Reproduction

The exact Python computations use the standard library. The independent interval implementation needs a C++17 compiler supporting 128-bit unsigned integers. From the repository root run

```sh
python3 -B computation/verify_histories.py
python3 -B computation/three_cell.py --verify
python3 -B computation/verify_tests.py
python3 -B computation/verify_pairs.py
python3 -B computation/exact_pairs.py --verify
python3 -B computation/sample_projection.py --verify
```

The outputs and the full commands for the 3-, 4-, 5-, 64- and 128-cell examples are in the [computational report](verification/computational_report.md). To regenerate the figure and its data use `python3 -B computation/figure_information.py` with Matplotlib installed. Compile the paper with `sh manuscript/build.sh` using Tectonic. With elan and the specified Lean toolchain installed, run `sh formalization/verify.sh` to build the project and audit its axioms. [Lean build and audit](verification/formal-audit.md)

## Citation

KJye Wang. *Identifiability, Information Loss, and Sampling Laws for Stopped Clone Trees*. Preprint, Version 0.1. [CITATION.cff](CITATION.cff)

## Archive and rights

GitHub maintains the report and its reproducible materials. Stable editions are archived on Zenodo. Cite the version DOI for the edition used. Substantive revisions use Zenodo’s new-version feature and receive a version DOI in the same series. The paper and research documentation use CC BY 4.0 and original software uses MIT. Third-party material retains its original terms. [Full rights notice](LICENSE) · [Citation metadata](CITATION.cff)

Wang, KJye (2026). *Identifiability, Information Loss, and Sampling Laws for Stopped Clone Trees* (Version 0.1). Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24727195) · [All versions](https://doi.org/10.5281/zenodo.24727194) · [Archived files](https://zenodo.org/records/24727195)

## Supplement on branching balance

*Information Gains and Five Finite-Population Mechanisms for Branching Balance* adds exact finite observation laws, component-wise information gains and matched-tree counterexamples. Its accompanying formal archive also supplies the three-cell pure-birth score law and variance. [Supplement paper and reproduction files](supplements/e06-07-information/) · [Supplement 1.0.0 release](https://github.com/WKJye/clone-tree-observation-laws/releases/tag/supplement-e06-07-v1.0.0)
