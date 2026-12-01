# Information Gains and Five Finite-Population Mechanisms for Branching Balance

KJye Wang. Supplement 1.0.0 to *Identifiability, Information Loss, and Sampling Laws for Stopped Clone Trees*. The December 2 date on the report uses Japan Standard Time. GitHub records the UTC publication time of the supplement on its release page. [Supplement PDF](supplement.pdf) · [Supplement release](https://github.com/WKJye/clone-tree-observation-laws/releases/tag/supplement-e06-07-v1.0.0) · [Original P06 edition on Zenodo](https://doi.org/10.5281/zenodo.24727195)

How much can the fraction of pair weight at true splits and the balance conditional on a split add to conventional tree statistics? On a fixed five-leaf tree, exact abundance assignments give matching unlabeled edge profiles and distinct rooted scores. For five explicitly specified eight-individual Moran processes, full observation at update 16 adds 0.07932 bits beyond six conventional statistics and 0.01039 bits after entropy balance is included. For four-individual draws the latter gain is exactly zero. The conditional balance is retained as a distinct missing category whenever no split is observed.

The preceding result concerns a fixed finite-observation experiment. See the companion reports for the founding-clone large-population limits and deterministic score theory. [P05](https://doi.org/10.5281/zenodo.24727101) · [P07](https://doi.org/10.5281/zenodo.24727272)

## Reproduction

Run the following from this supplement directory (or the root of its standalone ZIP). Python 3.10+ with the standard library is sufficient for all twelve certificate comparisons. The figure uses Matplotlib (verified with 3.11.2), and the manuscript uses Tectonic.

```sh
python3 -B reproduce.py
python3 -B make_tables.py
python3 -B computation/E06-07/plot_trajectories.py --output figures/trajectories.pdf
tectonic supplement.tex
```

To write a fresh set of numeric outputs in another directory, run `python3 -B reproduce.py --write /tmp/e06-07-results`. The figure enumerates integer updates 0 through 32 directly. Each table in the information and model comparison sections reads generated LaTeX rows. [Raw enumeration outputs](certificates) · [Evidence and source mapping](verification/evidence.md) · [Source fingerprints](verification/source-files.tsv)

The independent three-cell formal artifact includes the original eight-module local import closure and a pinned Lake package manifest. From `formalization/`, with elan and network access for dependencies, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks the two laws and four score-evaluation lemmas. A Lean build is unnecessary for the five-model numerical enumeration. [Axiom audit](verification/three-cell-axioms.txt)

## Citation and rights

Wang, KJye. *Information Gains and Five Finite-Population Mechanisms for Branching Balance*. Supplement 1.0.0, GitHub, 2026. Cite the supplemental release for the additions and the version DOI when citing the parent report. [Supplement release](https://github.com/WKJye/clone-tree-observation-laws/releases/tag/supplement-e06-07-v1.0.0) · [P06 Version DOI](https://doi.org/10.5281/zenodo.24727195)

Original paper, figures, tables, numerical certificates and research documentation are available under CC BY 4.0. Author-developed Python and Lean code and build scripts use the MIT license. Third-party materials retain their original licenses. AI assisted the original explorations, programming and English drafting and checks. Independent human specialist review has not been recorded. [Rights and MIT text](LICENSE)
