# Evidence and source concordance

The committed research source is WKJye/broom-tree-proofs at d351da7e89af23a164b573d0624170869d1a4b00. The source commit is provenance for the research. GitHub's release timestamp documents when this supplement was made public. The associated P06 paper is separately archived under [10.5281/zenodo.24727195](https://doi.org/10.5281/zenodo.24727195).

| Report location and result | Original written source | Verification and status |
|---|---|---|
| §1 anchored weights, factorization, boundary conventions | E07-2/README.md and E06-07/指标的额外信息.md | The normalization and factorization are derived in the report and checked by the scorer on all enumerated compositions. P07 owns the underlying deterministic construction. |
| §2 Prop. 2.1, matched five-leaf profiles and distinct scores | E06-07/指标的额外信息.md, fixed topology examples | Written proof and exact rational verification in metric-examples.txt. |
| §2 Prop. 2.2, root, equal products, scale and shape; invisibility of lineage replacement and later splits | E06-07/指标的额外信息.md; E06-07/共存与谱系更替.md | Explicit rational illustrations in metric-examples.txt. Path equivalence and logistic specialization follow by the argument in the report. |
| §3 Prop. 3.1, five kernels, identical pre-switch paths, restoring drifts and eventual absorption | E06-07/模型与分布.md | Written arguments. In the coexistence and radiation mechanisms finite sampling and drift persist. The figure records transient laws. |
| §§4–5, two-time and sampled finite laws, MAP classification, log-loss gains, exact-grid and rounded-grid effects | E06-07/模型与分布.md; E06-07/指标的额外信息.md | Complete finite enumeration using mechanisms.py. The model and sampling probabilities are rational with integer common-denominator propagation. Numerical bit values use floating-point logarithms. Population state recursion and samples check row masses. |
| §5, exact zero incremental information at four individuals | E06-07/模型与分布.md | partitions-m4.txt and partitions-m8.txt exhaust all 70 and 495 possible observed count vectors. This tests exact features, including prime-exponent vectors for entropy. |
| Three-cell pure-birth score law and variance | E06/README.md, E06/观测零分布与检测极限.md; Lean/ExtensionCloneSmall.lean | Complete original Lean proofs for four score lemmas and the two payoff/variance identities. For real p the identities are algebraic. Their probability interpretation requires 0 ≤ p ≤ 1. The pure-birth finite-law formalization supplements P05's general zero-atom treatment; the special law gives the entire distribution at three cells. |
| Two-leaf Wright–Fisher stationary law, rare-mutation scalings and fixed-neutral-marking limit | E06-07/共存与谱系更替.md, E06-07/罕见突变的首达分布.md, E06-07/固定突变概率的中性极限.md | Already archived in P05. See [P05 Version 0.1](https://doi.org/10.5281/zenodo.24727101). |

## Numerical checks

The twelve text files in certificates/ were regenerated using the included original programs. Each named experiment and CLI argument can be inspected directly in reproduce.py. The source checks condition on no selected outcomes. The report uses the mean of C conditional on an observed split and also reports the mass of undefined C.

| Output stems | What was recomputed |
|---|---|
| metric-examples, neutral-atoms | Matched profiles and exact fractions, root ambiguity and boundary cases; complete eight-atom one-step neutral sampled law. |
| five-models, census-tv | Five model laws for t = 0, 4, 8, 16, 32, at m = 4 and 8; all ten pairs of full-census laws at t = 16. |
| panel | Two nondestructive four-individual draws of one evolving population at updates 8 and 16. |
| partitions-m4, partitions-m8 | The whole count grids, including vectors outside a particular time-specific reachable support. |
| grid-m4, grid-m8 | Common half-up rounding of measured real-valued features at 0.01 and 0.05. |
| strength-0, strength-1, strength-6 | Strength sensitivity at update 32. The main census contains strength 3. |

The trajectories figure computes five full-census distributions at each of 33 successive integer times. The empirical question of model identification from observational data has no validation dataset in this experiment. No part of the five-model recursion or its information-gain analysis is presented as Lean-certified.

## Formal check

A new local Lake build of all eight archived source modules completed with the locked Lean 4.19.0/mathlib environment. The axiom audit reports propext, Classical.choice, and Quot.sound for each of the six declarations in Research.Evolution.Shape: tip_zero, single_zero, double_zero, sister_score, three_cell_law and three_cell_variance. Source fingerprints in source-files.tsv identify the included modules byte for byte. See [audit output](three-cell-axioms.txt).

## Literature comparison

The source's November 27 scoped literature comparison distinguished descriptor-based simulation classification from the particular rooted score and probability experiments reported here. A December 2 targeted public-record check revisited Manojlović's Chapter 3, Verity's Chapter 5, and public records for the original tree-balance authors and Scott Schubr. Schubr's equal-leaf broom and uniform binary-tree Jensen-gap records concern entropy balance, while Verity had already compared combined balance and diversity measures in simulated mechanism classifications. The citations in this supplement make no general priority claim for classifying mechanisms with tree statistics. [Manojlović thesis](https://openaccess.city.ac.uk/id/eprint/33094/) · [Verity thesis](https://openaccess.city.ac.uk/id/eprint/37211/) · [Broom result](https://research.luminaryoddities.org/all-research?edition=1&paper=brooms-uniquely-minimize-universal-tree-balance-index-equally-weighted-leaves) · [Jensen gap](https://research.luminaryoddities.org/all-research?edition=1&paper=the-sharp-jensen-gap-for-the-universal-balance-index-of-uniform-binary-trees)
