# Source and scope

The source is the committed `WKJye/broom-tree-proofs` snapshot `d351da7e89af23a164b573d0624170869d1a4b00`. This release takes its mathematical material from E06-7, E06-8 and E06-9, together with the directly used experimental model and detection results in E06. It can be read and recomputed independently of the source workspace.

| Source at that commit | Public use |
| --- | --- |
| `E06-7/README.md`, `E06-7/三细胞平衡度的等价类.md` | History equivalence, first-mutation times, clock information, exact three-cell scalar law and explicit confounding example |
| `E06-8/README.md` | Similarity with unknown mutation rate, affinity bounds, timed/untimed marked-parent information, read sampling and positive-death conditional power |
| `E06-9/README.md`, `E06-9/成对分布的无截断解.md`, `E06-9/任意采样数的递推.md` | Exact projected recursions, capped depth, reachable matrix resolvent, truncation, approximation and power bounds |
| `E06/观测零分布与检测极限.md`, model definition in `E06/README.md` | Kernel and cohort definitions, known-mutation test, Monte Carlo calibration and rare/late mutation bounds |
| `E06-7`, `E06-8`, `E06-9` programs | Public `computation/` uses the three original verification programs under distinct names. Imports were localized so the programs use the same directory. `E06-1/finite_types.py` and `E06/finite_law.py` supply the underlying type-count solver and independent full-tree enumeration. |
| `Lean/` | The local dependency closure and its file digests are listed in `formalization/sources.tsv`. Published code depends on the versions in `lake-manifest.json`. |

The exposition organizes the results by what is observed at stopping. Its different three-cell experiments retain their own ascertainment rules. The full-history laws condition on all successful histories. The exact similar test selects the distinct cohort with two initial births. Rare-mutation continuum models, general long-run clone evolution and fitted biological case studies are separate projects.

The original work used AI for proof exploration, mathematical derivations, formalization, programming and verification. The English paper, updated literature comparison, figure and renewed checks used AI assistance. KJye Wang is the sole listed author. The results have not undergone external human peer review.

## Public archive

GitHub first published this repository on 2026-12-01T18:13:44Z (UTC). The archived edition uses [commit dc9c0bd31d7932158989a1dcf2d95631efc3753a](https://github.com/WKJye/clone-tree-observation-laws/commit/dc9c0bd31d7932158989a1dcf2d95631efc3753a). Zenodo published the record on 2026-12-01T18:28:30.363427+00:00 (UTC). [Version DOI](https://doi.org/10.5281/zenodo.24727195) · [Concept DOI](https://doi.org/10.5281/zenodo.24727194)

| Public deposit file | SHA-256 | Bytes |
|---|---|---:|
| P06-v0.1.pdf | `cb3f99c1e0bb0c51a0a2599d90198eaa29b5e8264a2408b611b6ff404790bdae` | 157830 |
| RIGHTS.txt | `fbce3d374b31d4c9cdaf5f6bbb950ab5e9ea721c17512f7a293562306120edc7` | 2332 |
| SHA256SUMS.txt | `f41312a8df6d2b43a6e6a1790302a013c5d102b8b1d596bb51733f6d44bfb500` | 259 |
| clone-tree-observation-laws-v0.1.zip | `0e37133dac8a9075c23cace2239e91bb4a2120b191cdb4ad390d77a75acb87d6` | 331039 |

## Related research records

[Evolution up to the population hitting time](https://github.com/WKJye/clone-tree-evolution-limits/commit/7c190152c5d5c29af2567e82ceff0ef0abc7559a)

## E06-07 supplement 1.0.0

The supplement publishes the finite five-model comparison and matched-tree information results from committed research source `d351da7e89af23a164b573d0624170869d1a4b00`. A separate eight-module Lean project contains the three-cell entropy-score law for the pure-birth model. The release supplies a standalone PDF, a scoped ZIP and their SHA-256 manifest. [Evidence mapping](../supplements/e06-07-information/verification/evidence.md) · [Tagged release, files and public UTC timestamp](https://github.com/WKJye/clone-tree-observation-laws/releases/tag/supplement-e06-07-v1.0.0)
