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
