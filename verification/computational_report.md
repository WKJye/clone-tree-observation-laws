# Executed checks

All checks below ran against this package on 2 December 2026. The Python programs use rational arithmetic for state counts, laws, information sums and exact finite tests. The C++ implementation propagates rounded integer lower bounds with an explicit residual. The figure converts exact information values to display coordinates.

| Command after `python3 -B computation/` | Observed result | Output |
| --- | --- | --- |
| `verify_histories.py` | 3,240 pairs of parameters at each of N=3 and N=4 met the claimed timed and ordered equivalence criteria. First-mutation inversion passed 32 finite generators. The swap example yielded distinct success probabilities 8/15 and 1/15. | [Histories](../certificates/histories.txt) |
| `three_cell.py --verify` | 21 comparisons to the finite whole-tree calculation, the neutral atom law and the heterogeneous example passed. | [Cycles](../certificates/cycles.txt) |
| `verify_tests.py` | 27 pure-birth designs, including path and endpoint information, two read limits and four rates, plus product tests, positive-death models and nuisance-conditioned tests passed. | [Tests](../certificates/tests.txt) |
| `birth_death.py` and `fork_test.py` | Positive-death readout power at eight populations was 0.428622748. Three-cell similar-test power was 0.108249750. | [Positive death](../certificates/positive.txt) · [Fork](../certificates/fork.txt) |
| `verify_pairs.py` | 12 two- and three-type cutoff laws matched explicit enumeration of pairs of cells on full trees. Two exact NP powers, two quantiles and two read thresholds passed. | [Pairs](../certificates/pairs.txt) |
| `exact_pairs.py --verify` | Three single-type positive-death laws matched the geometric-atom calculation and six two-type truncated bounds enclosed the exact rational results. | [Exact system](../certificates/exact.txt) |
| `exact_pairs.py --cells 3` and `exact_pairs.py --cells 5` | 52 and 336 reachable feature coordinates. At N=3 the independent hitting equations agreed at 1048115/1298441. Each grid value is reported as a rational number. | [Three cells](../certificates/exact3.txt) · [Five cells](../certificates/exact5.txt) |
| `sample_projection.py --verify` | 16 exact whole-tree comparisons passed for both the full ancestral-type and sampled-type-only tables, including m=0, m=3 and m=N. | [Projection tests](../certificates/sample.txt) |
| `sample_projection.py --cells 4 --sample 3 --steps 5 --sampled-types-only` | 1,268 terminal projection states were reached. The success probability equals 736009/1475469. The conditional zero-score interval is [0.712297394180, 0.925594365702] including omitted successful histories. | [Projection example](../certificates/projection.txt) |
| `observed_pairs.py --cells 64 --steps 240 --repeats 8` | Conditional residuals below 7.5 × 10⁻¹¹, optimal full-score power in [0.055591742499, 0.056014692509]. | [64-cell intervals](../certificates/pairs64.txt) |
| `observed_pairs.py --cells 128 --steps 430 --repeats 8` | Optimal binned power in [0.054165903182, 0.054165904933], full-score power in [0.054165903182, 0.054279136317]. | [128-cell intervals](../certificates/pairs128.txt) |
| `figure_information.py` (Matplotlib required) | Recomputed five designs at N=48 and generated the vector PDF. At k=47, m=12, D=40 the endpoint and read information are about 0.020824 and 0.00015706. | [Table](../certificates/information.csv) · [Figure](../manuscript/figures/information.pdf) |

Tectonic compiled the 11-page PDF. All pages were rendered and inspected. The final LaTeX and BibTeX logs contained no unresolved references, layout warnings or missing figures. The separate [Lean audit](formal-audit.md) records the toolchain, module count, theorem audit and allowable axioms.
