# Staleness-Safe Caching for DMN Decision Tables

Code, machine-checked proofs, data and results for the paper *When Does Stale Data Change a Decision? Staleness-Safe Caching for DMN Decision Tables*.

A cached value may be out of date. Whether this matters depends on the decision table that uses it. If a table approves from a score of 700, a cached score of 640 whose true value is 655 is harmless, and a cached 695 whose true value is 705 is not. This repository answers three questions for a DMN table, given for each cached input the set of values that it may have now:

1. **Is the outcome certain?** Then the cached data can be used without a read.
2. **If not, which inputs must be read?** Among sets of inputs fixed in advance, there is a unique smallest one that always settles the outcome.
3. **How long does an outcome stay valid?** This gives a lifetime for each decision instead of a fixed expiry time.

## Contents

| Path | Content |
|---|---|
| [supplement.pdf](supplement.pdf) | Protocol traces, data preparation, all settings, proof statements. Start here for details |
| [experiments/](experiments) | Python code, input data and stored results |
| [experiments/tables/](experiments/tables) | The capital and air quality tables as DMN files |
| [experiments/results/](experiments/results) | Stored results behind the numbers of the paper, as JSON, NPZ and logs |
| [lean/](lean) | Proofs in Lean 4, see [lean/README.md](lean/README.md) |
| [src/](src) | LaTeX source of the supplement and its generated tables |

## Quick start

Tested with Python 3.14, numpy 2.4, lxml 6.1 and matplotlib 3.11. No DMN engine is needed.

```
pip install numpy lxml matplotlib
cd experiments
python test_core.py
```

A small table that approves from a score of 700 and a debt ratio of at most 30:

```python
from core import Numeric, Rule, Table, compile_table

INF = float("inf")
score, debt = Numeric([700]), Numeric([30])
approve = Rule((score.interval(700, INF), debt.interval(-INF, 30)), "approve")
table = Table(["score", "debt"], [score, debt], [approve], hit="U", default="decline")
c = compile_table(table)

# the score may be 640 to 660 now, the debt ratio is unknown
box = (score.interval(640, 660), debt.full)
print(c.is_safe(box))       # True: declined in any case, nothing to read

# the score may be 690 to 710 now, the debt ratio is 20 to 25
box = (score.interval(690, 710), debt.interval(20, 25))
print(c.is_safe(box))       # False
print(c.essential(box))     # {0}: only the score has to be read
```

## Reproducing the paper

Run all commands in `experiments/`. The scripts write to `results/` and replace the stored files.

### Tests

| Command | What it checks |
|---|---|
| `python test_core.py` | Safety, smallest set to read and lifetimes against exhaustive enumeration |
| `python unique_direct.py` | The polynomial algorithm for tables with hit policy Unique |
| `python drg.py` | Graphs of connected tables |
| `python test_semantics.py [folder with DMN files]` | DMN reader against a second evaluator |
| `python test_lending.py` | Lending model against a direct transcription |
| `python test_protocol.py` | Pull and push protocol: traces, versions, all short histories of two inputs, reads that take time, late answers, delays, messages that overtake each other |
| `python test_replay.py` | One expiry time and a vector of equal expiry times are the same policy |
| `python test_tck.py <clone of dmn-tck/tck>` | Expected results of the DMN compatibility kit, commit `83608b1`. The clone is not included |

### Experiments

| Paper | Command | Result |
|---|---|---|
| Sect. 7.1, public tables | `python corpus.py [folder with the repositories]` | Without a folder, the summary is computed again from the stored rows |
| Sect. 7.2, lending model | `python lending.py data/lending1.dmn` | `lending.json` |
| Sect. 7.3, histories | `python replay.py` | All policies on both histories and on the later bank data |
| | `python replay.py fdic08neg fdic08all` | Sensitivity to rows with ratios of zero or below |
| | `python tuned_ttl.py` | Expiry times tuned in the learning period |
| | `python select_setting.py` | Settings chosen in the learning period only |
| | `python compare.py` | Paired comparison with bootstrap intervals |
| | `python prospective.py` | Mixtures fixed before the test period |
| | `python widening.py` | Effect of extending the learned envelopes |
| Sect. 7.4, running time | `python scale.py` | Depends on the machine |
| Fig. 2, supplement tables | `python report.py` | Written to `src/` |

Run the commands for Sect. 7.3 in this order, because later ones read the files of earlier ones. `report.py` works on the stored results, so it can be run on its own. To rebuild Tables S7 and S8 from the stored counts for each bank and station (`results/raw_*.npz`), run `compare.py`, `prospective.py` and `report.py`. Ratios are infinite in bootstrap samples without an error of our method, so `compare.py` also gives absolute differences. Random seeds are fixed in the scripts and listed in Sect. S13 of the supplement.

### Proofs

All numbered statements of the paper are proved in Lean 4.37.1 with Mathlib v4.37.1. With [elan](https://github.com/leanprover/elan) installed, on Linux:

```
cd lean
bash check.sh
```

The script builds the project from scratch, prints the axioms of each statement, replays every module in the kernel and confirms that a file with a gap or an extra axiom is rejected. The first run downloads Mathlib. The largest module needs about 24 GB of memory in the kernel replay. The logs of our last run are in [lean/logs/](lean/logs).

## Main result

Two replayed histories, reads and wrong decisions per decision request. The two TTL rows have the same expected number of reads as the pull row.

| Policy | Banks: reads | wrong (%) | Air quality: reads | wrong (%) |
|---|---:|---:|---:|---:|
| Always read | 3.00 | 0 | 6.00 | 0 |
| One expiry time | 1.26 | 1.37 | 1.02 | 13.1 |
| Expiry time tuned for each input | 1.26 | 0.63 | 1.02 | 3.86 |
| Pull, essential inputs only (α = 0.02) | 1.26 | 0.031 | 1.02 | 0.27 |

Three limits matter when reading this table:

- The value histories are real, but the requests and the staleness are simulated.
- The guarantee depends on the assumed drift. About 2 % of the stale values lay outside an envelope learned from past data.
- For the bank table, a simpler rule based on column thresholds is almost as good.

## What the code supports

- Hit policies Unique, Any, First, Priority, Rule order, Output order and Collect, with rule gaps and default outputs.
- Input tests with literals, comparisons, ranges, lists and negation. Tables with FEEL expressions in cells are rejected.
- The protocol is executable and tested, but it is not a production cache and was not run in a process engine.

## Data sources

| Data | Source | Terms |
|---|---|---|
| `data/fdic_2008_2011`, `data/fdic_2024_2026` | FDIC BankFind Suite API | Public domain |
| `data/beijing.zip` | Beijing Multi-Site Air-Quality Data, UCI Machine Learning Repository | CC BY 4.0 |
| `data/lending1.dmn` | DMN Technology Compatibility Kit, [dmn-tck/tck](https://github.com/dmn-tck/tck), commit `83608b1` | Licence of that project |

The capital categories are computed from published thresholds and are not the official status of any bank. The public DMN tables of Sect. 7.1 are not included, because their licences differ. The supplement lists the 11 repositories with their commits.

## Licence

The code, the Lean proofs, the DMN files in `experiments/tables/` and the stored results are released under the [MIT License](LICENSE). The input data in `experiments/data/` keep the terms listed above. The supplement (`supplement.pdf` and `src/`) belongs to the paper and is not covered by the MIT License.
