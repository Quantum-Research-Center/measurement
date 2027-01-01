# Quantum measurement

An interactive map of the **quantum measurement problem** and of **joint measurements of several observables**: what is settled, what is partly settled, and what is still open.

Two questions run through it:

1. Why does a measurement have one outcome?
2. How much can a single measurement reveal about several observables that do not commute?

They meet in the question of when a joint probability distribution exists for all the observables.

Live site: https://quantumresearch.center/measurement/

The repository is arranged like [quantumexperiments](https://github.com/Quantum-Research-Center/quantumexperiments).

## Branches

| Branch | What it covers |
| --- | --- |
| **The measurement problem** | The three measurement problems, the projection postulate, the preferred basis, definite outcomes, Wigner's friend, the reality of the quantum state |
| **Proposed answers** | Decoherence, many worlds, pilot waves, spontaneous and gravitational collapse, relational views and QBism, consistent histories, models of the apparatus |
| **Experimental tests** | Interference of large particles, massive superpositions, bounds on collapse, tests with observers, quantum jumps, macroscopic realism |
| **Theory of measurement** | Instruments, conservation laws, the cost of ideal measurements, the Zeno effect, weak and continuous measurement, measurement of quantum fields |
| **Joint measurability** | Criteria for two, three and many observables, patterns of compatibility, the most incompatible sets, links with steering, Bell nonlocality and contextuality, several copies |
| **Measuring several observables** | Error and disturbance, optimal trade-offs, estimation of several parameters, collective measurements, simultaneous monitoring, shadows and fermionic observables |

The [roadmap](roadmap.json) puts ten questions on joint measurements in order of work, from checks of recent claims to three observables, many observables and back to the measurement problem.

## Statuses

| Mark | Status | Meaning |
| --- | --- | --- |
| ● | Established | Proved, derived or demonstrated, with a source |
| ◐ | Partial | Settled in some cases only |
| ◌ | Conjectured | Stated as a conjecture, not proved in general |
| ○ | Open | Posed as an unresolved question |
| ◇ | Claimed | A proposal or recent result, not yet independently confirmed |
| ✕ | No-go | Shown impossible, or the naive statement is false |

## How far the content has been checked

- Titles, authors and references come from Crossref and arXiv records, apart from a few old works whose entries were completed by hand.
- Recent and technical sources were read at the level of their abstracts, not in full. An evidence line marked "(Abstract)" rests on the abstract.
- Summaries of older works are from general knowledge of the literature.
- No proofs were re-derived. Preprints from 2026 are marked as claimed or described as preprints.
- Research directions are suggestions. Check for recent work before starting on one.

## Layout

| Path | Contents |
| --- | --- |
| `index.html` | The two maps. The data line is written by `build_problems.py`; the rest is edited by hand |
| `claims.json` | The sources, and one claim or question per node with its status, limits and links |
| `trajectories.json` | For each node: overview, dated steps and outlook |
| `directions.json` | For each node: research directions |
| `roadmap.json` | The questions on joint measurements in order of work |
| `problems/` | One page per node, generated. Do not edit |
| `branches/` | `index.html` and `roadmap.html` are generated; pages of git branch X go in `branches/X/` |
| `project.json` | What this project says about itself on the center's research pages |
| `assets/` | Logo, icon and font |

## Building

Python 3 only, no dependencies:

```bash
python3 build_problems.py    # checks the data, then rebuilds problems/ and the data in index.html
python3 build_branches.py    # rebuilds branches/ (reads the branch list from origin)
```

Open `index.html` in a browser, or run `python3 -m http.server`.

## Adding a node

1. Add new sources to `papers` in `claims.json`.
2. Add the node to `claims` with a unique `id`, one of the branch keys `problem`, `answers`, `tests`, `theory`, `joint` or `several`, a status and at least one paper.
3. Add its entries to `trajectories.json` and `directions.json` under the same id.
4. Run `python3 build_problems.py` and commit the data with the generated files.

## Maths

Formulas and variables in the JSON files are TeX between `\\(` and `\\)` (the backslash is doubled in JSON), and MathJax sets them on every page. The build stops at a symbol outside TeX. The `label` of a node is words only, since the map draws it as SVG text.

## Licence

See [LICENSE](LICENSE).
