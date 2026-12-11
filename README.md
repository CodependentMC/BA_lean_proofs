# Co-dependent microbial consortia: Lean formalization

Lean formalization accompanying the brief announcement *On the linearity of the needs of
co-dependent microbial consortia*. Every result of the announcement is formalized:
the model, Lemma 1, Theorem 2, and Examples 3 to 5.

Start with the [paper guide](CoCulture/Paper/README.md). It links each result to a Lean
file that quotes the paper statement and gives the full Lean statement and proof.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), Git, and Python 3.11 or later. Then
run, from this directory:

```sh
lake exe cache get
python3 verification/verify.py fast
```

The repository pins the Lean and Mathlib versions (`lean-toolchain`, `lake-manifest.json`).
The script checks the paper guide and badges, builds the library and tests with
warnings as errors, audits the axioms of all endpoints, and runs the script tests. The
only allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The sources
contain no `sorry`, `admit`, or axiom declarations; `scripts/check_library.py` checks this.

## Layout

| Directory | Contents |
| --- | --- |
| [`CoCulture/Library`](CoCulture/Library) | Mass-action networks, networks whose reactions belong to single strains, state classes, linearity in the strains, the rescaling weights, the lower bound, and relabeling of species. |
| [`CoCulture/Models`](CoCulture/Models) | MINs as mass-action networks (`MINPS`, which the paper calls MIN), their single-phenotype special case (`MIN`) and its identification with a `MINPS`, and the examples. |
| [`CoCulture/Paper`](CoCulture/Paper) | One entry file per result of the announcement, with the [guide](CoCulture/Paper/README.md) and [proof locations](CoCulture/Paper/PROOFS.md). |
| [`CoCulture/Boolean`](CoCulture/Boolean) | The Boolean abstraction of the long version, on the same models. |
| [`CoCulture/Tests`](CoCulture/Tests) | Axiom audits and regression checks. |
| [`scripts`](scripts), [`verification`](verification) | Layering, hygiene, axiom, and link checks, and the verification entry point. |

Modules use the Lean module system. A module imports Mathlib and modules of its own or
a lower layer: Library, then Models, then Boolean and Paper, then Tests. Paper entries
do not depend on the Boolean development.
