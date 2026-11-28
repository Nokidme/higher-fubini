# Intrinsic homotopy cardinality and dependent-sum Fubini

**Private local general-dimensional review package · 27 November 2026 · Not uploaded, published, or submitted**

`manuscript.md` presents the theorem for every n ≥ 1: a π-finite n-type base, π-finite (n−1)-type fibers, and a dependent total in one universe. Disconnected and empty bases and empty fibers are allowed. `src/GeneralFubini.agda` constructs total finiteness and proves the intrinsic rational component-weighted formula by terminating structural induction. Its second exported endpoint proves the equation for any supplied total-finiteness witness.

`references.bib` contains the matching bibliography. `SOURCE-MAP.md` explains the proof roles and selected older roots; `SOURCE-SHA256.json` hashes every packaged Agda source. `FILE-SHA256.json` hashes all package files except that manifest itself. `verification/` retains development evidence, source/cache-isolated replay commands, full logs, source hashes, and actual exit results. Final acceptance and byte-preservation claims are summarized in `verification/final-verification.json`.

## Replay

Install Agda **2.6.4.3** independently. This package supplies the exact Cubical **0.7** source snapshot, commit `d69d74c8da03c70325718f96d578d51b622e1dbf`, but does not supply an architecture-specific compiler binary. With Python 3 available, run from the extracted package:

```sh
python3 REPLAY.py --agda /absolute/path/to/agda
```

The helper checks the compiler version and source hashes, copies inputs to a fresh directory under `replay-runs/`, copies no interfaces, isolates HOME, disables external library resolution, and invokes Agda with `--cubical --safe --no-libraries --ignore-interfaces`. Default roots are `GeneralFubini`, `GenericLowDimensional`, `GenericChecks`, and `ColdMixedReproduction`, including the fifteen selected earlier theorem/support/regression roots through the last umbrella. It records the compiler binary hash, exact command, complete log, exit status, and elapsed time. It prints progress every 30 seconds and defaults to a 900-second bound; slower computers may set `--limit 1800`. Neither bound is a mathematical claim.

A smaller selection is possible, for example:

```sh
python3 REPLAY.py --agda /absolute/path/to/agda --roots GenericChecks
```

For a direct check, first copy the sources and library into a disposable directory to preserve the extracted package, then run there:

```sh
agda --cubical --safe --no-libraries --ignore-interfaces \
  -i src -i cubical src/GeneralFubini.agda
```

We pin Agda 2.6.4.3 and Cubical 0.7 to preserve the verified dependency interfaces and witness-specific computation results; compatibility with newer releases has not been tested.

## Interpretation and archival status

The recursive invariant is proved to agree with the earlier groupoid and 2-type invariants. Dimensional raising preserves mass; finite sets retain ordinary cardinality at every dimension. The general numerical regressions cover heterogeneous Boolean mass three and empty-base mass zero at every stage, including explicit T(3) instances. These discrete higher-index instances are not examples with nontrivial third homotopy. Older direct-reflexivity examples remain witness-specific to the older definitions.

The theorem proves finite numerical integration in stages under the stated hypotheses. It does not formalize gauge field spaces, a TQFT, or a complete boundary-gluing construction. The appendix distinguishes the recursive invariant from an independently exported general product-of-homotopy-group-orders theorem.

Reserved DOI `10.5281/zenodo.24138859` belongs to the existing private, unpublished Zenodo draft, whose older payload is unchanged. This package has not been uploaded there. Creator credits and licenses for the new source and documentation remain unset; see `LICENSE-STATUS.md`. Cubical’s license and notices are preserved. No account receipts, login data, compiler binary, Git checkout metadata, generated interfaces, or primary publication PDFs are bundled.
