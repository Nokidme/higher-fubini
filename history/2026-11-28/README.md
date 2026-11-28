# Intrinsic homotopy cardinality and dependent-sum Fubini

**Private local archival-documentation refresh · 28 November 2026 · Prepared, not uploaded, pushed, published, or submitted**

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

This package is prepared for association with the private repository <https://github.com/Nokidme/higher-fubini> and the new unpublished Zenodo draft <https://zenodo.org/uploads/24619560>. Its reserved DOI `10.5281/zenodo.24619560` is not registered or publicly available. The supplied draft settings are Software and Restricted files; creators and licenses remain unset. No upload or Git push of this package has been performed by this preparation. See `LICENSE-STATUS.md`.

The 28 November refresh changes only archival documentation and package-level provenance. All 159 local Agda files (23 new and 136 earlier), all Cubical files, `SOURCE-SHA256.json`, `REPLAY.py`, the source map, reference checks, and every original verification file remain byte-identical. Agda was not rerun. The original manuscript, bibliography, changed package documentation, and complete file manifest are retained in `history/2026-11-27/` as historical snapshots. `DOCUMENTATION-REFRESH.json` records the exact document-hash transition and the Appendix A.3-only manuscript boundary; `FILE-SHA256.json` is freshly computed for this entire package, including history, excluding only itself.

Old DOI `10.5281/zenodo.24138859` in historical documents or verification evidence describes the earlier archival state. Draft `24138859` is inaccessible from the current account; no deletion or current-payload claim is made. Reproduction evidence is unchanged, and does not establish current upload or publication status.

Cubical’s license and notices are preserved. No account receipts, login data, compiler binary, Git checkout metadata, generated interfaces, caches, or primary publication PDFs are bundled. The root `.gitignore` excludes such generated/private material from later repository work. The original 27 November ZIP remains separately in the workspace and is not nested in this package.
