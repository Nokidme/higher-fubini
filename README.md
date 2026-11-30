# Intrinsic homotopy cardinality and dependent-sum Fubini

**Version 2026-11-30 · MIT License · Zenodo DOI [10.5281/zenodo.24619560](https://doi.org/10.5281/zenodo.24619560) · Nikodem Witkowski, ORCID [0009-0008-8241-7059](https://orcid.org/0009-0008-8241-7059)**

`manuscript.md` presents the theorem for every n ≥ 1: a π-finite n-type base, π-finite (n−1)-type fibers, and a dependent total in one universe. Disconnected and empty bases and empty fibers are allowed. `src/GeneralFubini.agda` constructs total finiteness and proves the intrinsic rational component-weighted formula by terminating structural induction. Its second exported endpoint proves the equation for any supplied total-finiteness witness. `src/GenericBoundedFubini.agda` proves the bounded-level corollary: for a π-finite m-type base (m ≥ 1) and π-finite k-type fibers, the same formula holds at any common level n with m ≼ n and k ≼ n, with fiber masses and component weights computed at their original levels.

`paper/` holds the LMCS/arXiv LaTeX source generated from `manuscript.md` (`paper/tools/build.sh`, which needs pandoc and a TeX Live with cm-super) and the generated `paper/latex/` files, including `main.bbl`. `references.bib` contains the matching bibliography. `SOURCE-MAP.md` explains the proof roles and selected older roots; `SOURCE-SHA256.json` hashes every packaged Agda source. `FILE-SHA256.json` hashes all package files except that manifest itself. `verification/` retains development evidence, source/cache-isolated replay commands, full logs, source hashes, and actual exit results.

## Replay

Install Agda **2.6.4.3** independently. This package supplies the exact Cubical **0.7** source snapshot, commit `d69d74c8da03c70325718f96d578d51b622e1dbf`, but does not supply an architecture-specific compiler binary. With Python 3 available, run from the extracted package:

```sh
python3 REPLAY.py --agda /absolute/path/to/agda
```

The helper checks the compiler version and source hashes, copies inputs to a fresh directory under `replay-runs/`, copies no interfaces, isolates HOME, disables external library resolution, and invokes Agda with `--cubical --safe --no-libraries --ignore-interfaces`. Default roots are `GeneralFubini`, `GenericLowDimensional`, `GenericChecks`, `ColdMixedReproduction` and `GenericBoundedFubini`, including the fifteen selected earlier theorem/support/regression roots through `ColdMixedReproduction`. It records the compiler binary hash, exact command, complete log, exit status, and elapsed time. It prints progress every 30 seconds and defaults to a 900-second bound; slower computers may set `--limit 1800` or more. Neither bound is a mathematical claim.

Checking all five default roots in one Agda process needs more than 1.6 GB of heap. On a machine limited to 2 GB of memory, a replay of all default roots with the heap capped at 1.6 GB (`GHCRTS=-M1600m`, which `REPLAY.py` passes through) stopped with "Heap exhausted" after 338 modules; the record is in `verification/development/replay-all-roots-heap-1600m/`. On such machines, replay the roots separately with `--roots`.

A smaller selection is possible, for example:

```sh
python3 REPLAY.py --agda /absolute/path/to/agda --roots GenericBoundedFubini
```

For a direct check, first copy the sources and library into a disposable directory to preserve the extracted package, then run there:

```sh
agda --cubical --safe --no-libraries --ignore-interfaces \
  -i src -i cubical src/GeneralFubini.agda
```

We pin Agda 2.6.4.3 and Cubical 0.7 to preserve the verified dependency interfaces and witness-specific computation results; compatibility with newer releases has not been tested.

## Interpretation and archival status

The recursive invariant is proved to agree with the earlier groupoid and 2-type invariants. Dimensional raising preserves mass and each component weight; finite sets retain ordinary cardinality at every dimension. The general numerical regressions cover heterogeneous Boolean mass three and empty-base mass zero at every stage, including explicit T(3) instances. These discrete higher-index instances are not examples with nontrivial third homotopy. Older direct-reflexivity examples remain witness-specific to the older definitions.

The theorem proves finite numerical integration in stages under the stated hypotheses. It does not formalize gauge field spaces, a TQFT, or a complete boundary-gluing construction. The paper distinguishes the recursive invariant from an independently exported general product-of-homotopy-group-orders theorem, which is not formalized.

This version is archived on Zenodo under DOI `10.5281/zenodo.24619560` and kept in the repository <https://github.com/Nokidme/higher-fubini>. The creator is Nikodem Witkowski. The package is released under the MIT License (`LICENSE`), except the bundled `cubical/` sources, which keep their own MIT licence and notices; `CITATION.cff` gives the citation. See `LICENSE-STATUS.md`.

## Bounded-levels update, 28 November 2026

This branch adds `src/GenericBoundedFubini.agda`, so the package now has 160 local Agda files (24 new generic modules and 136 earlier files). No earlier Agda file and no Cubical file changed. `REPLAY.py` changes only by adding `GenericBoundedFubini` to its default roots, and `SOURCE-SHA256.json` is regenerated for the 160 local files and the unchanged Cubical sources. A cold replay of the root `GenericBoundedFubini` with this `REPLAY.py`, from no interface files, is recorded in `verification/cold-runs/cold-bokffp47/` (exit status 0, about 161 seconds, 63 local and 145 Cubical modules). Its dependency closure contains `GeneralFubini` and every module of the closed theorem. The sources of the other default roots are byte-identical to those of the 27 November cold runs, whose records remain in `verification/cold-runs/`. `verification/bounded-levels-verification.json` summarizes the new evidence.

`manuscript.md` and `references.bib` are replaced by the rewritten paper, which states the bounded-level result as Corollary 3. The previous versions of the manuscript, bibliography and package documents are kept byte-identical in `history/2026-11-28/`. On 30 November 2026 the author filled the AI-use statement and the licence in Appendix A.3, added his ORCID, and chose the MIT License for the package.

The 27 November documents, the earlier Zenodo draft references and the earlier verification evidence remain as described in `history/2026-11-27/`, `DOCUMENTATION-REFRESH.json` and `verification/`. Old DOI `10.5281/zenodo.24138859` in historical documents or verification evidence describes the earlier archival state; draft `24138859` is inaccessible from the current account, and no deletion or current-payload claim is made.

Cubical’s license and notices are preserved. No account receipts, login data, compiler binary, Git checkout metadata, generated interfaces, caches, or primary publication PDFs are bundled. The root `.gitignore` excludes such generated/private material from later repository work.
