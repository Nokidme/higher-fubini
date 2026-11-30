# Artifact notes

## What was proved

The exported theorem is closed over a variable natural-number stage k, rather than a schema whose induction premises are supplied by a caller. It uses an actual finite-set/groupoid seed, a generic loop-lift successor calculation, and independent finite-indexed additivity with disconnected assembly. The new geometric finiteness predicate has no cardinality-equation field. Recursive cardinality and positivity terminate under the pinned compiler.

The copied earlier local proof files and reproduction umbrellas remain byte-identical to the reviewed artifact. The final verification record reports copied-source parity, hashes of new modules, exact cold results, and loaded dependency closures. A packaged source inventory is not itself a claim that every historical test was selected as an independent root.

## Compiler warnings

The unsuppressed logs include nonfatal `UnsupportedIndexedMatch` warnings in finite-index helpers and Cubical. They indicate that some indexed pattern matches do not reduce when applied to transports; they are not rejection of the checked terms in `--safe` mode. The older `RecursiveWeightBridge` also retains a redundant-import `ModuleDoesntExport` warning. Acceptance is established by the recorded exit status, not by the absence of warnings.

Consequently, witness-specific reflexivity equations for the older cardinality definitions are distinguished from generic propositional comparison equations. This artifact makes no general transport-normalization or warning-free claim.

## Isolation and diagnostics

The recorded cold runs used fresh source and exact Git-archived Cubical copies, zero initial interfaces, isolated HOME, explicit include paths, disabled library resolution, and `--ignore-interfaces`. The compiler itself was the previously built and verified pinned executable. This is source/cache isolation, not a claim of a pristine OS image or a hermetic compiler bootstrap.

Development records are separate from cold-run records. Some logs preserve stopped or superseded diagnostic attempts, including an optional raised K(C₂,2) regression that was omitted from the delivered roots. They are not final acceptance evidence and no unverified example is asserted on their basis. The original expensive loop-geometry attempt was replaced by a minimal direct geometry module, which was then accepted and included in the successful closed-root replay.

`REPLAY.py` is a portable helper, syntax checked locally; the recorded cold runs were executed by the workspace-specific `reproduce_general.py`. The helper requires an independently installed Agda 2.6.4.3 and does not reproduce the compiler bootstrap. Complete source hashes permit comparison of its inputs with the recorded inputs.

## References and publication

Finite-gauge motivation and toolchain facts were checked against the sources listed in `reference-checks/`. Quinn’s publisher metadata was verified, while the finite-total-homotopy content was checked through Faria Martins–Porter’s accessible primary reconstruction; Quinn’s original chapter PDF was not inspected. The mathematical interpretation of general recursive weights as alternating homotopy-group products is not a separate exported all-dimensional Agda endpoint.

The agda-unimath comparison is specific to the inspected revision; it makes no first-formalization or absolute absence claim. The original Hedberg reference remains subject to the user’s requested bibliographic sign-off. Creator credits, new-source/document licenses, a refreshed public archival release, and final publication/submission decisions remain open. This archival-documentation refresh is prepared for the private repository and new unpublished draft identified below; it does not claim an upload or public release.

## Archival-documentation refresh, 28 November 2026

The intended association is the private repository <https://github.com/Nokidme/higher-fubini> and the unpublished Zenodo draft <https://zenodo.org/uploads/24619560>, with reserved DOI `10.5281/zenodo.24619560`. The DOI is reserved, not registered or public. The supplied draft settings are Software and Restricted files, with creators and licenses unset. Local package preparation is not evidence of a completed upload, commit, push, or publication.

No mathematical body, Agda excerpt, source, dependency, replay helper, reference-check note, cold-run log/manifest/result, or historical verification JSON is changed. Agda is not rerun. The original manuscript and bibliography hashes in `verification/final-verification.json` remain the correct historical hashes for 27 November 2026, not the hashes of the archival-refreshed documents. `DOCUMENTATION-REFRESH.json` explicitly records both sets and the change boundary. Development-validation metrics likewise describe the original manuscript, not a fresh scientific validation.

Draft `24138859` and DOI `10.5281/zenodo.24138859` are historical references. The earlier draft is inaccessible from the current account; no deletion or current-payload claim is made. Historical old-DOI wording is retained in unchanged evidence and the clearly labeled `history/2026-11-27/` snapshots. The separately preserved original ZIP is not embedded in this package.

## Bounded-levels update, 28 November 2026

`src/GenericBoundedFubini.agda` adds the bounded-level corollary on top of the closed theorem; no earlier Agda file, Cubical file or replay logic changed apart from the new default root in `REPLAY.py`. Unlike the 27 November runs, the new cold run was executed by `REPLAY.py` itself, root `GenericBoundedFubini`, after its source-hash gate passed against the regenerated `SOURCE-SHA256.json`. It exited with status 0 in about 161 seconds; the record, log and source manifest are in `verification/cold-runs/cold-bokffp47/`, summarized in `verification/bounded-levels-verification.json`.

The machine used for this run limits the checking service to 2 GiB of memory. A single-process replay of all five default roots exceeded that: two uncapped attempts were killed by the out-of-memory killer, and a third with the Agda heap capped at 1.6 GB stopped with "Heap exhausted" after 338 modules. That attempt's record is kept in `verification/development/replay-all-roots-heap-1600m/` as a resource failure, not as acceptance evidence. The other four default roots therefore rest on the unchanged 27 November cold runs, whose sources are byte-identical here.

The manuscript is now the rewritten paper. `paper/tools/build.sh` regenerates the LMCS LaTeX from it; the generated `paper/latex/main.tex` was compiled locally with pdflatex and BibTeX without overfull boxes or undefined references, using bitmap fallbacks for the T1 sans-serif headers because the local TeX installation lacks cm-super.

## Licence, AI statement and publication, 30 November 2026

The author chose the MIT License for the package and supplied his ORCID, 0009-0008-8241-7059. `LICENSE` and `CITATION.cff` were added, the AI-use section and the licence sentence of Appendix A.3 were filled in `manuscript.md` and `paper/latex/`, and the A.2 sentence on `GenericBoundedFubini` now cites the `REPLAY.py` run. No Agda source, replay helper, source hash or verification record changed. The statements in the README and `LICENSE-STATUS.md` about the archived Zenodo version describe the publication made from this commit; the archival notes above keep their 28 November wording as history.
