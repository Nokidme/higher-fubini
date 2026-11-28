# Pinned standalone reproduction succeeded

The authorized standalone check completed successfully on **10 November 2026, with exit code 0**. It used a newly built **Agda 2.6.4.3** and a fresh source copy of Cubical commit **`d69d74c8da03c70325718f96d578d51b622e1dbf`**. The connected and disconnected theorem roots, selected regressions, lower-dimensional compatibility, recursive-weight bridge, K₂ reflexivity probe and BAut roots were all accepted without changing their source bytes.

## What was checked

The umbrella `ColdReproduction.agda` imports these twelve roots:

```agda
{-# OPTIONS --cubical --safe #-}
module ColdReproduction where
import HigherFibration6
import HigherFibrationChecks6
import LoopLiftMassChecks6
import LowerCompatibility
import DisconnectedFibration7
import DisconnectedChecks7
import RecursiveWeightBridge
import K2ReflexivityProbeReview
import BAutFinite
import BAutMonodromy
import BAutThree
import BAutReflexivityProbe
```

This cold-checked **92 local dependency modules**, plus the umbrella and **234 Cubical modules**. The complete 131-source inventory was byte-verified before and after the run. The success claim concerns these twelve roots and their dependency closure, not a separate load of every historical standalone test in the inventory.

The K₂ endpoint `K₂-base-mass-by-refl = refl` was accepted on the actual pinned library. Thus the previously workspace-only stored-witness definitional-equality result is now reproduced in the identified source environment. The BAut base/fiber reflexivity probe also passed. The BAut two-element actual total mass-one and nontrivial swapping-action proofs and the three-element total mass-one-half proof passed unchanged. Total-mass equations still use propositional proofs and opaque constructed witnesses; no general definitional-total-mass or transport-computation claim follows.

## Compiler and isolation

The native aarch64 compiler was built from the upstream v2.6.4.3 tag, dereferenced to commit `714c7d2c76c5ffda3180e95c28669259f0dc5b5c`, using GHC 9.4.7 and optimization level 1. The tag identity, source-tree identity, build commands, full build log, installed version, binary hash and linked libraries are retained. The compiler binary SHA-256 is:

```text
e0366ae3461e43161318429e8ae8aed6839976951f2204d31d112db695b7aa21
```

The missing peano 0.1.0.2 dependency was built from its exact Hackage source package and registered in a task-private package database. Its download hash is `8a8fe8718dba5b1a6133e1d9eae5ba69ca76028f59d088985a8489446ac74261`. The native build reused installed Ubuntu/GHC dependencies; ansi-terminal 0.11.5 and the timing utility were added. This was an isolated source/cache reproduction on the existing sandbox, **not a claim of a pristine OS container, a hermetic compiler build, or bit-identical compiler rebuilding**.

The proof run used a new HOME, explicit include paths and:

```text
--cubical --safe --no-libraries --ignore-interfaces
```

The paper and Cubical trees contained **zero interface files at the start**. The newly built compiler has its own 37 builtin source/interface files generated during that compiler build; these are not imported production proof caches. The exact executed absolute-path command is retained in `verification/cold-run/MANIFEST.txt` in the bundle.

Cubical was copied by `git archive` of the pin rather than a mutable working-tree copy. Its Git tree is `14bde10e94100618c0925ac44a45035c7d6eb903`. After checking, all **980 tracked files** in that copy were verified against their exact Git blob identities. The copied paper files were also rechecked against the verified archive’s hashes.

## Warnings and measured run

The run finished with Agda’s “All done; warnings encountered” and exit 0. It was **not warning-free**. `UnsupportedIndexedMatch` warnings remain in finite-index helpers and Cubical, including the warning that certain functions do not compute when applied to transports. The log also contains a nonfatal `ModuleDoesntExport` warning for the redundant `isProp→isSet` import from HLevels in `RecursiveWeightBridge.agda`. No warning was suppressed and no import or proof was edited for this reproduction.

The complete runner took **7 minutes 46.92 seconds** and recorded a maximum resident set size of **2,208,240 KiB**. These are observations of this one cold run on this compiler build, not a controlled performance or normalization benchmark. Timing includes the source-copying/manifest work of the runner and the Agda invocation.

The initial build procedure had a Cabal registration-option error; it was fixed in the build wrapper without editing compiler or proof source. The first cold wrapper attempt stopped before invoking Agda because GNU time was missing. After installing that utility, the actual cold proof run succeeded. Both setup diagnostics are retained separately from the successful logs; there was no failed mathematical proof concealed by a source rewrite.

## Preservation and remaining gates

The post-run audit reports **all 168 protected files unchanged**: the original attachment records, earlier archives, current manuscripts and accepted proof files. All seven attachments enumerated by the original transfer manifest retain their original hashes. All 131 input and copied proof-source files retain their verified bytes. AgdaLab was not opened or modified, no production cache was cleared and no backend setting was changed.

This completes the previously pending **standalone pinned source/cache reproduction gate** for the current theorem and selected regression roots. It does not supply an external expert’s mathematical endorsement, formalize the dimension-indexed general theorem, or add the mixed BAut(Fin 2) × K₂ regression. Author responsibility, licensing and public archival release remain pre-submission decisions. No author contact, public commit, publication or submission was made.

The evidence bundle contains the flat proof sources, pinned Cubical source snapshot, executed runner and umbrella, complete checker/build logs, timing, source hashes, root-coverage result and preservation audits. The compiler binary and large Haskell build objects remain local and are omitted from the bundle; their exact identity and source-build record are included.
