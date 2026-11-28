# Completed mixed-example pinned verification

**10 November 2026 · Exit code 0 · Internal source/evidence artifact**

## Mathematical result

The literal base is `BAut(Fin 2) × Lift K(C₂,2)` and the family is `P(X,k)=Lift(carrier X)`. The proofs construct actual base/total finiteness and prove base mass one and total mass two, including for arbitrary supplied total-finiteness witnesses. Actual swapping component monodromy, a nonidentity first-loop class and two distinct second-loop classes are all certified independently of rational cardinality. The family is constant in the higher coordinate; the example does not claim a nontrivial action on π₂ or exact homotopy-group classifications.

## Exact execution

The final cold run used native Agda **2.6.4.3**, built from upstream release commit `714c7d2c76c5ffda3180e95c28669259f0dc5b5c`, and Cubical commit `d69d74c8da03c70325718f96d578d51b622e1dbf`. It used fresh paper/library copies with **zero initial source interfaces**, a new HOME, explicit include paths and `--cubical --safe --no-libraries --ignore-interfaces`.

`ColdMixedReproduction.agda` imports the previous twelve-root umbrella and all three new modules. All **15 selected roots** and their dependency closure passed. The log records **95 local modules**, excluding the two umbrellas, and **234 Cubical modules**. The curated inventory contains **134 local source files**; every historical file was preserved, but not every historical standalone root was separately loaded.

Observed cold-run elapsed time was **7:35.56**. This is an execution record, not a benchmark, pristine-OS claim or hermetic compiler-bootstrap result. The compiler binary's separately built builtin interfaces are distinct from initial paper/library caches.

The exact command, source hashes, result and unfiltered checker log are in `verification/mixed/cold-run/` in the archive. The portable replay recipe is separate from the command actually executed here.

## Saved source continuity

All three modules were explicitly saved and reached “Type-check completed successfully” in the existing AgdaLab project. A private export then byte-matched all three and all 131 prior curated files. Export identity alone does not attest runtime library/cache provenance; that is supplied by the independent cold run.

| Final module | SHA-256 |
|---|---|
| `MixedBaseGeometry.agda` | `11246ae917645292032751c87bf5894d5f9ead3b2729c4594c4b15b22842c795` |
| `MixedMonodromy.agda` | `794cd481078696e9bb7f73cd7a47ed499fcaa8c2e4787fba7136505875fc304a` |
| `MixedHigherGeometry.agda` | `70245762a79a874379dceaeb5c711ed3e3644ec54436b5c39efdcc20adf06a27` |

## Diagnostic history and warning limits

The initial concrete `retEq`/inverse specialization in second-loop separation caused an elaboration stall. One cache-seeded diagnostic terminated with signal 15; the next reached the background runtime limit. These did not establish acceptance. Bounded prefix checks located the expensive specialized separation proof: the prefix through the geometric retraction checked, whereas adding the concrete inverse/retraction term hit its 75-second bound.

The refactor proves Boolean-equivalence separation abstractly for a variable equivalence and then applies it to the existing K₂ equivalence. Complete final modules passed bounded 90-second checks; these cache-seeded diagnostics were not relabeled as cold reproduction. The subsequent successful full fresh-cache run is the reproduction result. A small existing finite-equivalence transport helper was kept local to avoid pulling in a legacy contractible-family development; no prior source was edited.

Warnings were retained, not suppressed: `UnsupportedIndexedMatch` and the existing nonfatal `ModuleDoesntExport` in RecursiveWeightBridge. These limit general transport-computation claims. Mixed total/base equations are proved propositionally, with opaque constructed witnesses; no direct mixed `refl` equation is claimed. Earlier stored K₂ and BAut reflexivity endpoints remain covered by the old roots and pass unchanged.

## Integrity and remaining gates

All **131 protected prior source names**, **six prior archives**, **seven original migrated attachments**, and the prior pinned manuscript are byte-identical to the recorded baseline. Final copied code hashes also match the source manifest after checking. Original AgdaLab sources and shared caches were preserved; only the three new files were added or revised, and this session's unresolved checker was closed before the repaired proof was checked.

The new manuscript replaces the unverified mixed-example sentence and expands the root-count footnote. The original theorem scope, eight Agda excerpts and all previous manuscript copies remain unchanged. The priority/exposition assessments remain internal technical reviews, not authenticated human expert endorsement. Generic dimensional formalization, human author responsibility, licensing and stable public archival identification remain open. No authors were contacted and nothing was publicly committed, published or submitted.
