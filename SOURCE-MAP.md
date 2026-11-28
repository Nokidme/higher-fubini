# Source map

All local modules are flat under `src/`; the pinned dependency is under `cubical/`. The source hashes enumerate the complete packaged inventory, whereas compiler logs identify the checked dependency closures. Merely packaging a historical module is not a claim that it was selected as an independent check root.

## Closed theorem

`GeneralFubini.general-dependent-sum-theorem k` constructs finite geometry and the numerical dependent-sum equation for a π-finite `(k+1)`-type base and π-finite `k`-type fibers in one universe. It has a variable natural-number dimension and accepts arbitrary disconnected or empty bases and empty fibers. `general-dependent-sum-formula` gives the equation for any supplied finite witness on the total.

The recursion combines `GenericFubiniSeed`, `GenericConnectedStep`, and `GenericDisconnected`. The seed proves T(1) from the earlier finite-set-family/groupoid theorem. The connected step applies the full lower-dimensional theorem to inverse-oriented transport lifts. The disconnected step uses proposition-valued component results and independently proved finite-indexed additivity.

## Geometry and invariant

`GenericFinite` defines the recursive geometric predicate `PF`, its propositionhood, equivalence transfer, hom-space finiteness, and raising and elementary constructors. `GenericGeometryIndexed` constructs finite-set-indexed totals; `GenericGeometryComponents` constructs component restrictions and their decomposition. `GenericGeometryBridges` compares `PF 1` and `PF 2` with the earlier records.

`GenericRational` constructs positive certified inverses by elimination into a proposition. `GenericPositiveSum` proves finite-sum positivity. `GenericCardinality` defines the terminating recursive invariant and proves positivity, witness independence, equivalence invariance, empty mass and connected evaluation. `GenericLowDimensional` proves equality with the earlier groupoid and 2-type invariants. `GenericComponentsCardinality` and `GenericIndexedCardinality` prove the numerical component and independent finite-indexed laws.

## Successor calculation

`GenericMonodromy` supplies the representative-free action and component/orbit equivalence. `GenericLoopGeometry` identifies transport-lift totals with actual total loop types. `GenericLoopWeights` proves uniform loop-component weights and transport invariance. `GenericLiftMass` supplies fixed-or-zero hom-space masses. `GenericSupportSum` proves finite rational support identities, and `GenericUnitArithmetic` handles certified inverse products. `GenericFubiniInterface` states the precise stage interfaces and right-hand side.

## Bounded levels

`GenericBoundedFubini` proves the bounded-level corollary. The inductive relation `m ≼ n` records lower bounds on levels, and `PF-raise*` iterates raising along it. `hcardN-raise*` and `componentWeightN-raise*` show that raising preserves cardinality and each component weight. `bounded-dependent-sum-theorem` and `bounded-dependent-sum-formula` give the formula for a `PF (suc m)` base and `PF k` fibers at any common level `n` with `m ≼ n` and `k ≼ n`, with the right-hand side `boundedRHS` computed at the original levels; `same-level-dependent-sum-formula` is the case of base and fibers at the same level. Its direct local imports are `OpaqueRationalSums`, `GenericFinite`, `GenericRational`, `GenericCardinality`, `GenericDimensionStability`, `GenericFubiniInterface` and `GeneralFubini`.

## Regressions and retained roots

`GenericDimensionStability` and `GenericChecks` are the new dimension-stability and numerical regression modules; the final verification record identifies their checked exports. The old reflexivity probes retain their original, witness-specific endpoints, rather than asserting generic definitional computation.

`ColdMixedReproduction` imports `ColdReproduction` plus `MixedBaseGeometry`, `MixedMonodromy` and `MixedHigherGeometry`. `ColdReproduction` selects `HigherFibration6`, `HigherFibrationChecks6`, `LoopLiftMassChecks6`, `LowerCompatibility`, `DisconnectedFibration7`, `DisconnectedChecks7`, `RecursiveWeightBridge`, `K2ReflexivityProbeReview`, `BAutFinite`, `BAutMonodromy`, `BAutThree` and `BAutReflexivityProbe`. Thus the retained umbrella covers fifteen earlier selected theorem/support/regression roots and their imported dependencies.

The copied inventory contains 134 earlier curated local modules and two reproduction umbrellas. They remain byte-identical to the earlier reviewed artifact. The new generic modules are additions, not changes to that proof release.
