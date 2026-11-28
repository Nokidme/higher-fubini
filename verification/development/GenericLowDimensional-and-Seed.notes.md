# Low-dimensional compatibility and genuine T1 seed

## Checked

`GenericLowDimensional.agda` checks with Agda exit status 0 under the requested `--cubical --safe --no-libraries` invocation. Evidence: `GenericLowDimensional.final.log` and `.final.status`. Nonfatal dependency `UnsupportedIndexedMatch` transport warnings are preserved. The initial `.check.log` also includes a now-removed unnecessary import warning; the final source has no such import.

Public checked comparison signatures include:

```agda
pointWeightN1-point-weight : (f : PF 1 X) (x : X)
  → pointWeightN {n = 0} f x ≡ point-weight (PF1→PiFiniteGroupoid f) x
hcardN1-hcard : (f : PF 1 X)
  → hcardN 1 f ≡ hcard (PF1→PiFiniteGroupoid f)
hcardN1-hcard-any : (f : PF 1 X) (g : PiFiniteGroupoid X)
  → hcardN 1 f ≡ hcard g
pointWeightN2-point-weight2 : (f : PF 2 X) (x : X)
  → pointWeightN {n = 1} f x ≡ point-weight2 (PF2→PiFinite2 f) x
hcardN2-hcard2 : (f : PF 2 X)
  → hcardN 2 f ≡ hcard2 (PF2→PiFinite2 f)
hcardN2-hcard2-any : (f : PF 2 X) (g : PiFinite2 X)
  → hcardN 2 f ≡ hcard2 g
```

The module additionally exports component-weight comparisons and `natural-times-pointWeightN1`, the exact arithmetic normalization for the seed RHS. Proofs use certified inverse uniqueness, accepted `reciprocal-ratios`, the accepted recursive two-type `loop-point-product`, set-truncation induction and `qsum-ext`/`qsum-β`.

## Seed implementation and current blocker

`GenericFubiniSeed.agda` implements:

```agda
seed-total-finite : PF 1 (Σ B P)
seed-summand-comparison : (c : ST.∥ B ∥₂)
  → ST.rec isSetℚ (GF.fubini-summand old-base finite-fibers) c
    ≡ Rat._·_ (fiberMass 0 β P φ c) (componentWeightN {n = 0} β c)
seed-mass : hcardN 1 seed-total-finite ≡ fubiniRHS 0 β P φ
fubini-seed : (ℓ : Level) → FubiniStatement ℓ 0
```

The actual total witness is converted from `FiniteSetGroupoidFubini.total-pi-finite`, and the mass equality is chained through `FiniteSetFubiniMass.finite-set-fubini-mass`. There is no assumed total cardinality or recursive Fubini premise.

Compilation currently stops while importing the parent-owned `GenericFubiniInterface.agda`, before checking the seed proof, because line 22 calls `PF-components β` without explicit `{n = suc n}`. Agda reports unresolved metas there (exit 42 in `GenericFubiniSeed.check.log`/`.check.status`). The parent should change that call to `PF-components {n = suc n} β`; explicit `componentWeightN {n = n} β` on line 23 is also prudent. No parent or other-agent source was edited. After the interface fix, re-run the exact requested compiler command on `GenericFubiniSeed.agda` and retain the final log/status.

Only the assigned two new source modules were created/modified; other written files are evidence logs and this note. No postulates, holes, unsafe options or circular Fubini assumptions were introduced.
