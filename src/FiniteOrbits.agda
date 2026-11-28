{-# OPTIONS --cubical --safe #-}
module FiniteOrbits where

-- The SET of components, not a replacement for the action groupoid.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base
open import Cubical.Data.Bool.Properties using (Dec≃DecBool)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isFinSet→Dec∥∥; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Quotients using (isFinSetQuot)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetQuotients as SQ
open import Cubical.Relation.Binary.Base
open import Cubical.Data.Bool.Base using (Dec→Bool)
open import Cubical.Relation.Nullary.DecidablePropositions using (isDecProp)
open import ActionGroupoid using (Action; act; act-id; Transporter;
  actionTrans; inv-act-act; ActionQuotient; orbit; orbit-arrow)
open import FiniteTransporters using (transporter-finite)
import Cubical.HITs.GroupoidQuotients as GQ
import Cubical.HITs.SetTruncation as ST

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
         (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where
  private
    module Gr = GroupStr (snd G)
  OrbitRel : S → S → Type (ℓ-max ℓG ℓS)
  OrbitRel x y = ∥ Transporter α x y ∥₁

  inverse-transporter : {x y : S} → Transporter α x y → Transporter α y x
  inverse-transporter {x} (g , p) = Gr.inv g ,
    cong (act α (Gr.inv g)) (sym p) ∙ inv-act-act α g x

  orbit-equivalence : BinaryRelation.isEquivRel OrbitRel
  BinaryRelation.isEquivRel.reflexive orbit-equivalence x =
    ∣ Gr.1g , act-id α x ∣₁
  BinaryRelation.isEquivRel.symmetric orbit-equivalence x y = PT.map inverse-transporter
  BinaryRelation.isEquivRel.transitive orbit-equivalence x y z =
    PT.map2 (actionTrans α x y z)

  orbit-decidable : (x y : S) → isDecProp (OrbitRel x y)
  orbit-decidable x y = Dec→Bool d , Dec≃DecBool isPropPropTrunc d
   where
    d = isFinSet→Dec∥∥ (transporter-finite α gFin sFin x y)

  OrbitSet : Type (ℓ-max ℓG ℓS)
  OrbitSet = S / OrbitRel
  orbits-finite : isFinSet OrbitSet
  orbits-finite = isFinSetQuot (S , sFin) OrbitRel orbit-equivalence orbit-decidable

  quotient-to-orbits : ActionQuotient α → OrbitSet
  quotient-to-orbits = GQ.elimSet (actionTrans α) (λ q → SQ.squash/)
    SQ.[_] (λ {x} {y} r → SQ.eq/ x y ∣ r ∣₁)
  components-to-orbits : ST.∥ ActionQuotient α ∥₂ → OrbitSet
  components-to-orbits = ST.rec SQ.squash/ quotient-to-orbits
  orbits-to-components : OrbitSet → ST.∥ ActionQuotient α ∥₂
  orbits-to-components = SQ.rec ST.squash₂ (λ x → ST.∣_∣₂ (orbit α x))
    (λ x y → PT.rec (ST.squash₂ _ _)
      (λ r → cong ST.∣_∣₂ (orbit-arrow α r)))

  components-section : (q : ST.∥ ActionQuotient α ∥₂)
    → orbits-to-components (components-to-orbits q) ≡ q
  components-section = ST.elim (λ q → isProp→isSet (ST.squash₂ _ _))
    (GQ.elimProp (actionTrans α) (λ q → ST.squash₂ _ _) (λ x → refl))
  orbits-retract : (o : OrbitSet)
    → components-to-orbits (orbits-to-components o) ≡ o
  orbits-retract = SQ.elimProp (λ o → SQ.squash/ _ _) (λ x → refl)
  components-equiv-orbits : ST.∥ ActionQuotient α ∥₂ ≃ OrbitSet
  components-equiv-orbits = isoToEquiv
    (iso components-to-orbits orbits-to-components orbits-retract components-section)
  components-finite : isFinSet (ST.∥ ActionQuotient α ∥₂)
  components-finite = EquivPresIsFinSet (invEquiv components-equiv-orbits) orbits-finite
