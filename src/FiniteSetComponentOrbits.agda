{-# OPTIONS --cubical --safe #-}
module FiniteSetComponentOrbits where

-- For a finite-set family over a Pi-finite groupoid, the component of the
-- set-truncated total projection over x is the orbit set of the loop action
-- on the (set-truncated) ordinary projection fiber.  This is deliberately a
-- local, arbitrary-component statement: no connectedness witness and no
-- choice of a representative is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using
  (_≃_; fiber; invEquiv; compEquiv; equivFun)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (assoc; rUnit; symDistr; symInvo)
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.FinSet.Base using (FinSet; isFinSet; isFinSet→isSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Functions.Fibration using (fiberEquiv)
open import Cubical.HITs.SetTruncation.Fibers using
  (fiberRel; fiberRel1≃2; fiberRel2→1; ∣transport∣;
   ∥fiber∥₂/R≃fiber∥∥₂)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import ActionGroupoid using (Action; act; act-id; act-comp)
import FiniteOrbits as FO
import MonodromyAction as MA

module _ {ℓ : Level} {X : Type ℓ}
  (Xfin : PiFiniteGroupoid X) (F : X → FinSet ℓ) (x : X) where

  Total : Type ℓ
  Total = Σ[ z ∈ X ] (F z .fst)

  projection : Total → X
  projection = fst

  -- The two finite input sets for the action are constructed from actual
  -- finite fibers and actual finite loop spaces, respectively.
  truncate-finite-set : {A : Type ℓ} → isFinSet A → isFinSet ST.∥ A ∥₂
  truncate-finite-set fin = EquivPresIsFinSet
    (invEquiv (ST.setTruncIdempotent≃ (isFinSet→isSet fin))) fin

  projection-fiber≃finite-fiber : fiber projection x ≃ (F x .fst)
  projection-fiber≃finite-fiber = fiberEquiv (λ z → F z .fst) x

  projection-fiber-finite : isFinSet (fiber projection x)
  projection-fiber-finite = EquivPresIsFinSet
    (invEquiv projection-fiber≃finite-fiber) (F x .snd)

  FiberComponents : Type ℓ
  FiberComponents = ST.∥ fiber projection x ∥₂

  fiber-components-finite : isFinSet FiberComponents
  fiber-components-finite = truncate-finite-set projection-fiber-finite

  LoopClasses : Type ℓ
  LoopClasses = ST.∥ x ≡ x ∥₂

  loop-classes-finite : isFinSet LoopClasses
  loop-classes-finite = truncate-finite-set
    (PiFiniteGroupoid.finite-loops Xfin x)

  LoopGroup : Group ℓ
  LoopGroup = MA.fundamental-group x

  -- Short public aliases for the action carrier and its two finite inputs.
  -- They are intentionally the same objects used below in the quotient
  -- bridge, so stabilizer calculations can target this exact action.
  S : Type ℓ
  S = FiberComponents

  gf : isFinSet ⟨ LoopGroup ⟩
  gf = loop-classes-finite

  sf : isFinSet S
  sf = fiber-components-finite

  -- The transport operation from SetTruncation.Fibers appends a loop to the
  -- fiber path.  Inversion changes its resulting right action into the left
  -- action convention of ActionGroupoid.
  fiber-loop-action : Action LoopGroup S
  act fiber-loop-action g a = ∣transport∣ projection x (MA.loop-inverse x g) a
  act-id fiber-loop-action = ST.elim
    (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
    (λ { (z , p) →
      cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit p))) })
  act-comp fiber-loop-action = ST.elim2
    (λ _ _ → isSetΠ (λ _ → isProp→isSet (ST.isSetSetTrunc _ _)))
    (λ p q → ST.elim
      (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
      (λ { (z , r) →
        cong ST.∣_∣₂ (ΣPathP (refl ,
          cong (r ∙_) (symDistr p q) ∙ assoc r (sym q) (sym p))) }))

  -- Inverting a set-truncated loop twice is path equal to the original loop.
  -- This supplies the only non-definitional adjustment needed in the forward
  -- relation comparison below.
  double-loop-inverse : (g : LoopClasses)
    → MA.loop-inverse x (MA.loop-inverse x g) ≡ g
  double-loop-inverse = ST.elim
    (λ _ → isProp→isSet (ST.isSetSetTrunc _ _))
    (λ p → sym (cong ST.∣_∣₂ (symInvo p)))

  action-inverse-inverse : (g : LoopClasses) (a : FiberComponents)
    → act fiber-loop-action (MA.loop-inverse x g) a
      ≡ ∣transport∣ projection x g a
  action-inverse-inverse g a =
    cong (λ h → ∣transport∣ projection x h a) (double-loop-inverse g)

  FiberRelation : FiberComponents → FiberComponents → Type ℓ
  FiberRelation = fiberRel projection x

  OrbitRelation : FiberComponents → FiberComponents → Type ℓ
  OrbitRelation = FO.OrbitRel fiber-loop-action gf sf

  FiberQuotient : Type ℓ
  FiberQuotient = FiberComponents SQ./ FiberRelation

  OrbitSet : Type ℓ
  OrbitSet = FO.OrbitSet fiber-loop-action gf sf

  -- The pinned alternative description of fiberRel has witnesses
  -- (g , transport g a = b).  Reindexing g by inverse makes this precisely
  -- an orbit witness for orbit-action.
  fiber-relation→orbit-relation : {a b : FiberComponents}
    → FiberRelation a b → OrbitRelation a b
  fiber-relation→orbit-relation {a} {b} r = PT.rec PT.isPropPropTrunc
    (λ { (g , h) → PT.∣ MA.loop-inverse x g ,
      action-inverse-inverse g a ∙ h ∣₁ })
    (fiberRel1≃2 projection x a b .fst r)

  orbit-relation→fiber-relation : {a b : FiberComponents}
    → OrbitRelation a b → FiberRelation a b
  orbit-relation→fiber-relation {a} {b} = PT.rec
    (ST.isSetSetTrunc _ _)
    (λ { (g , h) → fiberRel2→1 projection x a b
      PT.∣ MA.loop-inverse x g , h ∣₁ })

  fiber-quotient≃orbit-set : FiberQuotient ≃ OrbitSet
  fiber-quotient≃orbit-set = isoToEquiv
    (SQ.relBiimpl→TruncIso fiber-relation→orbit-relation
      orbit-relation→fiber-relation)

  -- This is the requested local geometric bridge.  The second factor is the
  -- pinned SetTruncation.Fibers equivalence; the first is a full inverse-loop
  -- quotient equivalence rather than only a relation-level statement.
  orbit-set≃truncated-projection-fiber : OrbitSet ≃
    fiber (ST.map projection) ST.∣ x ∣₂
  orbit-set≃truncated-projection-fiber = compEquiv
    (invEquiv fiber-quotient≃orbit-set)
    (∥fiber∥₂/R≃fiber∥∥₂ projection x)

  fiber-point : (y : F x .fst) → fiber projection x
  fiber-point y = (x , y) , refl

  orbit-class : (y : F x .fst) → OrbitSet
  orbit-class y = SQ.[ ST.∣ fiber-point y ∣₂ ]

  truncated-projection-point : (y : F x .fst)
    → fiber (ST.map projection) ST.∣ x ∣₂
  truncated-projection-point y = ST.∣ x , y ∣₂ , refl

  -- A usable constructor beta rule: the orbit of the canonical fiber point
  -- is sent to its canonical point in the set-truncated projection fiber.
  orbit-set≃truncated-projection-fiber-β : (y : F x .fst)
    → equivFun orbit-set≃truncated-projection-fiber (orbit-class y)
      ≡ truncated-projection-point y
  orbit-set≃truncated-projection-fiber-β y = refl
