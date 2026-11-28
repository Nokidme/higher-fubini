{-# OPTIONS --cubical --safe #-}
module ActionGroupoid where

-- Genuine groupoid quotient, not set quotient: stabilizer loops remain.
-- Dependencies: Cubical v0.7 Group.Base and GroupoidQuotients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Sigma
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Algebra.Group.Base
open import Cubical.HITs.GroupoidQuotients
open import Cubical.Relation.Binary.Base

private
  variable
    ℓG ℓS : Level

record Action (G : Group ℓG) (S : Type ℓS) : Type (ℓ-max ℓG ℓS) where
  private
    module G = GroupStr (snd G)
  field
    act : ⟨ G ⟩ → S → S
    act-id : (x : S) → act G.1g x ≡ x
    act-comp : (g h : ⟨ G ⟩) (x : S)
      → act (g G.· h) x ≡ act g (act h x)
open Action public

Transporter : {G : Group ℓG} {S : Type ℓS}
  → Action G S → S → S → Type (ℓ-max ℓG ℓS)
Transporter {G = G} α x y = Σ[ g ∈ ⟨ G ⟩ ] act α g x ≡ y

Stabilizer : {G : Group ℓG} {S : Type ℓS}
  → Action G S → S → Type (ℓ-max ℓG ℓS)
Stabilizer α x = Transporter α x x

module _ {G : Group ℓG} {S : Type ℓS} (α : Action G S) where
  module G = GroupStr (snd G)
  actionTrans : BinaryRelation.isTrans (Transporter α)
  actionTrans x y z (g , p) (h , q) =
    h G.· g , act-comp α h g x ∙ cong (act α h) p ∙ q

  ActionQuotient : Type (ℓ-max ℓG ℓS)
  ActionQuotient = S // actionTrans
  orbit : S → ActionQuotient
  orbit x = [ x ]
  orbit-arrow : {x y : S} → Transporter α x y → orbit x ≡ orbit y
  orbit-arrow t = eq// t
  orbit-arrow-comp : {x y z : S} (r : Transporter α x y)
    → (s : Transporter α y z)
    → orbit-arrow (actionTrans x y z r s) ≡ orbit-arrow r ∙ orbit-arrow s
  orbit-arrow-comp r s = comp'// S actionTrans r s

  actionQuotient-isGroupoid : isGroupoid ActionQuotient
  actionQuotient-isGroupoid x y p q r s = squash// x y p q r s

  inv-act-act : (g : ⟨ G ⟩) (x : S) → act α (G.inv g) (act α g x) ≡ x
  inv-act-act g x = sym (act-comp α (G.inv g) g x)
    ∙ cong (λ k → act α k x) (G.·InvL g) ∙ act-id α x
  back-forward-group : (g h : ⟨ G ⟩) → (h G.· G.inv g) G.· g ≡ h
  back-forward-group g h = sym (G.·Assoc h (G.inv g) g)
    ∙ cong (h G.·_) (G.·InvL g) ∙ G.·IdR h
  forward-back-group : (g k : ⟨ G ⟩) → (k G.· g) G.· G.inv g ≡ k
  forward-back-group g k = sym (G.·Assoc k g (G.inv g))
    ∙ cong (k G.·_) (G.·InvR g) ∙ G.·IdR k

  pretranslate-iso : isSet S → (g : ⟨ G ⟩) (x y : S)
    → Iso (Transporter α x y) (Transporter α (act α g x) y)
  Iso.fun (pretranslate-iso Sset g x y) (h , p) =
    h G.· G.inv g , act-comp α h (G.inv g) (act α g x)
      ∙ cong (act α h) (inv-act-act g x) ∙ p
  Iso.inv (pretranslate-iso Sset g x y) (k , p) =
    k G.· g , act-comp α k g x ∙ p
  Iso.rightInv (pretranslate-iso Sset g x y) (k , p) =
    Σ≡Prop (λ a → Sset _ _) (forward-back-group g k)
  Iso.leftInv (pretranslate-iso Sset g x y) (h , p) =
    Σ≡Prop (λ a → Sset _ _) (back-forward-group g h)
  pretranslate-equiv : isSet S → (g : ⟨ G ⟩) (x y : S)
    → Transporter α x y ≃ Transporter α (act α g x) y
  pretranslate-equiv Sset g x y = isoToEquiv (pretranslate-iso Sset g x y)

-- Unproved bridge: paths in ActionQuotient ≃ transporters, then invariant
-- groupoid cardinality and the mass formula. No hcard theorem is asserted.
