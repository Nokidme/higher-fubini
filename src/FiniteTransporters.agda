{-# OPTIONS --cubical --safe #-}
module FiniteTransporters where

-- Finite-fiber and cardinality transport are imported Cubical foundations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.FinSet.Cardinality using (isInhab→card>0)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.HITs.GroupoidQuotients as GQ
open import Cubical.Algebra.Group.Base
open import FiniteDescent using (cardOf; cardOf-equiv)
open import ActionGroupoid using (Action; act; act-comp; act-id;
  Transporter; Stabilizer; inv-act-act; pretranslate-equiv;
  ActionQuotient; actionTrans; orbit)

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
         (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where
  private
    module Gr = GroupStr (snd G)
    Sset : isSet S
    Sset = isFinSet→isSet sFin

  transporter-finite : (x y : S) → isFinSet (Transporter α x y)
  transporter-finite x y =
    isFinSetFiber (⟨ G ⟩ , gFin) (S , sFin) (λ g → act α g x) y
  stabilizer-finite : (x : S) → isFinSet (Stabilizer α x)
  stabilizer-finite x = transporter-finite x x
  stabilizer-count : S → ℕ
  stabilizer-count x = cardOf (stabilizer-finite x)

  -- The identity supplies an inhabitant; reciprocal weights will be defined.
  stabilizer-positive : (x : S) → stabilizer-count x > 0
  stabilizer-positive x = isInhab→card>0 (_ , stabilizer-finite x)
    ∣ Gr.1g , act-id α x ∣₁

  posttranslate-iso : (g : ⟨ G ⟩) (x y : S)
    → Iso (Transporter α x y) (Transporter α x (act α g y))
  Iso.fun (posttranslate-iso g x y) (h , p) =
    g Gr.· h , act-comp α g h x ∙ cong (act α g) p
  Iso.inv (posttranslate-iso g x y) (k , p) =
    Gr.inv g Gr.· k , act-comp α (Gr.inv g) k x
      ∙ cong (act α (Gr.inv g)) p ∙ inv-act-act α g y
  Iso.rightInv (posttranslate-iso g x y) (k , p) =
    Σ≡Prop (λ a → Sset _ _)
      (Gr.·Assoc g (Gr.inv g) k
       ∙ cong (λ a → a Gr.· k) (Gr.·InvR g) ∙ Gr.·IdL k)
  Iso.leftInv (posttranslate-iso g x y) (h , p) =
    Σ≡Prop (λ a → Sset _ _)
      (Gr.·Assoc (Gr.inv g) g h
       ∙ cong (λ a → a Gr.· h) (Gr.·InvL g) ∙ Gr.·IdL h)

  posttranslate-equiv : (g : ⟨ G ⟩) (x y : S)
    → Transporter α x y ≃ Transporter α x (act α g y)
  posttranslate-equiv g x y = isoToEquiv (posttranslate-iso g x y)
  stabilizer-conjugacy : (g : ⟨ G ⟩) (x : S)
    → Stabilizer α x ≃ Stabilizer α (act α g x)
  stabilizer-conjugacy g x = compEquiv
    (pretranslate-equiv α Sset g x x)
    (posttranslate-equiv g (act α g x) x)

  stabilizer-count-invariant : (g : ⟨ G ⟩) (x : S)
    → stabilizer-count x ≡ stabilizer-count (act α g x)
  stabilizer-count-invariant g x = cardOf-equiv (stabilizer-conjugacy g x)
    (stabilizer-finite x) (stabilizer-finite (act α g x))

  stabilizer-count-respects : (x y : S) → Transporter α x y
    → stabilizer-count x ≡ stabilizer-count y
  stabilizer-count-respects x y (g , p) =
    stabilizer-count-invariant g x ∙ cong stabilizer-count p

  quotient-stabilizer-count : ActionQuotient α → ℕ
  quotient-stabilizer-count = GQ.elimSet (actionTrans α) (λ q → isSetℕ)
    stabilizer-count (λ {x} {y} r → stabilizer-count-respects x y r)

  quotient-stabilizer-β : (x : S)
    → quotient-stabilizer-count (orbit α x) ≡ stabilizer-count x
  quotient-stabilizer-β x = refl

  quotient-stabilizer-positive : (q : ActionQuotient α)
    → quotient-stabilizer-count q > 0
  quotient-stabilizer-positive = GQ.elimProp (actionTrans α)
    (λ q → isProp≤) stabilizer-positive
