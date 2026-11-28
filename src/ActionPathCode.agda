{-# OPTIONS --cubical --safe #-}
module ActionPathCode where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Sigma
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Algebra.Group.Base
open import Cubical.HITs.GroupoidQuotients as GQ
open import ActionGroupoid
private
  variable
    ℓG ℓS : Level
module _ {G : Group ℓG} {S : Type ℓS} (α : Action G S) (Sset : isSet S) where
  module Gr = GroupStr (snd G)
  Q : Type (ℓ-max ℓG ℓS)
  Q = ActionQuotient α
  identity-transporter : (x : S) → Transporter α x x
  identity-transporter x = Gr.1g , act-id α x
  orbit-identity : (x : S) → orbit-arrow α (identity-transporter x) ≡ refl
  orbit-identity x = lUnit p ∙ cong (_∙ p) (sym (lCancel p))
    ∙ sym (assoc (sym p) p p) ∙ cong (sym p ∙_) (sym p-idempotent) ∙ lCancel p
    where
    idt = identity-transporter x
    p = orbit-arrow α idt
    idt-comp : actionTrans α x x x idt idt ≡ idt
    idt-comp = Σ≡Prop (λ g → Sset _ _) (Gr.·IdL Gr.1g)
    p-idempotent : p ≡ p ∙ p
    p-idempotent = sym (cong (orbit-arrow α) idt-comp) ∙ orbit-arrow-comp α idt idt
  transporter-isSet : (x y : S) → isSet (Transporter α x y)
  transporter-isSet x y = isSetΣ Gr.is-set (λ g → isProp→isSet (Sset _ _))
  posttranslate-iso : {x y z : S} (r : Transporter α y z)
    → Iso (Transporter α x y) (Transporter α x z)
  Iso.fun (posttranslate-iso {x} {y} {z} (h , q)) (g , p) =
    h Gr.· g , act-comp α h g x ∙ cong (act α h) p ∙ q
  Iso.inv (posttranslate-iso {x} {y} {z} (h , q)) (k , p) =
    Gr.inv h Gr.· k , act-comp α (Gr.inv h) k x
      ∙ cong (act α (Gr.inv h)) p ∙ sym (cong (act α (Gr.inv h)) q) ∙ inv-act-act α h y
  Iso.rightInv (posttranslate-iso {x} {y} {z} (h , q)) (k , p) =
    Σ≡Prop (λ g → Sset _ _)
      (Gr.·Assoc h (Gr.inv h) k ∙ cong (λ a → a Gr.· k) (Gr.·InvR h) ∙ Gr.·IdL k)
  Iso.leftInv (posttranslate-iso {x} {y} {z} (h , q)) (g , p) =
    Σ≡Prop (λ g → Sset _ _)
      (Gr.·Assoc (Gr.inv h) h g ∙ cong (λ a → a Gr.· g) (Gr.·InvL h) ∙ Gr.·IdL g)
  posttranslate-equiv : {x y z : S} → Transporter α y z
    → Transporter α x y ≃ Transporter α x z
  posttranslate-equiv {x = x} r = isoToEquiv (posttranslate-iso {x = x} r)
  posttranslate-comp-equiv : {x y z w : S} (r : Transporter α y z) (s : Transporter α z w)
    → posttranslate-equiv {x = x} (actionTrans α y z w r s)
    ≡ compEquiv (posttranslate-equiv {x = x} r) (posttranslate-equiv {x = x} s)
  posttranslate-comp-equiv {x} (h , q) (k , u) =
    equivEq (funExt λ (g , p) → Σ≡Prop (λ a → Sset _ _) (sym (Gr.·Assoc k h g)))
  code-point : S → S → hSet (ℓ-max ℓG ℓS)
  code-point x y = Transporter α x y , transporter-isSet x y
  code-arrow : (x : S) {y z : S} (r : Transporter α y z) → code-point x y ≡ code-point x z
  code-arrow x r = Σ≡Prop (λ T → isPropIsSet) (ua (posttranslate-equiv {x = x} r))
  code-arrow-fst : (x : S) {y z : S} (r : Transporter α y z)
    → cong fst (code-arrow x r) ≡ ua (posttranslate-equiv {x = x} r)
  code-arrow-fst x r = refl
  -- Lift the carrier-level composition square directly to hSet.
  -- The second field is propositional; no large Sigma-path reconstruction.
  code-comp : (x : S) {y z w : S} (r : Transporter α y z) (s : Transporter α z w)
    → Square (code-arrow x r) (code-arrow x (actionTrans α y z w r s)) refl (code-arrow x s)
  code-comp x r s = ΣSquareSet (λ T → isProp→isSet isPropIsSet)
    (compPath→Square
      (sym (lUnit (ua (posttranslate-equiv {x = x} (actionTrans α _ _ _ r s))))
       ∙ cong ua (posttranslate-comp-equiv {x = x} r s)
       ∙ uaCompEquiv (posttranslate-equiv {x = x} r) (posttranslate-equiv {x = x} s)))
  code : (x : S) → Q → hSet (ℓ-max ℓG ℓS)
  code x = GQ.rec (actionTrans α) isGroupoidHSet (code-point x) (code-arrow x) (code-comp x)
  code-set : (x : S) (q : Q) → isSet (fst (code x q))
  code-set x q = snd (code x q)
