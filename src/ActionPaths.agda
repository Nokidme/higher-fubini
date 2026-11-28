{-# OPTIONS --cubical --safe #-}
module ActionPaths where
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
  decode-point : (x y : S) → fst (code x (orbit α y)) → orbit α x ≡ orbit α y
  decode-point x y t = orbit-arrow α t
  decode-arrow : (x : S) {y z : S} (r : Transporter α y z)
    → PathP (λ i → fst (code x (orbit-arrow α r i)) → orbit α x ≡ orbit-arrow α r i)
        (decode-point x y) (decode-point x z)
  decode-arrow x r = ua→ (λ t → comp// t r)
  decode : (x : S) (q : Q) → fst (code x q) → orbit α x ≡ q
  decode x = GQ.elimSet (actionTrans α)
    (λ q → isSetΠ (λ _ → actionQuotient-isGroupoid α _ _)) (decode-point x) (decode-arrow x)
  encode : (x : S) (q : Q) → orbit α x ≡ q → fst (code x q)
  encode x q p = subst (λ z → fst (code x z)) p (identity-transporter x)
  decode-encode : (x : S) (q : Q) (p : orbit α x ≡ q) → decode x q (encode x q p) ≡ p
  decode-encode x q = J (λ q p → decode x q (encode x q p) ≡ p) (cong (decode x (orbit α x)) (transportRefl (identity-transporter x)) ∙ orbit-identity x)
  encode-decode-point : (x y : S) (t : Transporter α x y)
    → encode x (orbit α y) (decode-point x y t) ≡ t
  encode-decode-point x y (g , p) = uaβ (posttranslate-equiv {x = x} (g , p)) (identity-transporter x)
    ∙ Σ≡Prop (λ h → Sset _ _) (Gr.·IdR g)
  encode-decode : (x : S) (q : Q) (t : fst (code x q)) → encode x q (decode x q t) ≡ t
  encode-decode x = GQ.elimProp (actionTrans α)
    (λ q → isPropΠ λ t → code-set x q _ _) (encode-decode-point x)
  path-transporter-iso : (x y : S) → Iso (orbit α x ≡ orbit α y) (Transporter α x y)
  Iso.fun (path-transporter-iso x y) = encode x (orbit α y)
  Iso.inv (path-transporter-iso x y) = decode x (orbit α y)
  Iso.rightInv (path-transporter-iso x y) = encode-decode x (orbit α y)
  Iso.leftInv (path-transporter-iso x y) = decode-encode x (orbit α y)
  path-transporter-equiv : (x y : S) → (orbit α x ≡ orbit α y) ≃ Transporter α x y
  path-transporter-equiv x y = isoToEquiv (path-transporter-iso x y)
