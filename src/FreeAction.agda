{-# OPTIONS --cubical --safe #-}
module FreeAction where

-- Genuine groupoid quotient of the regular action, not a set quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Algebra.Group.Base
open import Cubical.HITs.GroupoidQuotients as GQ
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
open import Cubical.Data.Bool.Properties using (isSetBool; ⊕-assoc; ⊕-identityʳ)
open import ActionGroupoid using (Action; act; act-id; act-comp;
  ActionQuotient; orbit; orbit-arrow; Transporter; actionTrans;
  actionQuotient-isGroupoid)

module _ {ℓ : Level} (G : Group ℓ) where
  module G = GroupStr (snd G)
  regular : Action G ⟨ G ⟩
  act regular g x = g G.· x
  act-id regular = G.·IdL
  act-comp regular g h x = sym (G.·Assoc g h x)

  Q : Type ℓ
  Q = ActionQuotient regular
  center : Q
  center = orbit regular G.1g
  to-point : (g : ⟨ G ⟩) → center ≡ orbit regular g
  to-point g = orbit-arrow regular (g , G.·IdR g)

  coherence : {a b : ⟨ G ⟩} (r : Transporter regular a b)
    → PathP (λ i → center ≡ orbit-arrow regular r i) (to-point a) (to-point b)
  coherence {a} {b} r i j = hcomp
    (λ k → λ { (i = i0) → to-point a j
              ; (i = i1) → endpoint-path k j
              ; (j = i0) → center
              ; (j = i1) → orbit-arrow regular r i })
    (comp// (a , G.·IdR a) r i j)
   where
    endpoint-path : orbit-arrow regular
        (actionTrans regular G.1g a b (a , G.·IdR a) r) ≡ to-point b
    endpoint-path = cong (orbit-arrow regular)
      (Σ≡Prop (λ g → G.is-set _ _) (snd r))

  regular-quotient-contractible : isContr Q
  regular-quotient-contractible = center ,
    GQ.elimSet (actionTrans regular)
      (λ q → actionQuotient-isGroupoid regular center q) to-point coherence

-- Explicit C₂ group: false is the identity, true swaps the two points.
xor-self : (x : Bool) → x ⊕ x ≡ false
xor-self false = refl
xor-self true = refl

C₂ : Group₀
C₂ = makeGroup false _⊕_ (λ x → x) isSetBool ⊕-assoc ⊕-identityʳ
  (λ x → refl) xor-self xor-self

free-C₂-contractible : isContr (Q C₂)
free-C₂-contractible = regular-quotient-contractible C₂

-- No general hcard definition or mass theorem is inferred by fiat here.
