{-# OPTIONS --cubical --safe #-}
module HigherC2Core where

-- Core K(C₂,2) construction.  C₂ is Bool under xor, and the double-loop
-- equivalence below is assembled from the installed Eilenberg–Mac Lane loop
-- equivalences; no cardinality assertion occurs in this module.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
open import Cubical.Data.Bool.Properties using
  (isSetBool; ⊕-assoc; ⊕-identityʳ; ⊕-comm)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; makeAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (EM≃ΩEM+1; EM→ΩEM+1-0ₖ)

xor-self : (x : Bool) → x ⊕ x ≡ false
xor-self false = refl
xor-self true = refl

C₂ : AbGroup ℓ-zero
C₂ = makeAbGroup false _⊕_ (λ x → x) isSetBool ⊕-assoc ⊕-identityʳ
  xor-self ⊕-comm

K₂ : Type ℓ-zero
K₂ = EM C₂ 2

base : K₂
base = 0ₖ {G = C₂} 2

K₂-is2Groupoid : is2Groupoid K₂
K₂-is2Groupoid = hLevelEM C₂ 2

ΩK₂ : Type ℓ-zero
ΩK₂ = base ≡ base

Ω²K₂ : Type ℓ-zero
Ω²K₂ = (refl {x = base}) ≡ refl

K1≃ΩK2 : EM C₂ 1 ≃ ΩK₂
K1≃ΩK2 = EM≃ΩEM+1 {G = C₂} 1

K1-base→refl : K1≃ΩK2 .fst (0ₖ {G = C₂} 1) ≡ refl
K1-base→refl = EM→ΩEM+1-0ₖ {G = C₂} 1

C₂≃Ω²K2 : Bool ≃ Ω²K₂
C₂≃Ω²K2 =
  compEquiv (EM≃ΩEM+1 {G = C₂} 0)
    (compEquiv (congEquiv K1≃ΩK2)
      (compEquiv (compPathlEquiv (sym K1-base→refl))
        (compPathrEquiv K1-base→refl)))
