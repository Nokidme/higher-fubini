{-# OPTIONS --cubical --safe #-}
module Outgoing where

-- Structural lemma only, not a definition or proof of hcard.
-- No orbit representatives, excluded middle, or choice are assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)

private
  variable
    ℓ ℓ' : Level
    G : Type ℓ
    S : Type ℓ'

Transporter : {ℓ ℓ' : Level} {G : Type ℓ} {S : Type ℓ'}
  → (G → S → S) → S → S → Type (ℓ-max ℓ ℓ')
Transporter {G = G} ρ x y = Σ[ g ∈ G ] ρ g x ≡ y

OutgoingArrows : {ℓ ℓ' : Level} {G : Type ℓ} {S : Type ℓ'}
  → (G → S → S) → S → Type (ℓ-max ℓ ℓ')
OutgoingArrows {S = S} ρ x = Σ[ y ∈ S ] Transporter ρ x y

-- The endpoint contracts along its identifying path.
outgoing-iso : (ρ : G → S → S) (x : S) → Iso G (OutgoingArrows ρ x)
Iso.fun (outgoing-iso ρ x) g = ρ g x , g , refl
Iso.inv (outgoing-iso ρ x) (y , g , p) = g
Iso.rightInv (outgoing-iso ρ x) (y , g , p) i =
  p i , g , (λ j → p (i ∧ j))
Iso.leftInv (outgoing-iso ρ x) g = refl

outgoing-equiv : (ρ : G → S → S) (x : S) → G ≃ OutgoingArrows ρ x
outgoing-equiv ρ x = isoToEquiv (outgoing-iso ρ x)

-- Finite cardinality transports through the actual equivalence.
-- EquivPresIsFinSet is an imported Cubical foundational lemma.
outgoing-is-finite : (ρ : G → S → S) (x : S)
  → isFinSet G → isFinSet (OutgoingArrows ρ x)
outgoing-is-finite ρ x = EquivPresIsFinSet (outgoing-equiv ρ x)

-- This is independent of the witness chosen for outgoing finiteness.
outgoing-count : (ρ : G → S → S) (x : S)
  → (fg : isFinSet G) → (fo : isFinSet (OutgoingArrows ρ x))
  → fst fo ≡ fst fg
outgoing-count ρ x fg fo =
  cong fst (isPropIsFinSet fo (outgoing-is-finite ρ x fg))
