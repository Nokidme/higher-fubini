{-# OPTIONS --cubical --safe #-}
module SplitDescendedWeightBeta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight; point-weight; component-weight-β)
open import ActionGroupoid using (Action; act)
import WeightedOrbitMass as WM

abstract
  descended-weight-beta : {ℓ : Level} {G : Group ℓ} {S : Type ℓ}
    (α : Action G S) (gf : isFinSet ⟨ G ⟩) (sf : isFinSet S)
    (w : S → ℚ) (invariant : (g : ⟨ G ⟩) (s : S) → w (act α g s) ≡ w s)
    (s : S) → WM.descended-weight α gf sf w invariant SQ.[ s ] ≡ w s
  descended-weight-beta α gf sf w invariant s = refl

  descended-point-weight-beta : {ℓ : Level} {G : Group ℓ} {X : Type ℓ}
    (α : Action G ST.∥ X ∥₂) (gf : isFinSet ⟨ G ⟩) (fin : PiFiniteGroupoid X)
    (invariant : (g : ⟨ G ⟩) (s : ST.∥ X ∥₂)
      → component-weight fin (act α g s) ≡ component-weight fin s)
    (x : X)
    → WM.descended-weight α gf (PiFiniteGroupoid.finite-components fin)
        (component-weight fin) invariant SQ.[ ST.∣ x ∣₂ ] ≡ point-weight fin x
  descended-point-weight-beta α gf fin invariant x =
    descended-weight-beta α gf (PiFiniteGroupoid.finite-components fin)
      (component-weight fin) invariant ST.∣ x ∣₂
    ∙ component-weight-β fin x
