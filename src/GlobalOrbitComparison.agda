{-# OPTIONS --cubical --safe #-}
module GlobalOrbitComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.Rationals.Base using (ℚ)
open import Cubical.Data.Rationals.Properties using (_·_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight; point-weight)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (component-weight2; point-weight2)
open import ActionGroupoid using (Action; act)
import FiniteOrbits as FO
import WeightedOrbitMass as WM
open import GlobalGeneratorComparison using (generator-component-comparison)
open import SplitDescendedWeightBeta using (descended-point-weight-beta)
open import SplitOrbitComparison using (compare-components-from-generators)

abstract
  compare-total-components-from-point-generators :
    {ℓ : Level} {G : Group ℓ} {X Y : Type ℓ}
    → (α : Action G ST.∥ X ∥₂) (gf : isFinSet ⟨ G ⟩)
    → (fin : PiFiniteGroupoid X) (invariant : (g : ⟨ G ⟩) (s : ST.∥ X ∥₂)
        → component-weight fin (act α g s) ≡ component-weight fin s)
    → (e : ST.∥ Y ∥₂ ≃ FO.OrbitSet α gf (PiFiniteGroupoid.finite-components fin))
    → (point : X → Y) (beta : (x : X)
        → equivFun e ST.∣ point x ∣₂ ≡ SQ.[ ST.∣ x ∣₂ ])
    → (tf : PiFinite2 Y) (d : ℚ)
    → (ow : FO.OrbitSet α gf (PiFiniteGroupoid.finite-components fin) → ℚ)
    → ((x : X) → point-weight2 tf (point x)
        ≡ d · (ow SQ.[ ST.∣ x ∣₂ ] · point-weight fin x))
    → (o : FO.OrbitSet α gf (PiFiniteGroupoid.finite-components fin))
    → component-weight2 tf (invEq e o)
      ≡ d · (ow o · WM.descended-weight α gf
          (PiFiniteGroupoid.finite-components fin) (component-weight fin) invariant o)
  compare-total-components-from-point-generators α gf fin invariant e point beta tf d ow local =
    compare-components-from-generators e (λ x → ST.∣ point x ∣₂) (component-weight2 tf)
      (λ o → d · (ow o · WM.descended-weight α gf
        (PiFiniteGroupoid.finite-components fin) (component-weight fin) invariant o))
      beta
      (λ x → generator-component-comparison tf (point x) d
        (ow SQ.[ ST.∣ x ∣₂ ])
        (WM.descended-weight α gf (PiFiniteGroupoid.finite-components fin)
          (component-weight fin) invariant SQ.[ ST.∣ x ∣₂ ])
        (point-weight fin x)
        (local x)
        (descended-point-weight-beta α gf fin invariant x))
