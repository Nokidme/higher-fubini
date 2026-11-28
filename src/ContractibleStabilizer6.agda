{-# OPTIONS --cubical --safe #-}
module ContractibleStabilizer6 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinSet→isSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Properties using (isContr→isFinSet)
open import ActionGroupoid using (Action; Stabilizer; act-id)
import FiniteTransporters as FT

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
  (α : Action G S) (gf : isFinSet ⟨ G ⟩) (sf : isFinSet S)
  (contractible-group : isContr ⟨ G ⟩) where

  abstract
    stabilizer-contractible : (s : S) → isContr (Stabilizer α s)
    stabilizer-contractible s = (GroupStr.1g (snd G) , act-id α s) ,
      λ t → Σ≡Prop (λ g → isFinSet→isSet sf _ _)
        (isContr→isProp contractible-group (GroupStr.1g (snd G)) (fst t))

  abstract
    stabilizer-count-one : (s : S) → FT.stabilizer-count α gf sf s ≡ 1
    stabilizer-count-one s = cong fst (isPropIsFinSet
      (FT.stabilizer-finite α gf sf s)
      (isContr→isFinSet (stabilizer-contractible s)))
