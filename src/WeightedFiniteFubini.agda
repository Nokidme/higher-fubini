{-# OPTIONS --cubical --safe #-}
module WeightedFiniteFubini where

-- A dependent finite-sum law for the opaque rational sum interface.
-- The finite-set induction is eliminated into an equality in ℚ, so no
-- enumeration choice or concrete symbolic rational normalization is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv)
open import Cubical.Data.Sum.Properties using (Σ⊎≃)
open import Cubical.Data.Unit using (tt*; isContrUnit*)
open import Cubical.Data.Empty as Empty using (rec*)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
import Cubical.Data.FinSet.Induction as Ind
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.Data.Rationals.Properties using (_+_)
open import Cubical.Algebra.CommMonoid.Base
open import GroupoidCardinality using (ℚAdd)
open import OpaqueRationalSums using
  (qsum; qsum-β; qsum-empty; qsum-singleton; qsum-coproduct)
import FiniteSums as FS
open import BigSumReindex using (commMonoid-bigSum-reindex)

private
  reindex-ℚ : FS.BigSumReindex ℚAdd
  reindex-ℚ = commMonoid-bigSum-reindex ℚAdd

-- Reindex an opaque rational sum along an equivalence. This crosses the qsum
-- abstraction boundary only through its proved representation theorem.
abstract
  qsum-equiv : {ℓ : Level} {A B : Type ℓ}
    → (e : A ≃ B) (p : isFinSet A) (q : isFinSet B) (f : B → ℚ)
    → qsum (B , q) f ≡ qsum (A , p) (f ∘ e .fst)
  qsum-equiv {A = A} {B = B} e p q f =
    qsum-β (B , q) f
    ∙ FS.weightedSum-witness-independent ℚAdd reindex-ℚ q
        (EquivPresIsFinSet e p) f
    ∙ FS.weightedSum-equiv-finset ℚAdd reindex-ℚ e p f
    ∙ sym (qsum-β (A , p) (f ∘ e .fst))

private
  Σ-split-equiv : {ℓ : Level} {X : Type ℓ}
    → (B : (Ind.𝟙 {ℓ = ℓ} .fst ⊎ X) → FinSet ℓ)
    → (Σ[ z ∈ Ind.𝟙 {ℓ = ℓ} .fst ⊎ X ] fst (B z))
      ≃ (fst (B (inl tt*)) ⊎ (Σ[ x ∈ X ] fst (B (inr x))))
  Σ-split-equiv {X = X} B = Σ⊎≃ ∙ₑ
    ⊎-equiv (Σ-contractFst isContrUnit*)
            (idEquiv (Σ[ x ∈ X ] fst (B (inr x))))

-- Finite dependent Fubini for opaque rational sums. The family has the same
-- universe level as the base so that both sides are ordinary qsum values.
abstract
  finite-fubini : {ℓ : Level} (A : FinSet ℓ) (B : fst A → FinSet ℓ)
    (f : Σ[ a ∈ fst A ] fst (B a) → ℚ)
    → qsum (_ , isFinSetΣ A B) f
      ≡ qsum A (λ a → qsum (B a) (λ b → f (a , b)))
  finite-fubini {ℓ} A B f = Ind.elimProp𝟙+ P Pprop base step A B f
    where
    P : FinSet ℓ → Type (ℓ-suc ℓ)
    P X = (C : fst X → FinSet ℓ)
      → (h : Σ[ x ∈ fst X ] fst (C x) → ℚ)
      → qsum (_ , isFinSetΣ X C) h
        ≡ qsum X (λ x → qsum (C x) (λ y → h (x , y)))

    Pprop : (X : FinSet ℓ) → isProp (P X)
    Pprop X = isPropΠ2 (λ _ _ → isSetℚ _ _)

    base : P (Ind.𝟘 {ℓ = ℓ})
    base C h =
      qsum-empty (_ , isFinSetΣ (Ind.𝟘 {ℓ = ℓ}) C)
        (λ { (x , y) → rec* x }) h
      ∙ sym (qsum-empty (Ind.𝟘 {ℓ = ℓ}) rec*
        (λ x → qsum (C x) (λ y → h (x , y))))

    step : {X : FinSet ℓ} → P X → P (Ind.𝟙 {ℓ = ℓ} Ind.+ X)
    step {X} ih C h =
      qsum-equiv (invEquiv (Σ-split-equiv C))
        (Cubical.Data.FinSet.Constructors.isFinSet⊎ (C (inl tt*))
          (_ , isFinSetΣ X (λ x → C (inr x))))
        (isFinSetΣ (Ind.𝟙 {ℓ = ℓ} Ind.+ X) C) h
      ∙ qsum-coproduct (C (inl tt*))
          (_ , isFinSetΣ X (λ x → C (inr x)))
          (h ∘ invEquiv (Σ-split-equiv C) .fst)
      ∙ cong (qsum (C (inl tt*)) (λ y → h (inl tt* , y)) +_)
          (ih (λ x → C (inr x)) (λ { (x , y) → h (inr x , y) }))
      ∙ cong₂ _+_
          (sym (qsum-singleton (Ind.𝟙 {ℓ = ℓ}) isContrUnit*
            (λ u → qsum (C (inl u)) (λ y → h (inl u , y))))) refl
      ∙ sym (qsum-coproduct (Ind.𝟙 {ℓ = ℓ}) X
          (λ z → qsum (C z) (λ y → h (z , y))))
