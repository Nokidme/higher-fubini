{-# OPTIONS --cubical --safe #-}
module FiniteEvaluation where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.SumFin using (Fin; Fin1≃Unit; SumFin2≃Bool)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.CommMonoid.Base
import FiniteSums as FS
open import BigSumReindex using (commMonoid-bigSum-reindex)

module _ {ℓM : Level} (C : CommMonoid ℓM) where
  private
    M = fst C
    r = commMonoid-bigSum-reindex C
  open CommMonoidStr (snd C)
  finiteSum : {ℓ : Level} {A : Type ℓ} → isFinSet A → (A → M) → M
  finiteSum = FS.weightedSum C r
  finiteSum-ext : {ℓ : Level} {A : Type ℓ} (p : isFinSet A) (f g : A → M)
    → ((x : A) → f x ≡ g x) → finiteSum p f ≡ finiteSum p g
  finiteSum-ext p f g h = cong (finiteSum p) (funExt h)
  finiteSum-const : {ℓ : Level} {A : Type ℓ} (p : isFinSet A) (x : M)
    → finiteSum p (λ _ → x) ≡ FS.repeat C (fst p) x
  finiteSum-const {A = A} p x = PT.rec (is-set _ _) go (snd p)
    where
    go : (e : A ≃ Fin (fst p)) → finiteSum p (λ _ → x) ≡ FS.repeat C (fst p) x
    go e = FS.weightedSum-witness-independent C r p (fst p , ∣ e ∣₁) (λ _ → x)
      ∙ FS.bigSum-const C (fst p) x
  finiteSum-Unit : (p : isFinSet Unit) (f : Unit → M)
    → finiteSum p f ≡ f tt
  finiteSum-Unit p f = FS.weightedSum-witness-independent C r p isFinSetUnit f
    ∙ ·IdR (f tt)
  finiteSum-Bool : (p : isFinSet Bool) (f : Bool → M)
    → finiteSum p f ≡ f false · f true
  finiteSum-Bool p f = FS.weightedSum-witness-independent C r p isFinSetBool f
    ∙ cong (f true ·_) (·IdR (f false))
    ∙ ·Comm (f true) (f false)

  empty-equiv : {ℓ : Level} {A : Type ℓ} → (A → ⊥) → A ≃ Fin 0
  empty-equiv notA = isoToEquiv (iso (Empty.rec ∘ notA) (λ ()) (λ ())
    (λ a → Empty.rec (notA a)))
  finiteSum-empty : {ℓ : Level} {A : Type ℓ} (p : isFinSet A)
    → (A → ⊥) → (f : A → M) → finiteSum p f ≡ ε
  finiteSum-empty p notA f =
    FS.weightedSum-witness-independent C r p (0 , ∣ empty-equiv notA ∣₁) f

  finiteSum-singleton : {ℓ : Level} {A : Type ℓ} (p : isFinSet A)
    → (c : isContr A) (f : A → M) → finiteSum p f ≡ f (fst c)
  finiteSum-singleton p c f = finiteSum-ext p f (λ _ → f (fst c))
    (λ x → cong f (sym (snd c x)))
    ∙ finiteSum-const p (f (fst c))
    ∙ cong (λ n → FS.repeat C n (f (fst c))) (isContr→card≡1 (_ , p) c)
    ∙ ·IdR (f (fst c))
