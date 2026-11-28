{-# OPTIONS --cubical --safe #-}
module FiniteFubini where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv renaming (_∙ₑ_ to _⋆_)
open import Cubical.Foundations.Function
open import Cubical.HITs.PropositionalTruncation as Prop
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Sum as ⊎ using (rec)
open import Cubical.Data.SumFin as SumFin using (Fin ; fzero ; fsuc)
open import Cubical.Data.SumFin.Properties using (SumFin⊎≃ ; Fin→SumFin ; Fin→SumFin-fsuc)
open import Cubical.Data.Fin as DataFin using (FinData≃Fin ; Fin-fst-≡)
import Cubical.Data.FinData as FinData
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSet⊎)
open import Cubical.Algebra.Monoid.BigOp
open import Cubical.Algebra.CommMonoid.Base
open import FiniteSums

module _ {ℓ′ : Level} (C : CommMonoid ℓ′) where
  private
    variable ℓ ℓ₁ : Level
    M = C .fst
    CM = C .snd
    module M = MonoidBigOp (CommMonoid→Monoid C)
  open CommMonoidStr CM
  module FS = FiniteSums

  lift-suc : {m n : ℕ}
    → Fin m ⊎ Fin n → Fin (suc m) ⊎ Fin n
  lift-suc (⊎.inl i) = ⊎.inl (fsuc i)
  lift-suc (⊎.inr j) = ⊎.inr j

  SumFin⊎-inv-zero : {m n : ℕ}
    → invEq (SumFin⊎≃ (suc m) n) fzero ≡ ⊎.inl fzero
  SumFin⊎-inv-zero = retEq (SumFin⊎≃ _ _) (⊎.inl fzero)

  SumFin⊎-suc : {m n : ℕ} (z : Fin m ⊎ Fin n)
    → (SumFin⊎≃ (suc m) n) .fst (lift-suc z)
     ≡ fsuc ((SumFin⊎≃ m n) .fst z)
  SumFin⊎-suc (⊎.inl i) = refl
  SumFin⊎-suc (⊎.inr j) = refl

  SumFin⊎-inv-suc : {m n : ℕ} (x : Fin (m + n))
    → invEq (SumFin⊎≃ (suc m) n) (fsuc x)
     ≡ lift-suc (invEq (SumFin⊎≃ m n) x)
  SumFin⊎-inv-suc {m} {n} x =
    sym (cong (invEq (SumFin⊎≃ (suc m) n))
      (cong fsuc (secEq (SumFin⊎≃ m n) x)))
    ∙ cong (invEq (SumFin⊎≃ (suc m) n))
        (sym (SumFin⊎-suc (invEq (SumFin⊎≃ m n) x)))
    ∙ retEq (SumFin⊎≃ (suc m) n)
        (lift-suc (invEq (SumFin⊎≃ m n) x))

  FinData→Fin-suc : {n : ℕ} (x : FinData.Fin n)
    → FinData≃Fin (suc n) .fst (FinData.suc x)
     ≡ DataFin.fsuc (FinData≃Fin n .fst x)
  FinData→Fin-suc x = Fin-fst-≡ refl

  FinData→SumFin-suc : {n : ℕ} (x : FinData.Fin n)
    → Fin→SumFin (FinData≃Fin (suc n) .fst (FinData.suc x))
     ≡ fsuc (Fin→SumFin (FinData≃Fin n .fst x))
  FinData→SumFin-suc x =
    cong Fin→SumFin (FinData→Fin-suc x)
    ∙ Fin→SumFin-fsuc (FinData≃Fin _ .fst x)

  bigSum-suc : {n : ℕ} (v : Fin (suc n) → M)
    → FS.bigSum C v ≡ v fzero · FS.bigSum C (v ∘ fsuc)
  bigSum-suc v =
    cong (v fzero ·_)
      (M.bigOpExt λ x → cong v (FinData→SumFin-suc x))

  -- Canonical finite-index coproduct splitting.
  bigSum-⊎ : {m n : ℕ} (v : Fin m ⊎ Fin n → M)
    → FS.bigSum C (v ∘ invEq (SumFin⊎≃ m n))
     ≡ FS.bigSum C (λ i → v (⊎.inl i)) · FS.bigSum C (λ j → v (⊎.inr j))
  bigSum-⊎ {zero} v = sym (·IdL _)
  bigSum-⊎ {suc m} {n} v =
      bigSum-suc (v ∘ invEq (SumFin⊎≃ (suc m) n))
    ∙ cong₂ _·_ (cong v SumFin⊎-inv-zero)
        (cong (FS.bigSum C) (funExt tail))
    ∙ cong (v (⊎.inl fzero) ·_) (bigSum-⊎ v′)
    ∙ ·Assoc _ _ _
    ∙ cong (_· FS.bigSum C (λ j → v (⊎.inr j)))
        (sym (bigSum-suc (λ i → v (⊎.inl i))))
    where
    v′ : Fin m ⊎ Fin n → M
    v′ (⊎.inl i) = v (⊎.inl (fsuc i))
    v′ (⊎.inr j) = v (⊎.inr j)

    lift-suc-v′ : (z : Fin m ⊎ Fin n) → v (lift-suc z) ≡ v′ z
    lift-suc-v′ (⊎.inl i) = refl
    lift-suc-v′ (⊎.inr j) = refl

    tail : (x : Fin (m + n))
      → (v ∘ invEq (SumFin⊎≃ (suc m) n) ∘ fsuc) x
       ≡ (v′ ∘ invEq (SumFin⊎≃ m n)) x
    tail x = cong v (SumFin⊎-inv-suc x)
           ∙ lift-suc-v′ (invEq (SumFin⊎≃ m n) x)

  -- A finite coproduct is summed blockwise.  Enumeration witnesses are
  -- eliminated only into an equality of elements of the carrier set.
  weightedSum-⊎ : (r : FS.BigSumReindex C) {A : Type ℓ} {B : Type ℓ₁}
    → (p : isFinSet A) (q : isFinSet B) (f : A ⊎ B → M)
    → FS.weightedSum C r (isFinSet⊎ (A , p) (B , q)) f
     ≡ FS.weightedSum C r p (f ∘ ⊎.inl) · FS.weightedSum C r q (f ∘ ⊎.inr)
  weightedSum-⊎ r {A = A} {B = B} p q f =
    Prop.rec2 (is-set _ _)
      (λ e d →
        FS.weightedSum-witness-independent C r (isFinSet⊎ (A , p) (B , q))
          (p .fst + q .fst , ∣ (⊎.⊎-equiv e d) ⋆ SumFin⊎≃ _ _ ∣₁) f
        ∙ FS.weightedSum-β C r ((⊎.⊎-equiv e d) ⋆ SumFin⊎≃ _ _) f
        ∙ bigSum-⊎ (f ∘ invEq (⊎.⊎-equiv e d))
        ∙ cong₂ _·_
            (sym (FS.weightedSum-β C r e (f ∘ ⊎.inl))
             ∙ FS.weightedSum-witness-independent C r (p .fst , ∣ e ∣₁) p (f ∘ ⊎.inl))
            (sym (FS.weightedSum-β C r d (f ∘ ⊎.inr))
             ∙ FS.weightedSum-witness-independent C r (q .fst , ∣ d ∣₁) q (f ∘ ⊎.inr)))
      (p .snd) (q .snd)
