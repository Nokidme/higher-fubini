{-# OPTIONS --cubical --safe #-}
module FiniteSums where
-- Until instantiated, BigSumReindex is an explicit theorem input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv renaming (_∙ₑ_ to _⋆_)
open import Cubical.Foundations.Function
open import Cubical.HITs.PropositionalTruncation as Prop
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.SumFin as SumFin using (Fin)
open import Cubical.Data.Fin as DataFin using (FinData≃Fin)
open import Cubical.Data.FinSet.Base using (isFinSet ; isPropIsFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Algebra.Monoid.BigOp
open import Cubical.Algebra.CommMonoid.Base
module _ {ℓ′ : Level} (C : CommMonoid ℓ′) where
  private
    variable ℓ : Level
    M = C .fst
    CM = C .snd
    module M = MonoidBigOp (CommMonoid→Monoid C)
  open CommMonoidStr CM
  bigSum : {n : ℕ} → (SumFin.Fin n → M) → M
  bigSum {n} v = M.bigOp (v ∘ SumFin.Fin→SumFin ∘ FinData≃Fin n .fst)
  BigSumReindex : Type ℓ′
  BigSumReindex = ∀ {n} (v : SumFin.Fin n → M) (σ : SumFin.Fin n ≃ SumFin.Fin n)
    → bigSum (v ∘ σ .fst) ≡ bigSum v
  enumSum : {A : Type ℓ} {n : ℕ} → (A → M) → A ≃ SumFin.Fin n → M
  enumSum f e = bigSum (f ∘ invEq e)
  enum-independent : (r : BigSumReindex) {A : Type ℓ} (f : A → M)
    → {n : ℕ} (e d : A ≃ SumFin.Fin n) → enumSum f d ≡ enumSum f e
  enum-independent r f e d =
    sym (cong bigSum (funExt λ i → cong f (retEq e (invEq d i))))
    ∙ r (f ∘ invEq e) (invEquiv d ⋆ e)
  weightedSum : (r : BigSumReindex) {A : Type ℓ} → isFinSet A → (A → M) → M
  weightedSum r (n , es) f = Prop.rec→Set is-set (λ e → enumSum f e)
    (λ e d → sym (enum-independent r f e d)) es
  weightedSum-β : (r : BigSumReindex) {A : Type ℓ} {n : ℕ}
    → (e : A ≃ SumFin.Fin n) (f : A → M)
    → weightedSum r (n , ∣ e ∣₁) f ≡ enumSum f e
  weightedSum-β r e f = refl
  weightedSum-witness-independent : (r : BigSumReindex) {A : Type ℓ}
    → (p q : isFinSet A) (f : A → M) → weightedSum r p f ≡ weightedSum r q f
  weightedSum-witness-independent r p q f =
    cong (λ h → weightedSum r h f) (isPropIsFinSet p q)
  inverse-composite : {A : Type ℓ} {B : Type ℓ} {n : ℕ}
    → (e : A ≃ B) (a : A ≃ SumFin.Fin n) (i : SumFin.Fin n)
    → invEq (invEquiv e ⋆ a) i ≡ e .fst (invEq a i)
  inverse-composite e a i =
    cong (invEq (invEquiv e ⋆ a)) (sym p)
    ∙ retEq (invEquiv e ⋆ a) (e .fst (invEq a i))
    where
    p : (invEquiv e ⋆ a) .fst (e .fst (invEq a i)) ≡ i
    p = cong (a .fst) (retEq e (invEq a i)) ∙ secEq a i
  enumSum-equiv : {A : Type ℓ} {B : Type ℓ} {n : ℕ}
    → (e : A ≃ B) (a : A ≃ SumFin.Fin n) (f : B → M)
    → enumSum f (invEquiv e ⋆ a) ≡ enumSum (f ∘ e .fst) a
  enumSum-equiv e a f = cong bigSum (funExt λ i → cong f (inverse-composite e a i))
  weightedSum-equiv : (r : BigSumReindex) {A : Type ℓ} {B : Type ℓ} {n : ℕ}
    → (e : A ≃ B) (a : A ≃ SumFin.Fin n) (f : B → M)
    → weightedSum r (n , ∣ invEquiv e ⋆ a ∣₁) f
     ≡ weightedSum r (n , ∣ a ∣₁) (f ∘ e .fst)
  weightedSum-equiv r e a f = enumSum-equiv e a f
  weightedSum-equiv-finset : (r : BigSumReindex) {A : Type ℓ} {B : Type ℓ}
    → (e : A ≃ B) (p : isFinSet A) (f : B → M)
    → weightedSum r (EquivPresIsFinSet e p) f ≡ weightedSum r p (f ∘ e .fst)
  weightedSum-equiv-finset r {A = A} e p f = Prop.rec (is-set _ _) go (p .snd)
    where
    go : (a : A ≃ SumFin.Fin (p .fst))
      → weightedSum r (EquivPresIsFinSet e p) f ≡ weightedSum r p (f ∘ e .fst)
    go a = weightedSum-witness-independent r (EquivPresIsFinSet e p)
      (p .fst , ∣ invEquiv e ⋆ a ∣₁) f
      ∙ weightedSum-equiv r e a f
      ∙ sym (weightedSum-witness-independent r p (p .fst , ∣ a ∣₁) (f ∘ e .fst))
  repeat : ℕ → M → M
  repeat zero x = ε
  repeat (suc n) x = x · repeat n x
  bigSum-const : (n : ℕ) (x : M) → bigSum {n} (λ _ → x) ≡ repeat n x
  bigSum-const zero x = refl
  bigSum-const (suc n) x = cong (x ·_) (bigSum-const n x)
  bigSum-unit : (n : ℕ) → bigSum {n} (λ _ → ε) ≡ ε
  bigSum-unit n = M.bigOpε n
