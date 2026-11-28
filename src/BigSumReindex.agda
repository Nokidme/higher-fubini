{-# OPTIONS --cubical --safe #-}
module BigSumReindex where
-- A constructive finite-complement induction for the concrete library fold.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv renaming (_∙ₑ_ to _⋆_)
open import Cubical.Foundations.Isomorphism using (isoToEquiv ; iso)
open import Cubical.Foundations.Function
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Relation.Nullary.Properties using (isProp¬)
open import Cubical.Data.FinData.Base renaming (Fin to FinD ; zero to fzero ; suc to fsuc)
open import Cubical.Data.FinData.Properties using (znots ; snotz ; injSucFin)
open import Cubical.Data.SumFin as SumFin using (Fin)
open import Cubical.Data.Fin as DataFin using (FinData≃Fin)
open import Cubical.Algebra.Monoid.BigOp
open import Cubical.Algebra.CommMonoid.Base
open import FiniteSums

delete : {n : ℕ} (a : FinD (suc n)) → FinD n → FinD (suc n)
delete fzero i = fsuc i
delete {suc n} (fsuc a) fzero = fzero
delete {suc n} (fsuc a) (fsuc i) = fsuc (delete a i)
punch : {n : ℕ} (a b : FinD (suc n)) → ¬ a ≡ b → FinD n
punch {zero} fzero fzero a≢b = ⊥.rec (a≢b refl)
punch {suc n} fzero fzero a≢b = ⊥.rec (a≢b refl)
punch {suc n} fzero (fsuc b) _ = b
punch {suc n} (fsuc a) fzero _ = fzero
punch {suc n} (fsuc a) (fsuc b) a≢b = fsuc (punch a b (λ p → a≢b (cong fsuc p)))
punch-cong : {n : ℕ} (a b : FinD (suc n)) → (p q : ¬ a ≡ b) → punch a b p ≡ punch a b q
punch-cong a b p q = cong (punch a b) (isProp¬ (a ≡ b) p q)
delete-not : {n : ℕ} (a : FinD (suc n)) (i : FinD n) → ¬ a ≡ delete a i
delete-not {zero} fzero ()
delete-not {suc n} fzero i = znots
delete-not {suc n} (fsuc a) fzero = snotz
delete-not {suc n} (fsuc a) (fsuc i) p = delete-not a i (injSucFin p)
delete-punch : {n : ℕ} (a b : FinD (suc n)) (a≢b : ¬ a ≡ b) → delete a (punch a b a≢b) ≡ b
delete-punch {zero} fzero fzero a≢b = ⊥.rec (a≢b refl)
delete-punch {suc n} fzero fzero a≢b = ⊥.rec (a≢b refl)
delete-punch {suc n} fzero (fsuc b) _ = refl
delete-punch {suc n} (fsuc a) fzero _ = refl
delete-punch {suc n} (fsuc a) (fsuc b) a≢b = cong fsuc (delete-punch a b (λ p → a≢b (cong fsuc p)))
punch-delete : {n : ℕ} (a : FinD (suc n)) (i : FinD n) → punch a (delete a i) (delete-not a i) ≡ i
punch-delete {zero} fzero ()
punch-delete {suc n} fzero i = refl
punch-delete {suc n} (fsuc a) fzero = refl
punch-delete {suc n} (fsuc a) (fsuc i) = cong fsuc (punch-cong a (delete a i) _ (delete-not a i) ∙ punch-delete a i)
delete-inj : {n : ℕ} (a : FinD (suc n)) {i j : FinD n} → delete a i ≡ delete a j → i ≡ j
delete-inj {zero} fzero {()} {()} p
delete-inj {suc n} fzero p = injSucFin p
delete-inj {suc n} (fsuc a) {fzero} {fzero} p = refl
delete-inj {suc n} (fsuc a) {fzero} {fsuc j} p = ⊥.rec (znots p)
delete-inj {suc n} (fsuc a) {fsuc i} {fzero} p = ⊥.rec (snotz p)
delete-inj {suc n} (fsuc a) {fsuc i} {fsuc j} p = cong fsuc (delete-inj a (injSucFin p))

module _ {ℓ′ : Level} (C : CommMonoid ℓ′) where
  private
    M = C .fst
    CM = C .snd
    module M = MonoidBigOp (CommMonoid→Monoid C)
  open CommMonoidStr CM
  extract : {n : ℕ} (V : FinD (suc n) → M) (a : FinD (suc n))
    → M.bigOp V ≡ V a · M.bigOp (V ∘ delete a)
  extract {n = zero} V fzero = refl
  extract {n = suc n} V fzero = refl
  extract {n = suc n} V (fsuc a) = cong (V fzero ·_) (extract (V ∘ fsuc) a)
    ∙ ·Assoc _ _ _
    ∙ cong (λ x → x · M.bigOp ((V ∘ fsuc) ∘ delete a)) (·Comm _ _)
    ∙ sym (·Assoc _ _ _)
  fold-reindex : {n : ℕ} (V : FinD n → M) (τ : FinD n ≃ FinD n)
    → M.bigOp (V ∘ τ .fst) ≡ M.bigOp V
  fold-reindex {n = zero} V τ = refl
  fold-reindex {n = suc n} V τ =
    cong (V a ·_) (M.bigOpExt λ i → cong V (sym (delete-punch a (τ .fst (fsuc i)) (not-a i))))
    ∙ cong (V a ·_) (fold-reindex (V ∘ delete a) ρ-equiv)
    ∙ sym (extract V a)
    where
    a : FinD (suc n)
    a = τ .fst fzero
    not-a : (i : FinD n) → ¬ a ≡ τ .fst (fsuc i)
    not-a i p = znots (sym (retEq τ fzero) ∙ cong (invEq τ) p ∙ retEq τ (fsuc i))
    ρ : FinD n → FinD n
    ρ i = punch a (τ .fst (fsuc i)) (not-a i)
    not-zero : (j : FinD n) → ¬ invEq τ (delete a j) ≡ fzero
    not-zero j p = delete-not a j (sym (cong (τ .fst) p) ∙ secEq τ (delete a j))
    ρ-inv : FinD n → FinD n
    ρ-inv j = punch fzero (invEq τ (delete a j)) (λ p → not-zero j (sym p))
    ρ-delete : (i : FinD n) → delete a (ρ i) ≡ τ .fst (fsuc i)
    ρ-delete i = delete-punch a (τ .fst (fsuc i)) (not-a i)
    ρ-inv-delete : (j : FinD n) → delete fzero (ρ-inv j) ≡ invEq τ (delete a j)
    ρ-inv-delete j = delete-punch fzero (invEq τ (delete a j)) (λ p → not-zero j (sym p))
    ρ-sec : (j : FinD n) → ρ (ρ-inv j) ≡ j
    ρ-sec j = delete-inj a (ρ-delete (ρ-inv j) ∙ cong (τ .fst) (ρ-inv-delete j) ∙ secEq τ (delete a j))
    ρ-ret : (i : FinD n) → ρ-inv (ρ i) ≡ i
    ρ-ret i = injSucFin (ρ-inv-delete (ρ i) ∙ cong (invEq τ) (ρ-delete i) ∙ retEq τ (fsuc i))
    ρ-equiv : FinD n ≃ FinD n
    ρ-equiv = isoToEquiv (iso ρ ρ-inv ρ-sec ρ-ret)
  FinData≃SumFin : (n : ℕ) → FinD n ≃ SumFin.Fin n
  FinData≃SumFin n = DataFin.FinData≃Fin n ⋆ invEquiv (SumFin.SumFin≃Fin n)
  commMonoid-bigSum-reindex : FiniteSums.BigSumReindex C
  commMonoid-bigSum-reindex {n} v σ =
    M.bigOpExt (λ i → sym (cong v (secEq (FinData≃SumFin n) (σ .fst ((FinData≃SumFin n) .fst i)))))
    ∙ fold-reindex (λ i → v ((FinData≃SumFin n) .fst i))
      (FinData≃SumFin n ⋆ σ ⋆ invEquiv (FinData≃SumFin n))
