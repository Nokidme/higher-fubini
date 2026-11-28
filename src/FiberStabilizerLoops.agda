{-# OPTIONS --cubical --safe #-}
module FiberStabilizerLoops where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.Path using (symIso)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Functions.Fibration using (fiberCong; totalEquiv)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.SetTruncation.Fibers using (∣transport∣)

module _ {ℓ : Level} {E X : Type ℓ} (f : E → X) where

  -- No finiteness or numerical law occurs in this geometric equivalence.
  untruncated-stabilizer≃loops : (t : E) (x : X) (p : f t ≡ x)
    → (Σ[ s ∈ x ≡ x ]
        Path (fiber f x) (t , p ∙ sym s) (t , p)) ≃ (t ≡ t)
  untruncated-stabilizer≃loops t x p = J
    (λ z q → (Σ[ s ∈ z ≡ z ]
      Path (fiber f z) (t , q ∙ sym s) (t , q)) ≃ (t ≡ t))
    base p
    where
    base : (Σ[ s ∈ f t ≡ f t ]
      Path (fiber f (f t)) (t , refl ∙ sym s) (t , refl)) ≃ (t ≡ t)
    base = compEquiv
      (Σ-cong-equiv-snd (λ s → compEquiv
        (pathToEquiv (cong (λ q → Path (fiber f (f t)) (t , q) (t , refl))
          (sym (lUnit (sym s)))))
        (invEquiv (pathToEquiv (fiberCong f {a₀ = t} {a₁ = t} (sym s))))))
      (compEquiv (Σ-cong-equiv-fst (isoToEquiv symIso))
        (invEquiv (totalEquiv (λ (q : t ≡ t) → cong f q))))

  RawStabilizer : (x : X) → ST.∥ fiber f x ∥₂ → Type ℓ
  RawStabilizer x a = Σ[ g ∈ ST.∥ x ≡ x ∥₂ ]
    ∣transport∣ f x (ST.map sym g) a ≡ a

  abstract
    fiber-stabilizer≃loops : (groupoid-X : isGroupoid X)
      (x : X) (fiber-set : isSet (fiber f x)) (a : fiber f x)
      → RawStabilizer x ST.∣ a ∣₂ ≃ (fst a ≡ fst a)
    fiber-stabilizer≃loops groupoid-X x fiber-set a = compEquiv
      (invEquiv (Σ-cong-equiv-fst
        (invEquiv (ST.setTruncIdempotent≃ (groupoid-X x x)))))
      (compEquiv
        (Σ-cong-equiv-snd (λ s → congEquiv
          (ST.setTruncIdempotent≃ fiber-set)))
        (untruncated-stabilizer≃loops (fst a) x (snd a)))
