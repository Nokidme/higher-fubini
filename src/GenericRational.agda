{-# OPTIONS --cubical --safe #-}
module GenericRational where

-- Positivity is a mere positive-fraction representation.  Inversion is
-- constructed by elimination into a uniquely determined certified packet;
-- no rational field/inverse axiom or choice of fraction is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Order using
  (_>_; ≤-trans; ≤SumLeft; suc-≤-suc; zero-≤; <→≢)
open import Cubical.Data.NatPlusOne.Base using (ℕ₊₁; 1+_; ℕ₊₁→ℕ)
import Cubical.Data.NatPlusOne.Properties as NPO
import Cubical.Data.Int as Int
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Rationals.Base using (ℚ; [_/_]; eq/; isSetℚ; ℕ₊₁→ℤ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.PropositionalTruncation as PT
open import RationalCounting using (positive-denominator-product)
open import LocalWeightArithmetic using (positive-product)

qzero qone : ℚ
qzero = [ Int.pos 0 / 1+ 0 ]
qone = [ Int.pos 1 / 1+ 0 ]

fraction : ℕ → ℕ₊₁ → ℚ
fraction n d = [ Int.pos n / d ]

natℚ : ℕ → ℚ
natℚ n = fraction n (1+ 0)

NonNegativeRep : ℚ → Type₀
NonNegativeRep q = Σ[ n ∈ ℕ ] Σ[ d ∈ ℕ₊₁ ] q ≡ fraction n d

PositiveRep : ℚ → Type₀
PositiveRep q = Σ[ n ∈ ℕ ] Σ[ d ∈ ℕ₊₁ ] (n > 0) × (q ≡ fraction n d)

NonNegative Positive : ℚ → Type₀
NonNegative q = PT.∥ NonNegativeRep q ∥₁
Positive q = PT.∥ PositiveRep q ∥₁

isPropNonNegative : (q : ℚ) → isProp (NonNegative q)
isPropNonNegative q = PT.isPropPropTrunc

isPropPositive : (q : ℚ) → isProp (Positive q)
isPropPositive q = PT.isPropPropTrunc

positive→nonnegative : {q : ℚ} → Positive q → NonNegative q
positive→nonnegative = PT.map (λ { (n , d , np , p) → n , d , p })

natℚ-nonnegative : (n : ℕ) → NonNegative (natℚ n)
natℚ-nonnegative n = PT.∣ n , 1+ 0 , refl ∣₁

natℚ-positive : (n : ℕ) → n > 0 → Positive (natℚ n)
natℚ-positive n np = PT.∣ n , 1+ 0 , np , refl ∣₁

fraction-add : (m n : ℕ) (d e : ℕ₊₁)
  → Rat._+_ (fraction m d) (fraction n e)
    ≡ fraction (Nat._+_ (Nat._·_ m (ℕ₊₁→ℕ e)) (Nat._·_ n (ℕ₊₁→ℕ d)))
        (NPO._·₊₁_ d e)
fraction-add m n d e = cong (λ z → [ z / NPO._·₊₁_ d e ])
  (cong₂ Int._+_ (sym (Int.pos·pos m (ℕ₊₁→ℕ e)))
    (sym (Int.pos·pos n (ℕ₊₁→ℕ d)))
   ∙ sym (Int.pos+ (Nat._·_ m (ℕ₊₁→ℕ e)) (Nat._·_ n (ℕ₊₁→ℕ d))))

nonnegative-add : {q r : ℚ} → NonNegative q → NonNegative r
  → NonNegative (Rat._+_ q r)
nonnegative-add {q} {r} = PT.rec2 PT.isPropPropTrunc
  λ { (m , d , p) (n , e , t) → PT.∣
    Nat._+_ (Nat._·_ m (ℕ₊₁→ℕ e)) (Nat._·_ n (ℕ₊₁→ℕ d)) ,
    NPO._·₊₁_ d e , cong₂ Rat._+_ p t ∙ fraction-add m n d e ∣₁ }

positive-add-nonnegative : {q r : ℚ} → Positive q → NonNegative r
  → Positive (Rat._+_ q r)
positive-add-nonnegative {q} {r} = PT.rec2 PT.isPropPropTrunc
  λ { (m , d , mp , p) (n , e , t) → PT.∣
    Nat._+_ (Nat._·_ m (ℕ₊₁→ℕ e)) (Nat._·_ n (ℕ₊₁→ℕ d)) ,
    NPO._·₊₁_ d e ,
    ≤-trans (positive-product m (ℕ₊₁→ℕ e) mp (den-positive e)) ≤SumLeft ,
    cong₂ Rat._+_ p t ∙ fraction-add m n d e ∣₁ }
  where
  den-positive : (e : ℕ₊₁) → ℕ₊₁→ℕ e > 0
  den-positive (1+ e) = suc-≤-suc zero-≤

-- Unit uniqueness is ordinary commutative-monoid algebra, valid independently
-- of positivity.  It makes the target of truncation elimination a proposition.
inverse-unique : (q r s : ℚ) → Rat._·_ q r ≡ qone
  → Rat._·_ q s ≡ qone → r ≡ s
inverse-unique q r s qr qs = sym (Rat.·IdR r)
  ∙ cong (Rat._·_ r) (sym qs)
  ∙ Rat.·Assoc r q s
  ∙ cong (λ z → Rat._·_ z s) (Rat.·Comm r q ∙ qr)
  ∙ Rat.·IdL s

CertifiedInverse : ℚ → Type₀
CertifiedInverse q = Σ[ r ∈ ℚ ] (Rat._·_ q r ≡ qone) × Positive r

isPropCertifiedInverse : (q : ℚ) → isProp (CertifiedInverse q)
isPropCertifiedInverse q u v = Σ≡Prop
  (λ r → isProp× (isSetℚ _ _) (isPropPositive r))
  (inverse-unique q (fst u) (fst v) (fst (snd u)) (fst (snd v)))

fraction-inverse-law : (n : ℕ) (d : ℕ₊₁)
  → Rat._·_ (fraction (suc n) d) (fraction (ℕ₊₁→ℕ d) (1+ n)) ≡ qone
fraction-inverse-law n d = eq/ _ _
  (Int.·IdR (Int._·_ (Int.pos (suc n)) (ℕ₊₁→ℤ d))
   ∙ Int.·Comm (Int.pos (suc n)) (ℕ₊₁→ℤ d)
   ∙ sym (positive-denominator-product d (1+ n))
   ∙ sym (Int.·IdL (ℕ₊₁→ℤ (NPO._·₊₁_ d (1+ n)))))

inverse-from-representation : {q : ℚ} → PositiveRep q → CertifiedInverse q
inverse-from-representation (zero , d , np , p) = Empty.rec (<→≢ np refl)
inverse-from-representation (suc n , 1+ d , np , p) =
  fraction (suc d) (1+ n) ,
  cong (λ z → Rat._·_ z (fraction (suc d) (1+ n))) p
    ∙ fraction-inverse-law n (1+ d) ,
  PT.∣ suc d , 1+ n , suc-≤-suc zero-≤ , refl ∣₁

inverse-packet : (q : ℚ) → Positive q → CertifiedInverse q
inverse-packet q = PT.rec (isPropCertifiedInverse q) inverse-from-representation

reciprocal : (q : ℚ) → Positive q → ℚ
reciprocal q p = fst (inverse-packet q p)

reciprocal-law : (q : ℚ) (p : Positive q)
  → Rat._·_ q (reciprocal q p) ≡ qone
reciprocal-law q p = fst (snd (inverse-packet q p))

reciprocal-positive : (q : ℚ) (p : Positive q) → Positive (reciprocal q p)
reciprocal-positive q p = snd (snd (inverse-packet q p))

reciprocal-independent : (q : ℚ) (p p' : Positive q)
  → reciprocal q p ≡ reciprocal q p'
reciprocal-independent q p p' = cong (reciprocal q) (isPropPositive q p p')

reciprocal-cong : {q r : ℚ} (p : Positive q) (p' : Positive r)
  → q ≡ r → reciprocal q p ≡ reciprocal r p'
reciprocal-cong {q} {r} p p' e = inverse-unique r
  (reciprocal q p) (reciprocal r p')
  (cong (λ z → Rat._·_ z (reciprocal q p)) (sym e) ∙ reciprocal-law q p)
  (reciprocal-law r p')
