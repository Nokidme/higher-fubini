{-# OPTIONS --cubical --safe #-}
module RationalCounting where

-- Rational arithmetic here is deliberately based on the library's original
-- set-quotient representation, rather than on MoreRationals.QuoQ.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; _·_)
open import Cubical.Data.Nat.Order using (_>_ ; <→≢)
open import Cubical.Data.Nat.Properties using (·-identityˡ)
open import Cubical.Data.NatPlusOne.Base using (ℕ₊₁ ; 1+_ ; ℕ₊₁→ℕ)
open import Cubical.Data.NatPlusOne.Properties using (_·₊₁_)
open import Cubical.Data.Int as ℤ using (ℤ ; pos)
open import Cubical.Data.Rationals.Base using (ℚ ; [_/_] ; eq/ ; ℕ₊₁→ℤ)
open import Cubical.Data.Rationals.Properties as ℚ using ()

open import FiniteGroupoid using (positive-denominator)
open import GroupoidCardinality using (ℚAdd)
import FiniteSums as FS

-- The positive denominator used by finite-groupoid cardinality, viewed as
-- the corresponding natural number, is the natural with which it started.
positive-denominator-value : (d : ℕ) (d>0 : d > 0)
  → ℕ₊₁→ℕ (positive-denominator d d>0) ≡ d
positive-denominator-value zero d>0 = Empty.rec (<→≢ d>0 refl)
positive-denominator-value (suc d) d>0 = refl

-- Multiplication of positive denominators, transported to integers.
positive-denominator-product : (a b : ℕ₊₁)
  → ℕ₊₁→ℤ (a ·₊₁ b) ≡ ℕ₊₁→ℤ a ℤ.· ℕ₊₁→ℤ b
positive-denominator-product (1+ a) (1+ b) = ℤ.pos·pos (suc a) (suc b)

-- The rational count with a strictly positive natural denominator.
r : (n d : ℕ) → d > 0 → ℚ
r n d d>0 = [ pos n / positive-denominator d d>0 ]

r-zero : (d : ℕ) (d>0 : d > 0) → r 0 d d>0 ≡ [ pos 0 / 1+ 0 ]
r-zero d d>0 =
  eq/ (pos 0 , positive-denominator d d>0) (pos 0 , 1+ 0)
    (ℤ.·AnnihilL (ℕ₊₁→ℤ (1+ 0))
     ∙ sym (ℤ.·AnnihilL (ℕ₊₁→ℤ (positive-denominator d d>0))))

-- This is the cross-multiplication/cancellation principle in the concrete
-- quotient presentation of Cubical.Data.Rationals.Base.
r-cross-multiply : (m n d e : ℕ) (d>0 : d > 0) (e>0 : e > 0)
  → m · e ≡ n · d → r m d d>0 ≡ r n e e>0
r-cross-multiply m n d e d>0 e>0 p =
  eq/ (pos m , positive-denominator d d>0)
      (pos n , positive-denominator e e>0)
    (cong (pos m ℤ.·_) (cong pos (positive-denominator-value e e>0))
     ∙ sym (ℤ.pos·pos m e)
     ∙ cong pos p
     ∙ ℤ.pos·pos n d
     ∙ cong (pos n ℤ.·_) (sym (cong pos (positive-denominator-value d d>0))))

-- Addition with a shared positive denominator.
r-add : (m n d : ℕ) (d>0 : d > 0)
  → ℚ._+_ (r m d d>0) (r n d d>0) ≡ r (m + n) d d>0
r-add m n d d>0 =
  eq/ (pos m ℤ.· den ℤ.+ pos n ℤ.· den , den₊ ·₊₁ den₊)
      (pos (m + n) , den₊)
    (ℤ.·DistL+ (pos m ℤ.· den) (pos n ℤ.· den) den
     ∙ cong₂ ℤ._+_
         (sym (ℤ.·Assoc (pos m) den den)
          ∙ cong (pos m ℤ.·_) (sym (positive-denominator-product den₊ den₊)))
         (sym (ℤ.·Assoc (pos n) den den)
         ∙ cong (pos n ℤ.·_) (sym (positive-denominator-product den₊ den₊)))
     ∙ sym (ℤ.·DistL+ (pos m) (pos n) (ℕ₊₁→ℤ (den₊ ·₊₁ den₊)))
     ∙ cong (λ z → z ℤ.· ℕ₊₁→ℤ (den₊ ·₊₁ den₊)) (sym (ℤ.pos+ m n)))
  where
  den₊ : ℕ₊₁
  den₊ = positive-denominator d d>0

  den : ℤ
  den = ℕ₊₁→ℤ den₊

-- Repeating the reciprocal d exactly n times in the additive rational monoid
-- gives n/d.
repeat-reciprocal : (n d : ℕ) (d>0 : d > 0)
  → FS.repeat ℚAdd n (r 1 d d>0) ≡ r n d d>0
repeat-reciprocal zero d d>0 = sym (r-zero d d>0)
repeat-reciprocal (suc n) d d>0 =
  cong (ℚ._+_ (r 1 d d>0)) (repeat-reciprocal n d d>0)
  ∙ r-add 1 n d d>0

-- The rational algebraic step used in orbit--stabilizer: from o * s = g,
-- with positive s and g, conclude o/g = 1/s.
orbit-stabilizer-ratio : (o s g : ℕ) (s>0 : s > 0) (g>0 : g > 0)
  → o · s ≡ g → r o g g>0 ≡ r 1 s s>0
orbit-stabilizer-ratio o s g s>0 g>0 os≡g =
  r-cross-multiply o 1 g s g>0 s>0
    (os≡g ∙ sym (·-identityˡ g))
