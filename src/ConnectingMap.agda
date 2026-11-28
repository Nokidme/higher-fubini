{-# OPTIONS --cubical --safe #-}
module ConnectingMap where

-- Local connecting-map material for a genuine dependent sum.  The raw
-- transport boundary is recorded with its necessary `substRefl` corrections.
-- The geometric exactness theorem is parameterized by the sibling-owned
-- comparison `fiber (cong fst) refl ≃ Ω(P b₀)`, so this file neither
-- duplicates nor assumes a proof of that comparison.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
open import Cubical.HITs.PropositionalTruncation as PT using
  (∥_∥₁; ∣_∣₁; isPropPropTrunc)
import Cubical.HITs.SetTruncation as ST
import ConnectingFiber as CF

-- The direct monodromy description has no definitional refl rule in Cubical:
-- transport along refl is related to the identity by `substRefl`.  Thus a
-- 2-loop acts on `subst P refl x`, and is conjugated back to x.
module _ {ℓ ℓ' : Level} {B : Type ℓ} (P : B → Type ℓ')
  (b₀ : B) (x : P b₀) where

  RawΩ²B : Type ℓ
  RawΩ²B = refl {x = b₀} ≡ refl

  transported-2-loop : RawΩ²B → (subst P refl x ≡ subst P refl x)
  transported-2-loop α = cong (λ p → subst P p x) α

  transport-boundary : RawΩ²B → (x ≡ x)
  transport-boundary α =
    sym (substRefl {B = P} x)
      ∙ transported-2-loop α
      ∙ substRefl {B = P} x

-- The subsequent construction is the next piece of the loop fiber sequence.
-- `loop-fiber≃fiber-loop` is the exact untruncated interface expected from
-- the disjoint LoopExactness unit.
module _ {ℓ : Level} {B : Type ℓ} (P : B → Type ℓ)
  (b₀ : B) (x : P b₀) where

  E : Type ℓ
  E = Σ B P

  e₀ : E
  e₀ = b₀ , x

  ΩE : Type ℓ
  ΩE = e₀ ≡ e₀

  ΩB : Type ℓ
  ΩB = b₀ ≡ b₀

  ΩP : Type ℓ
  ΩP = x ≡ x

  Ω²B : Type ℓ
  Ω²B = refl {x = b₀} ≡ refl

  loop-projection : ΩE → ΩB
  loop-projection = cong fst

  TotalLoopFiber : Type ℓ
  TotalLoopFiber = fiber loop-projection refl

  module _ (loop-fiber≃fiber-loop : TotalLoopFiber ≃ ΩP) where

    -- Choose the map in the fiber sequence by transporting the literal first
    -- projection of the actual homotopy fiber along the supplied equivalence.
    -- This is an ordinary map, not a quotient-level construction.
    fiber-loop-inclusion : ΩP → ΩE
    fiber-loop-inclusion a = fst (invEq loop-fiber≃fiber-loop a)

    FiberOfFiberLoopInclusion : Type ℓ
    FiberOfFiberLoopInclusion = fiber fiber-loop-inclusion refl

    private
      Q : TotalLoopFiber → Type ℓ
      Q z = fst z ≡ refl

      -- Reindex the displayed fiber along the inverse equivalence.  Its
      -- source unfolds to `FiberOfFiberLoopInclusion`; its target is the
      -- fiber of the literal first projection `TotalLoopFiber → ΩE`.
      reindex-inclusion-fiber :
        FiberOfFiberLoopInclusion ≃ fiber fst refl
      reindex-inclusion-fiber =
        Σ-cong-equiv-fst (invEquiv loop-fiber≃fiber-loop)

      projection-fiber≃double-loop : fiber fst refl ≃ Ω²B
      projection-fiber≃double-loop =
        CF.fiber-homotopy-fiber-inclusion≃ loop-projection refl refl

    -- Correct untruncated formulation of the desired fiber theorem.
    fiber-fiber-loop-inclusion≃double-loop :
      FiberOfFiberLoopInclusion ≃ Ω²B
    fiber-fiber-loop-inclusion≃double-loop = compEquiv
      reindex-inclusion-fiber projection-fiber≃double-loop

    -- This connecting boundary is the inverse of the preceding actual fiber
    -- equivalence, followed by the first projection.  Therefore it comes
    -- equipped with a canonical lift, which is the needed exactness datum.
    connecting-boundary : Ω²B → ΩP
    connecting-boundary β =
      fst (invEq fiber-fiber-loop-inclusion≃double-loop β)

    connecting-boundary-lifts : (β : Ω²B)
      → fiber-loop-inclusion (connecting-boundary β) ≡ refl
    connecting-boundary-lifts β =
      snd (invEq fiber-fiber-loop-inclusion≃double-loop β)

    -- π₁ is represented by set truncation of a loop space.  Membership in an
    -- image is mere, while membership in a kernel is equality in a set.
    boundary-image : ST.∥ ΩP ∥₂ → Type ℓ
    boundary-image u =
      ∥ Σ[ β ∈ Ω²B ] ST.∣ connecting-boundary β ∣₂ ≡ u ∥₁

    boundary-image-isProp : (u : ST.∥ ΩP ∥₂) → isProp (boundary-image u)
    boundary-image-isProp u = isPropPropTrunc

    inclusion-kernel : ST.∥ ΩP ∥₂ → Type ℓ
    inclusion-kernel u =
      ST.map fiber-loop-inclusion u ≡ ST.∣ refl ∣₂

    inclusion-kernel-isProp : (u : ST.∥ ΩP ∥₂) → isProp (inclusion-kernel u)
    inclusion-kernel-isProp u = ST.isSetSetTrunc _ _

    image→kernel : (u : ST.∥ ΩP ∥₂)
      → boundary-image u → inclusion-kernel u
    image→kernel u = PT.rec (inclusion-kernel-isProp u)
      (λ { (β , p) →
        cong (ST.map fiber-loop-inclusion) (sym p)
          ∙ cong ST.∣_∣₂ (connecting-boundary-lifts β) })

    kernel→image : (u : ST.∥ ΩP ∥₂)
      → inclusion-kernel u → boundary-image u
    kernel→image = ST.elim
      (λ u → isProp→isSet (isPropΠ λ _ → boundary-image-isProp u))
      on-point
      where
      on-point : (a : ΩP) → inclusion-kernel ST.∣ a ∣₂
        → boundary-image ST.∣ a ∣₂
      on-point a k = PT.rec isPropPropTrunc from-lift
        (Iso.fun ST.PathIdTrunc₀Iso k)
        where
        from-lift : fiber-loop-inclusion a ≡ refl
          → boundary-image ST.∣ a ∣₂
        from-lift q =
          ∣ fst fiber-fiber-loop-inclusion≃double-loop (a , q)
          , cong ST.∣_∣₂ boundary-at-lift ∣₁
          where
          z : FiberOfFiberLoopInclusion
          z = a , q

          boundary-at-lift :
            connecting-boundary (fst fiber-fiber-loop-inclusion≃double-loop z)
              ≡ a
          boundary-at-lift =
            cong fst (retEq fiber-fiber-loop-inclusion≃double-loop z)

    -- Exactness at π₁(P b₀): the mere image of the connecting boundary is
    -- exactly the kernel of the fiber-loop inclusion on loop classes.
    boundary-image≃inclusion-kernel : (u : ST.∥ ΩP ∥₂)
      → boundary-image u ≃ inclusion-kernel u
    boundary-image≃inclusion-kernel u = propBiimpl→Equiv
      (boundary-image-isProp u) (inclusion-kernel-isProp u)
      (image→kernel u) (kernel→image u)

-- Remaining comparison obligation (not asserted here): calculate the path
-- relating `transport-boundary P b₀ x` to `connecting-boundary` after the
-- sibling’s concrete `loop-fiber≃fiber-loop` is installed.  That comparison
-- must explicitly use `substRefl`; no axiom, EM, or global choice is used.
