{-# OPTIONS --cubical --safe #-}
module LoopExactness where

-- Exactness at the base loop space for the projection of a genuine
-- dependent sum.  No choice principle is used: images below are always
-- propositional truncations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma.Properties using
  (ΣPathP; ΣPathTransport; ΣPathTransport≃PathΣ; ΣPathTransport→PathΣ)
open import Cubical.Functions.Fibration using (fiberCong; fiberEquiv)
open import Cubical.HITs.PropositionalTruncation as PT using
  (∥_∥₁; ∣_∣₁; isPropPropTrunc)
import Cubical.HITs.SetTruncation as ST

private
  variable
    ℓ : Level

module _ {B : Type ℓ} (P : B → Type ℓ) (b₀ : B) (x : P b₀) where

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

  loop-projection : ΩE → ΩB
  loop-projection = cong fst

  -- The transport presentation of a vertical loop.  It is the first
  -- component `refl` in the standard SigmaPathTransport characterization
  -- of paths in a dependent sum.
  fiber-loop-transport-data : ΩP → ΣPathTransport e₀ e₀
  fiber-loop-transport-data α = refl , transportRefl x ∙ α

  fiber-loop-via-transport : ΩP → ΩE
  fiber-loop-via-transport α =
    ΣPathTransport→PathΣ e₀ e₀ (fiber-loop-transport-data α)

  -- The same geometric vertical-loop construction displayed with PathP.
  -- `toPathP` converts the transport equality into the dependent second
  -- component required by ΣPathP.
  fiber-loop-PathP : (α : ΩP) → PathP (λ i → P (refl {x = b₀} i)) x x
  fiber-loop-PathP α = toPathP (transportRefl x ∙ α)

  fiber-loop-via-PathP : ΩP → ΩE
  fiber-loop-via-PathP α = ΣPathP (refl , fiber-loop-PathP α)

  ordinary-fiber-loop≃transported-loop :
    ((e₀ , refl) ≡ (e₀ , refl)) ≃
      (transport (λ _ → P b₀) x ≡ transport (λ _ → P b₀) x)
  ordinary-fiber-loop≃transported-loop = congEquiv (fiberEquiv P b₀)

  transported-loop≃fiber-loop :
    (transport (λ _ → P b₀) x ≡ transport (λ _ → P b₀) x) ≃ ΩP
  transported-loop≃fiber-loop =
    pathToEquiv (cong (λ y → y ≡ y) (transportRefl x))

  -- More generally, the homotopy fiber over a specified base loop p is the
  -- path type from its transported endpoint back to x in the fiber.  This
  -- is the form used when a nontrivial monodromy loop acts on the fiber.
  loop-fiber≃transport-path : (p : ΩB)
    → fiber loop-projection p ≃ (subst P p x ≡ x)
  loop-fiber≃transport-path p =
    compEquiv
      (pathToEquiv (fiberCong fst {a₀ = e₀} {a₁ = e₀} p))
      (compEquiv
        (congEquiv {x = (e₀ , p)} {y = (e₀ , refl)} (fiberEquiv P b₀))
        (compPathrEquiv (transportRefl x)))

  -- Genuine homotopy-fiber equivalence for Ω(Σ B P) → ΩB.  The first step
  -- is the imported SigmaPath/PathP fiber calculation; the second is the
  -- ordinary fiber equivalence for `fst`.
  loop-fiber≃fiber-loop : fiber loop-projection refl ≃ ΩP
  loop-fiber≃fiber-loop =
    compEquiv
      (pathToEquiv (fiberCong fst refl))
      (compEquiv ordinary-fiber-loop≃transported-loop
        transported-loop≃fiber-loop)

  -- We choose the inverse of the genuine fiber equivalence as the inclusion
  -- of vertical fiber loops into total loops.  This makes the inclusion an
  -- actual map into the homotopy fiber, with no section or choice involved.
  fiber-loop-inclusion : ΩP → ΩE
  fiber-loop-inclusion α = fst (invEq loop-fiber≃fiber-loop α)

  fiber-loop-projection : (α : ΩP)
    → loop-projection (fiber-loop-inclusion α) ≡ refl
  fiber-loop-projection α = snd (invEq loop-fiber≃fiber-loop α)

  fiber-loop-in-fiber : ΩP → fiber loop-projection refl
  fiber-loop-in-fiber = invEq loop-fiber≃fiber-loop

  -- The kernel on set-truncated loop classes is the fiber over the neutral
  -- base-loop class.  It is a proposition since set truncation is a set.
  loop-kernel : ST.∥ ΩE ∥₂ → Type ℓ
  loop-kernel u = ST.map loop-projection u ≡ ST.∣ refl ∣₂

  loop-kernel-isProp : (u : ST.∥ ΩE ∥₂) → isProp (loop-kernel u)
  loop-kernel-isProp u = ST.isSetSetTrunc _ _

  -- Mere image, rather than a chosen preimage, is the exactness predicate.
  fiber-loop-image : ST.∥ ΩE ∥₂ → Type ℓ
  fiber-loop-image u =
    ∥ Σ[ α ∈ ΩP ] ST.∣ fiber-loop-inclusion α ∣₂ ≡ u ∥₁

  fiber-loop-image-isProp : (u : ST.∥ ΩE ∥₂) → isProp (fiber-loop-image u)
  fiber-loop-image-isProp u = isPropPropTrunc

  fiber-loop-image→kernel : (u : ST.∥ ΩE ∥₂)
    → fiber-loop-image u → loop-kernel u
  fiber-loop-image→kernel u = PT.rec (loop-kernel-isProp u)
    (λ { (α , q) →
      cong (ST.map loop-projection) (sym q)
      ∙ cong ST.∣_∣₂ (fiber-loop-projection α) })

  kernel→fiber-loop-image : (u : ST.∥ ΩE ∥₂)
    → loop-kernel u → fiber-loop-image u
  kernel→fiber-loop-image = ST.elim
    (λ u → isProp→isSet
      (isPropΠ (λ _ → fiber-loop-image-isProp u)))
    helper
    where
    helper : (γ : ΩE)
      → loop-kernel ST.∣ γ ∣₂ → fiber-loop-image ST.∣ γ ∣₂
    helper γ k = PT.rec (fiber-loop-image-isProp ST.∣ γ ∣₂) witness
      (Iso.fun ST.PathIdTrunc₀Iso k)
      where
      witness : loop-projection γ ≡ refl
        → fiber-loop-image ST.∣ γ ∣₂
      witness q =
        let z = γ , q
            α = fst loop-fiber≃fiber-loop z
        in ∣ α , cong (λ z → ST.∣ fst z ∣₂)
              (retEq loop-fiber≃fiber-loop z) ∣₁

  -- Precise set-truncated exactness: kernel equals the mere image of the
  -- fiber-loop inclusion pointwise on total-loop components.
  loop-exactness : (u : ST.∥ ΩE ∥₂)
    → loop-kernel u ≃ fiber-loop-image u
  loop-exactness u = propBiimpl→Equiv
    (loop-kernel-isProp u)
    (fiber-loop-image-isProp u)
    (kernel→fiber-loop-image u)
    (fiber-loop-image→kernel u)
