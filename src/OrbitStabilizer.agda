{-# OPTIONS --cubical --safe #-}
module OrbitStabilizer where

-- Orbit--stabilizer structure over the set of orbits.  The equality in
-- OrbitSet is proposition-valued, hence it supplies only a *mere*
-- transporter.  All eliminations of that witness below have equality-valued
-- targets; no orbit representative or global choice is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; isSetℕ; _·_)
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber; isFinSetΣ)
open import Cubical.Data.FinSet.Cardinality using
  (isInhab→card>0; sum; cardΣ; sumConst; sum≡)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetQuotients as SQ
open import Cubical.Algebra.Group.Base

open import ActionGroupoid using (Action; act; Transporter)
open import FiniteDescent using (cardOf; cardOf-equiv)
open import FiniteOrbits using
  (OrbitRel; OrbitSet; orbit-equivalence; orbits-finite; inverse-transporter)
open import FiniteTransporters using
  (transporter-finite; stabilizer-finite; stabilizer-count;
   stabilizer-positive; stabilizer-count-respects)
import ActionPaths as AP
import Outgoing as Out

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
         (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where

  private
    Sset : isSet S
    Sset = isFinSet→isSet sFin

  -- Projection to the set of connected components/orbits.
  π : S → OrbitSet α gFin sFin
  π = SQ.[_]

  -- This is the ordinary fiber of π at π x, written explicitly to keep the
  -- intended orbit-size type visible in theorem statements.
  OrbitFiber : S → Type (ℓ-max ℓG ℓS)
  OrbitFiber x = Σ[ y ∈ S ] π y ≡ π x

  orbit-fiber-finite : (x : S) → isFinSet (OrbitFiber x)
  orbit-fiber-finite x =
    isFinSetFiber (S , sFin)
      (OrbitSet α gFin sFin , orbits-finite α gFin sFin) π (π x)

  orbit-size : S → ℕ
  orbit-size x = cardOf (orbit-fiber-finite x)

  -- Every orbit fiber has its distinguished point x.
  orbit-size-positive : (x : S) → orbit-size x > 0
  orbit-size-positive x =
    isInhab→card>0 (_ , orbit-fiber-finite x) ∣ x , refl ∣₁

  -- Effectiveness of the prop-valued orbit relation identifies paths in the
  -- quotient with mere transporters.  The orientation here is chosen for
  -- later comparison with the stabilizer at x.
  orbit-fiber→mere-transporter : {x y : S}
    → π y ≡ π x → ∥ Transporter α y x ∥₁
  orbit-fiber→mere-transporter {x} {y} =
    SQ.effective (λ _ _ → isPropPropTrunc)
      (orbit-equivalence α gFin sFin) y x

  -- More structurally, the displayed quotient fiber is equivalent to the
  -- sigma type of its propositional orbit relation.  It deliberately does
  -- not turn a mere transporter into a chosen transporter.
  orbit-fiber-rel-equiv : (x : S)
    → OrbitFiber x ≃ (Σ[ y ∈ S ] OrbitRel α gFin sFin y x)
  orbit-fiber-rel-equiv x =
    Σ-cong-equiv (idEquiv S)
      (λ y → isoToEquiv
        (SQ.isEquivRel→effectiveIso
          (λ _ _ → isPropPropTrunc)
          (orbit-equivalence α gFin sFin) y x))

  -- A point of an orbit fiber gives only a mere transporter y -> x.  Since
  -- equality of natural numbers is a proposition, it can be eliminated to
  -- show that stabilizer cardinality is constant on the orbit.
  stabilizer-count-on-orbit : (x : S) (z : OrbitFiber x)
    → stabilizer-count α gFin sFin (z .fst)
    ≡ stabilizer-count α gFin sFin x
  stabilizer-count-on-orbit x (y , p) =
    PT.rec (isSetℕ _ _)
      (stabilizer-count-respects α gFin sFin y x)
      (orbit-fiber→mere-transporter {x} {y} p)

  -- The whole transporter from x to a point y in its orbit has the cardinal
  -- of Stab(x).  Again, no transporter is selected from the quotient path:
  -- its truncation is eliminated only into an equality of natural numbers.
  transporter-count-on-orbit : (x y : S) → π y ≡ π x
    → cardOf (transporter-finite α gFin sFin x y)
    ≡ stabilizer-count α gFin sFin x
  transporter-count-on-orbit x y p =
    PT.rec (isSetℕ _ _) compare
      (orbit-fiber→mere-transporter {x} {y} p)
    where
    compare : Transporter α y x
      → cardOf (transporter-finite α gFin sFin x y)
      ≡ stabilizer-count α gFin sFin x
    compare r =
      cardOf-equiv (AP.posttranslate-equiv α Sset {x = x} r)
        (transporter-finite α gFin sFin x y)
        (stabilizer-finite α gFin sFin x)

  -- The path attached to an outgoing transporter, with the orientation
  -- required by OrbitFiber.  Its inverse transporter is only truncated,
  -- because OrbitSet is the set quotient by the truncated relation.
  transporter→orbit-path : {x y : S} → Transporter α x y → π y ≡ π x
  transporter→orbit-path {x} {y} t =
    SQ.eq/ y x ∣ inverse-transporter α gFin sFin t ∣₁

  -- Adding the proposition-valued assertion that y lies in x's orbit does
  -- not change the total type of outgoing transporters.  This is the part
  -- of the construction that does not require any choice.
  transporters-to-orbit-fiber-iso : (x : S)
    → Iso (Σ[ y ∈ S ] Transporter α x y)
          (Σ[ z ∈ OrbitFiber x ] Transporter α x (z .fst))
  Iso.fun (transporters-to-orbit-fiber-iso x) (y , t) =
    (y , transporter→orbit-path t) , t
  Iso.inv (transporters-to-orbit-fiber-iso x) ((y , p) , t) = y , t
  Iso.rightInv (transporters-to-orbit-fiber-iso x) ((y , p) , t) i =
    (y , orbit-path i) , t
    where
    orbit-path : transporter→orbit-path t ≡ p
    orbit-path = isFinSet→isSet (orbits-finite α gFin sFin)
      (π y) (π x) (transporter→orbit-path t) p
  Iso.leftInv (transporters-to-orbit-fiber-iso x) (y , t) = refl

  orbit-fiber-finset : (x : S) → FinSet (ℓ-max ℓG ℓS)
  orbit-fiber-finset x = OrbitFiber x , orbit-fiber-finite x

  outgoing-transporters-finite : (x : S)
    → isFinSet (Σ[ y ∈ S ] Transporter α x y)
  outgoing-transporters-finite x =
    isFinSetΣ (S , sFin)
      (λ y → Transporter α x y , transporter-finite α gFin sFin x y)

  orbit-transporters-finite : (x : S)
    → isFinSet (Σ[ z ∈ OrbitFiber x ] Transporter α x (z .fst))
  orbit-transporters-finite x =
    isFinSetΣ (OrbitFiber x , orbit-fiber-finite x)
      (λ z → Transporter α x (z .fst) ,
        transporter-finite α gFin sFin x (z .fst))

  -- This cardinal equality uses only the canonical outgoing equivalence and
  -- the proposition-valued orbit-membership proof; it has no choice step.
  group-card-orbit-transporters : (x : S)
    → cardOf gFin
    ≡ cardOf (orbit-transporters-finite x)
  group-card-orbit-transporters x =
    cardOf-equiv (Out.outgoing-equiv (act α) x)
      gFin (outgoing-transporters-finite x)
    ∙ cardOf-equiv (isoToEquiv (transporters-to-orbit-fiber-iso x))
      (outgoing-transporters-finite x) (orbit-transporters-finite x)

  -- The cardinality of the group is the finite sum of transporter
  -- cardinalities over the actual fiber of π.
  group-card-orbit-transporter-sum : (x : S)
    → cardOf gFin
    ≡ sum (orbit-fiber-finset x)
        (λ z → cardOf (transporter-finite α gFin sFin x (z .fst)))
  group-card-orbit-transporter-sum x =
    group-card-orbit-transporters x
    ∙ cardΣ (orbit-fiber-finset x)
        (λ z → Transporter α x (z .fst) ,
          transporter-finite α gFin sFin x (z .fst))

  -- Replacing each transporter cardinal by the stabilizer cardinal is valid
  -- because its only input is the mere transporter supplied by z.snd, and
  -- the target equality is a proposition.
  group-card-orbit-stabilizer-sum : (x : S)
    → cardOf gFin
    ≡ sum (orbit-fiber-finset x)
        (λ z → stabilizer-count α gFin sFin (z .fst))
  group-card-orbit-stabilizer-sum x =
    group-card-orbit-transporter-sum x
    ∙ sum≡ (orbit-fiber-finset x)
        (λ z → cardOf (transporter-finite α gFin sFin x (z .fst)))
        (λ z → stabilizer-count α gFin sFin (z .fst))
        (λ z → transporter-count-on-orbit x (z .fst) (z .snd)
          ∙ sym (stabilizer-count-on-orbit x z))

  -- Constancy of stabilizer cardinality on the orbit reduces the finite sum
  -- to the familiar product formulation of orbit--stabilizer.
  group-card-orbit-stabilizer : (x : S)
    → cardOf gFin
    ≡ orbit-size x · stabilizer-count α gFin sFin x
  group-card-orbit-stabilizer x =
    group-card-orbit-stabilizer-sum x
    ∙ sumConst (orbit-fiber-finset x)
        (λ z → stabilizer-count α gFin sFin (z .fst))
        (stabilizer-count α gFin sFin x)
        (stabilizer-count-on-orbit x)
    ∙ ·-comm (stabilizer-count α gFin sFin x) (orbit-size x)

  -- Parent-facing orientation for use in quotient-descended orbit weights.
  orbit-stabilizer-count : (x : S)
    → orbit-size x · stabilizer-count α gFin sFin x
    ≡ fst gFin
  orbit-stabilizer-count x = sym (group-card-orbit-stabilizer x)
