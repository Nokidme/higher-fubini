{-# OPTIONS --cubical --safe #-}
module LoopLiftCounting where

-- Direct, local counting input for the higher-fibration calculation.
--
-- The only hcard3 dependency is FiniteHomSpaces, whose finite-hom-space
-- theorem is part of the stable main graph.  In particular, this module does
-- not import LoopLiftImage, FundamentalImage, ProjectedFundamentalImage, or
-- LoopImageExtras.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using
  (_≃_; compEquiv; invEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isPropΠ; isSetΠ)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (rCancel; symInvo)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; isSetℕ; _·_)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Empty.Properties using (uninhabEquiv)
open import Cubical.Data.SumFin using (Fin)
open import Cubical.Data.FinSet.Base using
  (FinSet; isFinSet; isFinSet→isSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Constructors using
  (isFinSet≡; isFinSetΣ; isFinSet×)
open import Cubical.Data.FinSet.Cardinality using (isEmpty→card≡0)
open import Cubical.Data.FinSet.Properties using
  (EquivPresIsFinSet; isFinSet→Discrete; isFinSetFin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sigma.Properties using
  (ΣPathP; Σ≡Prop; Σ-cong-equiv-snd; Σ-assoc-≃)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.FinSet.Cardinality as NC

open import FiniteDescent using (cardOf; cardOf-equiv)
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size)
open import TwoFinite using (PiFinite2)
open import MonodromyAction using
  (LoopClasses; component-action; fundamental-group-finite)
open import ActionGroupoid using (act)
import FiniteHomSpaces as FH
import FiniteTransporters as FT

------------------------------------------------------------------------
-- A finite groupoid has hom-cardinality equal to the target automorphism
-- cardinality precisely on a common component, and zero off that component.
--
-- The positive branch descends only the *proposition* that the two natural
-- numbers agree from the merely existing connecting path.  It never chooses
-- a connecting path.

module _ {ℓ : Level} {X : Type ℓ} (Xfin : PiFiniteGroupoid X) where

  hom-finite : (u v : X) → isFinSet (u ≡ v)
  hom-finite = FH.finite-hom-space Xfin

  hom-count : X → X → ℕ
  hom-count u v = cardOf (hom-finite u v)

  hom-count-zero-off-component : (u v : X)
    → (ST.∣ u ∣₂ ≡ ST.∣ v ∣₂ → ⊥)
    → hom-count u v ≡ 0
  hom-count-zero-off-component u v different =
    isEmpty→card≡0 (_ , hom-finite u v)
      (λ p → different (cong ST.∣_∣₂ p))

  hom-count-target-loop-on-component : (u v : X)
    → ST.∣ u ∣₂ ≡ ST.∣ v ∣₂
    → hom-count u v ≡ loop-size Xfin v
  hom-count-target-loop-on-component u v same =
    PT.rec (isSetℕ _ _)
      (λ p → cardOf-equiv (compPathlEquiv (sym p))
        (hom-finite u v) (PiFiniteGroupoid.finite-loops Xfin v))
      (Iso.fun ST.PathIdTrunc₀Iso same)

------------------------------------------------------------------------
-- Actual transport lifts at a fixed total point.

module _ {ℓ : Level} {B : Type ℓ} (base-finite : PiFinite2 B)
  (P : B → Type ℓ) (fiber-finite : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  private
    C : B → Type ℓ
    C y = ST.∥ P y ∥₂

    z : C b
    z = ST.∣ x ∣₂

    α = component-action P fiber-finite b
    gf = fundamental-group-finite P fiber-finite b base-finite
    sf = PiFiniteGroupoid.finite-components (fiber-finite b)

  -- The literal lift type over an actual base loop.  Its finiteness comes
  -- from the stable all-hom-space theorem, rather than from a chosen lift.
  LoopLift : (b ≡ b) → Type ℓ
  LoopLift p = subst P p x ≡ x

  loop-lift-finite : (p : b ≡ b) → isFinSet (LoopLift p)
  loop-lift-finite p = FH.finite-hom-space (fiber-finite b) (subst P p x) x

  loop-lift-count : (p : b ≡ b) → ℕ
  loop-lift-count p = cardOf (loop-lift-finite p)

  -- The count descends to the actual set of base-loop classes because ℕ is a
  -- set.  The definition is independent of a representative by construction.
  loop-lift-count-class : LoopClasses b → ℕ
  loop-lift-count-class = ST.rec isSetℕ loop-lift-count

  loop-lift-count-class-β : (p : b ≡ b)
    → loop-lift-count-class ST.∣ p ∣₂ ≡ loop-lift-count p
  loop-lift-count-class-β p = refl

  -- Transporting a point and then taking its component agrees with transport
  -- on the component set.  This small direct helper replaces all use of the
  -- optional image modules.
  component-transport-point : (p : b ≡ b)
    → subst C p z ≡ ST.∣ subst P p x ∣₂
  component-transport-point p =
    J (λ c q → subst C q z ≡ ST.∣ subst P q x ∣₂)
      (substRefl {B = C} z
        ∙ cong ST.∣_∣₂ (sym (substRefl {B = P} x))) p

  forward-fixed : (p : b ≡ b) → Type ℓ
  forward-fixed p = subst C p z ≡ z

  -- The already established action is left action by inverse transport.
  -- These maps relate its fixed-point predicate to forward transport without
  -- choosing a base path or a component representative.
  forward-fixed→action-fixed : (p : b ≡ b)
    → forward-fixed p → act α (ST.∣ p ∣₂) z ≡ z
  forward-fixed→action-fixed p h =
    cong (subst C (sym p)) (sym h)
      ∙ sym (substComposite C p (sym p) z)
      ∙ cong (λ q → subst C q z) (rCancel p)
      ∙ substRefl {B = C} z

  action-fixed→forward-fixed : (p : b ≡ b)
    → act α (ST.∣ p ∣₂) z ≡ z → forward-fixed p
  action-fixed→forward-fixed p h =
    cong (λ q → subst C q z) (sym (symInvo p))
      ∙ forward-fixed→action-fixed (sym p) h

  loop-lift-component : (p : b ≡ b) → Type ℓ
  loop-lift-component p = ST.∣ subst P p x ∣₂ ≡ ST.∣ x ∣₂

  action-fixed→loop-lift-component : (p : b ≡ b)
    → act α (ST.∣ p ∣₂) z ≡ z → loop-lift-component p
  action-fixed→loop-lift-component p h =
    sym (component-transport-point p) ∙ action-fixed→forward-fixed p h

  loop-lift-component→action-fixed : (p : b ≡ b)
    → loop-lift-component p → act α (ST.∣ p ∣₂) z ≡ z
  loop-lift-component→action-fixed p h =
    forward-fixed→action-fixed p (component-transport-point p ∙ h)

  -- The required local quantitative dichotomy.  If inverse monodromy fixes
  -- the component of x, the actual lift hom-space has exactly the order of
  -- the loop group of the fiber at x.  If it moves that component, it is
  -- empty and therefore has cardinality zero.
  loop-lift-count-when-action-fixes : (p : b ≡ b)
    → act α (ST.∣ p ∣₂) z ≡ z
    → loop-lift-count p ≡ loop-size (fiber-finite b) x
  loop-lift-count-when-action-fixes p fixed =
    hom-count-target-loop-on-component (fiber-finite b) (subst P p x) x
      (action-fixed→loop-lift-component p fixed)

  loop-lift-count-when-action-moves : (p : b ≡ b)
    → (act α (ST.∣ p ∣₂) z ≡ z → ⊥)
    → loop-lift-count p ≡ 0
  loop-lift-count-when-action-moves p moves =
    hom-count-zero-off-component (fiber-finite b) (subst P p x) x
      (λ same → moves (loop-lift-component→action-fixed p same))

  -- The fixed predicate itself is a finite proposition over each finite loop
  -- class.  Together with the two preceding count formulas this is the exact
  -- pointwise input for the finite-support partition/sigma-cardinality step.
  action-fixed-finite : (g : LoopClasses b) → isFinSet (act α g z ≡ z)
  action-fixed-finite g = isFinSet≡ (C b , sf) (act α g z) z

  action-fixed-isProp : (g : LoopClasses b) → isProp (act α g z ≡ z)
  action-fixed-isProp g = isFinSet→isSet sf (act α g z) z

  action-fixed-dec : (g : LoopClasses b) → Dec (act α g z ≡ z)
  action-fixed-dec g = isFinSet→Discrete sf (act α g z) z

  -- The raw pointwise alternatives above descend over loop classes.  Their
  -- motives are equality-valued, hence this set-truncation elimination uses
  -- no selected representative of a class.
  class-count-when-action-fixes : (g : LoopClasses b)
    → act α g z ≡ z
    → loop-lift-count-class g ≡ loop-size (fiber-finite b) x
  class-count-when-action-fixes = ST.elim
    (λ g → isSetΠ (λ _ → isProp→isSet (isSetℕ _ _)))
    (λ p fixed → loop-lift-count-when-action-fixes p fixed)

  class-count-when-action-moves : (g : LoopClasses b)
    → (act α g z ≡ z → ⊥)
    → loop-lift-count-class g ≡ 0
  class-count-when-action-moves = ST.elim
    (λ g → isSetΠ (λ _ → isProp→isSet (isSetℕ _ _)))
    (λ p moves → loop-lift-count-when-action-moves p moves)

  LoopClassFinSet : FinSet ℓ
  LoopClassFinSet = LoopClasses b , gf

  -- This is definitionally the existing left stabilizer for the inverse
  -- convention `component-action`: a class together with the proof that it
  -- fixes the component of x.
  FixedSupport : Type ℓ
  FixedSupport = Σ[ g ∈ LoopClasses b ] act α g z ≡ z

  fixed-support-finite : isFinSet FixedSupport
  fixed-support-finite = FT.stabilizer-finite α gf sf z

  fixed-support-count : ℕ
  fixed-support-count = cardOf fixed-support-finite

  fixed-support-count≡stabilizer-count : fixed-support-count
    ≡ FT.stabilizer-count α gf sf z
  fixed-support-count≡stabilizer-count = refl

  -- Summing finite cardinalities is implemented by the pinned library as the
  -- cardinality of this finite sigma.  It is deliberately a sigma over actual
  -- loop *classes*, not an enumeration or a chosen path in B.
  LoopLiftCountTotal : Type ℓ
  LoopLiftCountTotal = Σ[ g ∈ LoopClasses b ] Fin (loop-lift-count-class g)

  loop-lift-count-total-finite : isFinSet LoopLiftCountTotal
  loop-lift-count-total-finite = isFinSetΣ LoopClassFinSet
    (λ g → Fin (loop-lift-count-class g) , isFinSetFin)

  private
    n : ℕ
    n = loop-size (fiber-finite b) x

  -- A direct finite-support partition.  In the fixed branch the finite lift
  -- cardinal is n.  In the moving branch its finite set is Fin 0, hence
  -- empty.  This is where the exact inverse-action convention is used.
  pointwise-support-equiv : (g : LoopClasses b)
    → Fin (loop-lift-count-class g)
      ≃ ((act α g z ≡ z) × Fin n)
  pointwise-support-equiv g with action-fixed-dec g
  ... | yes q = isoToEquiv (iso forward backward right-inverse left-inverse)
    where
    e : Fin (loop-lift-count-class g) ≃ Fin n
    e = pathToEquiv (cong Fin (class-count-when-action-fixes g q))

    forward : Fin (loop-lift-count-class g)
      → (act α g z ≡ z) × Fin n
    forward j = q , e .fst j

    backward : (act α g z ≡ z) × Fin n
      → Fin (loop-lift-count-class g)
    backward (_ , k) = invEq e k

    right-inverse : (v : (act α g z ≡ z) × Fin n)
      → forward (backward v) ≡ v
    right-inverse (q' , k) =
      ΣPathP (action-fixed-isProp g q q' , secEq e k)

    left-inverse : (j : Fin (loop-lift-count-class g))
      → backward (forward j) ≡ j
    left-inverse j = retEq e j
  ... | no moves = uninhabEquiv
    (λ j → subst Fin (class-count-when-action-moves g moves) j)
    (λ { (q , _) → moves q })

  loop-lift-support-partition : LoopLiftCountTotal ≃ FixedSupport × Fin n
  loop-lift-support-partition =
    compEquiv (Σ-cong-equiv-snd pointwise-support-equiv)
      (invEquiv Σ-assoc-≃)

  support-product-finite : isFinSet (FixedSupport × Fin n)
  support-product-finite = isFinSet×
    (FixedSupport , fixed-support-finite) (Fin n , isFinSetFin)

  -- The promised quantitative local identity.  `NC.sum` is the pinned
  -- finite-set cardinal sum.  Its summand is the finite cardinality of the
  -- literal transport lift `subst P p x ≡ x`, descended to actual loop
  -- classes.  The right side is exactly the existing left stabilizer count
  -- for `component-action`, times the fiber loop size at x.
  loop-lift-cardinal-sum :
    NC.sum LoopClassFinSet loop-lift-count-class
      ≡ FT.stabilizer-count α gf sf z · loop-size (fiber-finite b) x
  loop-lift-cardinal-sum =
    sym (NC.cardΣ LoopClassFinSet
      (λ g → Fin (loop-lift-count-class g) , isFinSetFin))
    ∙ cardOf-equiv loop-lift-support-partition
      loop-lift-count-total-finite support-product-finite
