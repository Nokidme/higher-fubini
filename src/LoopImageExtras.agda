{-# OPTIONS --cubical --safe #-}
module LoopImageExtras where

-- Supplementary checked-local proofs. Their target-version replay currently
-- ends in a compiler/service disconnect, not a verified proof result.
open import LoopLiftImage using (total-loop-image≃fixed-component)
open import FundamentalImage using (class-image≃fixed-component)
open import ProjectedFundamentalImage using
  (projected-image≃left-stabilizer; projected-fundamental-image-finite)
open import LoopImageChecks using
  (identity-loop-in-image; negation-not-in-total-loop-image;
   negation-does-not-fix-component)
