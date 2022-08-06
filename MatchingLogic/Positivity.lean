/-
  **WARNING: This file is wrong and is to be replaced with `WellFormed.lean`** 
-/
import MatchingLogic.Pattern 

set_option autoImplicit false 

namespace ML.Pattern

  /-
  (Bound) positive and negative occurrences of set variables.
  NOTE: `⋀` and `⋁` are *not* yet implemented, `(false, false)` is just a placeholder.
  TODO: Decide between the mutual definition and an equivalent non mutual version.
  The mutual version seems slower to compile, but is more readable.
-/
mutual 
  @[simp] 
  def hasPositiveOcc {𝕊} (φ : Pattern 𝕊) (i : ℕ) (depth : ℕ := 0) : Bool := 
  match φ with 
  | φ ⇒ ψ => 
    if i < depth then -- i is bound 
      hasNegativeOcc φ i depth ∨ hasPositiveOcc ψ i depth
    else 
      hasPositiveOcc φ i depth ∨ hasPositiveOcc ψ i depth
  | φ;ψ => hasPositiveOcc φ i depth ∨ hasPositiveOcc ψ i depth
  | μ φ => hasPositiveOcc φ i (depth + 1)  
  | ∃∃ φ => hasPositiveOcc φ i depth  
  | svar j => j = i ∧ i < depth
  | _ => false 

  @[simp] 
  def hasNegativeOcc {𝕊} (φ : Pattern 𝕊) (i : ℕ) (depth : ℕ := 0) : Bool := 
  match φ with 
  | φ ⇒ ψ => 
    if i < depth then -- n is bound 
      hasPositiveOcc φ i depth ∨ hasNegativeOcc ψ i depth 
    else 
      hasNegativeOcc φ i depth ∨ hasNegativeOcc ψ i depth 
  | φ;ψ => hasNegativeOcc φ i depth ∨ hasNegativeOcc ψ i depth
  | μ φ => hasNegativeOcc φ i (depth + 1) 
  | ∃∃ φ => hasNegativeOcc φ i depth  
  | _ => false
end 

/-
  Sanity checks.
-/
namespace Hidden  
  def φ₀ : Pattern Empty := μ 0𝒮 
  def φ₁ : Pattern Empty := μ (0𝒮 ⇒ ⊥)
  def φ₂ : Pattern Empty := (μ (0𝒮 ⇒ ⊥)) ⇒ ⊥
  def φ₃ : Pattern Empty := μ (μ (1𝒮 ⇒ 0𝒮))
  
  assert_eq : φ₀.hasNegativeOcc 0 = false  
  assert_eq : φ₁.hasNegativeOcc 0 = true 
  assert_eq : φ₂.hasNegativeOcc 0 = true 
  assert_eq : φ₃.hasNegativeOcc 0 = false 
  assert_eq : φ₃.hasNegativeOcc 1 = true 
end Hidden


-- @[simp] 
-- def hasPositiveNegativeOccSvar {𝕊} (φ : Pattern 𝕊) (i : ℕ) (depth : ℕ := 0) : Bool × Bool := 
-- match φ with 
-- | φ ⇒ ψ => 
--   let hφ := φ.hasPositiveNegativeOccSvar i depth 
--   let hψ := ψ.hasPositiveNegativeOccSvar i depth  
--   if i < depth then 
--     (hφ.2 ∨ hψ.1, hφ.1 ∨ hψ.2)
--   else 
--     (hφ.1 ∨ hψ.1, hφ.2 ∨ hψ.2)
-- | μ φ => φ.hasPositiveNegativeOccSvar i (depth + 1) 
-- | ∃∃ φ => φ.hasPositiveNegativeOccSvar i depth 
-- | φ;ψ => Prod.fold (.∨.) (φ.hasPositiveNegativeOccSvar i depth) (ψ.hasPositiveNegativeOccSvar i depth)
-- | svar j => (false, j = i ∧ j < depth)
-- | _ => (false, false)

-- @[simp] def hasPositiveOccSvar {𝕊} (φ : Pattern 𝕊) (n : ℕ) (depth : ℕ := 0) := Prod.fst $ φ.hasPositiveNegativeOccSvar n depth 
-- @[simp] def hasNegativeOccSvar {𝕊} (φ : Pattern 𝕊) (n : ℕ) (depth : ℕ := 0) := Prod.snd $ φ.hasPositiveNegativeOccSvar n depth

-- section 
--   variable {𝕊 : Type} (φ ψ : Pattern 𝕊) (i : ℕ) (depth : ℕ) 

--   theorem positive_occ_svar_appl : (φ ; ψ).hasPositiveOccSvar i depth ↔ φ.hasPositiveOccSvar i depth ∨ ψ.hasPositiveOccSvar i depth := by simp
--   theorem negative_occ_svar_appl : (φ ; ψ).hasNegativeOccSvar i depth ↔ φ.hasNegativeOccSvar i depth ∨ ψ.hasNegativeOccSvar i depth := by simp

-- end 

/-
  If the set variable `i` has a positive or a negative occurrence in in `φ`,
  then it has a bound occurrence in `φ`.
  TODO: remove nonterminal `simp`s.
-/
theorem bound_occ_svar_of_negative_occ_or_positive_occ {𝕊} {φ : Pattern 𝕊} {i : ℕ} {depth : ℕ} : 
  φ.hasNegativeOcc i depth ∨ φ.hasPositiveOcc i depth → φ.hasBoundOccSvar i depth := by 
  intros h 
  induction φ generalizing depth with
  | mu φ ih => 
    simp at h ih ⊢ 
    exact ih h
  | svar k => 
    simp [*] at * 
    simp [h]
    -- rw [h.1] at h
    -- simp [*]
  | implication ψ₁ ψ₂ ih₁ ih₂ => 
    cases h with
    | inl h => 
      simp at h
      by_cases hdepth : i < depth 
      . simp [hdepth] at h
        cases h with
        | inl h => 
          specialize ih₁ (.inr h)
          simp [*]
        | inr h => 
          specialize ih₂ (.inl h)
          simp [*]
      . simp [hdepth] at h 
        cases h with
        | inl h => 
          specialize ih₁ (.inl h)
          simp [*]
        | inr h => 
          specialize ih₂ (.inl h)
          simp [*]
    | inr h => 
      simp at h 
      by_cases hdepth : i < depth 
      . simp [hdepth] at h
        cases h with
        | inl h => 
          specialize ih₁ (.inl h)
          simp [*]
        | inr h =>
          specialize ih₂ (.inr h)
          simp [*]
      . simp [hdepth] at h 
        cases h with 
        | inl h => 
          specialize ih₁ (.inr h)
          simp [*]
        | inr h => 
          specialize ih₂ (.inr h) 
          simp [*]
  | application ψ₁ ψ₂  ih₁ ih₂ => 
    simp at h 
    cases h 
    case inl h => 
      cases h 
      case inl h => 
        specialize @ih₁ depth (.inl h)
        simp [*]
      case inr h => 
        specialize ih₂ (.inl h) 
        simp [*]
    case inr h => 
      cases h 
      case inl h => 
        specialize ih₁ (.inr h)
        simp [*]
      case inr h => 
        specialize ih₂ (.inr h) 
        simp [*]
  | existential ψ ih => 
    cases h 
    case inl h => 
      simp at h
      exact ih (.inl h)
    case inr h => 
      simp at h
      exact ih (.inr h)
  | _ => (simp [*] at *)
        
--   done 

-- TODO: remove nonterminal `simp`s
-- theorem bound_occ_svar_of_negative_occ_svar_or_positive_occ_svar {𝕊} {φ : Pattern 𝕊} {i : ℕ} {depth : ℕ} : 
--   φ.hasNegativeOccSvar i depth ∨ φ.hasPositiveOccSvar i depth → φ.hasBoundOccSvar i depth := by 
--   intros h 
--   induction φ generalizing depth with
--   | mu φ ih => 
--     -- simp at h ih ⊢ 
--     exact ih h
--   | svar k => 
--     simp [*] at * 
--     simp [h]
--     rw [h.1] at h
--     simp [*]
--   | implication ψ₁ ψ₂ ih₁ ih₂ => 
--     cases h with
--     | inl h => 
--       simp at h
--       by_cases hdepth : i < depth 
--       . simp [hdepth] at h
--         cases h with
--         | inl h => 
--           specialize ih₁ (.inr h)
--           simp [*]
--         | inr h => 
--           specialize ih₂ (.inl h)
--           simp [*]
--       . simp [hdepth] at h 
--         cases h with
--         | inl h => 
--           specialize ih₁ (.inl h)
--           simp [*]
--         | inr h => 
--           specialize ih₂ (.inl h)
--           simp [*]
--     | inr h => 
--       simp at h 
--       by_cases hdepth : i < depth 
--       . simp [hdepth] at h
--         cases h with
--         | inl h => 
--           specialize ih₁ (.inl h)
--           simp [*]
--         | inr h =>
--           specialize ih₂ (.inr h)
--           simp [*]
--       . simp [hdepth] at h 
--         cases h with 
--         | inl h => 
--           specialize ih₁ (.inr h)
--           simp [*]
--         | inr h => 
--           specialize ih₂ (.inr h) 
--           simp [*]
--   | application ψ₁ ψ₂  ih₁ ih₂ => 
--     rw [positive_occ_svar_appl, negative_occ_svar_appl] at h 
--     cases h 
--     case inl h => 
--       cases h 
--       case inl h => 
--         specialize @ih₁ depth (.inl h)
--         simp [*]
--       case inr h => 
--         specialize ih₂ (.inl h) 
--         simp [*]
--     case inr h => 
--       cases h 
--       case inl h => 
--         specialize ih₁ (.inr h)
--         simp [*]
--       case inr h => 
--         specialize ih₂ (.inr h) 
--         simp [*]
--   | existential ψ ih => 
--     cases h 
--     case inl h => exact ih (.inl h)
--     case inr h => exact ih (.inr h)
--   | _ => (simp [*] at *)

/-
  If De Bruijn index `i` has a positive or a negative occurrence in `φ`,
  then it has a bound occurrence in `φ`.
-/
theorem bound_occ_svar_of_positive_occ_svar {𝕊} (φ : Pattern 𝕊) (i : ℕ) (depth : ℕ) : 
  φ.hasPositiveOcc i depth → φ.hasBoundOccSvar i depth := 
  bound_occ_svar_of_negative_occ_or_positive_occ ∘ .inr 

theorem bound_occ_svar_of_negative_occ_svar {𝕊} {φ : Pattern 𝕊} {i : ℕ} {depth : ℕ} : 
  φ.hasNegativeOcc i depth → φ.hasBoundOccSvar i depth := 
  bound_occ_svar_of_negative_occ_or_positive_occ ∘ .inl

-- TODO: think of how to define well formedness. Below is a potential version

/-
  A pattern is well formed if no variables have negative occurrences
-/
def WellFormed {𝕊} (φ : Pattern 𝕊) : Prop := ∀ i : ℕ, ¬φ.hasNegativeOcc i

/-
  It is enough to check up to `φ.muDepth` in order to establish well formedness.
-/
theorem wf_of_wf_up_to_mu_depth {𝕊} {φ : Pattern 𝕊} : (∀ i : ℕ, i ≤ φ.muDepth → ¬φ.hasNegativeOcc i) → WellFormed φ := by 
  intros h i h'
  by_cases h'' : i ≤ φ.muDepth 
  . specialize h _ h''
    contradiction
  . have := bound_occ_svar_of_negative_occ_svar h'
    have := contraposition.1 (@no_bound_occ_svar_of_gt_mu_depth _ φ i)
    simp at this 
    specialize this (bound_occ_svar_of_negative_occ_svar h')
    exact h'' this


