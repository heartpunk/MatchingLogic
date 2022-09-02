import MatchingLogic.Pattern
import Lean.Elab.Tactic

set_option autoImplicit false 

namespace ML.Pattern

/-
  Find if the set variable `i` has a positive resp. a negative occurence in `φ`
  (no matter if the occurence is bound or free)

  **WARNING**: conjunction and disjunction are **not** yet implemented 
-/
mutual 
  @[simp] 
  def hasPositiveOcc {𝕊} (φ : Pattern 𝕊) (i : ℕ) : Bool :=
  match φ with 
  | φ ⇒ ψ => φ.hasNegativeOcc i ∨ ψ.hasPositiveOcc i
  | svar j => if j = i then true else false 
  | φ ; ψ => φ.hasPositiveOcc i ∨ ψ.hasPositiveOcc i
  | μ φ | ∃∃ φ => φ.hasPositiveOcc i 
  | _ => false 

  @[simp] 
  def hasNegativeOcc {𝕊} (φ : Pattern 𝕊) (i : ℕ) : Bool :=
  match φ with 
  | φ ⇒ ψ => φ.hasPositiveOcc i ∨ ψ.hasNegativeOcc i 
  | φ ; ψ => φ.hasNegativeOcc i ∨ ψ.hasNegativeOcc i
  | μ φ | ∃∃ φ => φ.hasNegativeOcc i
  | _ => false
end 

/-
  Inductive definition of well formedness. 
  A pattern is well formed iff no bound set variable occurs under an odd number of implications.
-/
inductive WellFormed {𝕊} : ∀ (φ : Pattern 𝕊) (depth : Nat := 0), Prop where 
| mu {φ} {depth} : WellFormed φ (depth + 1) → ¬φ.hasNegativeOcc depth → WellFormed (μ φ) depth
| implication {φ ψ} {depth} : WellFormed φ depth → WellFormed ψ depth → WellFormed (φ ⇒ ψ) depth 
| application {φ ψ} {depth} : WellFormed φ depth → WellFormed ψ depth → WellFormed (φ ; ψ) depth 
| existential {φ} {depth} : WellFormed φ depth → WellFormed (∃∃ φ) depth 
| bottom {depth} : WellFormed ⊥ depth
| svar {i} {depth} : WellFormed (svar i) depth 
| evar {i} {depth} : WellFormed (evar i) depth
| symbol {σ} {depth} : WellFormed (symbol σ) depth

/-
  Compute if a pattern is well formed, as a decision procedure for `WellFormed`
-/
@[simp]
def wellFormed {𝕊} (φ : Pattern 𝕊) (depth : ℕ := 0) : Bool := 
match φ with 
| μ φ => φ.wellFormed (depth + 1) ∧ ¬φ.hasNegativeOcc depth 
| φ ; ψ | φ ⇒ ψ => φ.wellFormed depth ∧ ψ.wellFormed depth
| ∃∃ φ => φ.wellFormed depth
| _ => true  

/-
  TODO: Prove the compatibility between `WellFormed` and `wellFormed`.
-/
theorem wf_equivalent {𝕊} {φ : Pattern 𝕊} {depth : ℕ} : φ.WellFormed depth ↔ φ.wellFormed depth := by 
  apply Iff.intro
  . intros h 
    induction h 
    all_goals (simp [*])
  . intros h 
    induction φ generalizing depth with 
    | mu φ' ih => 
      constructor
      . simp at h -- TODO: squeeze
        exact ih h.1
      . simp at h 
        simp [*]
    | implication ψ₁ ψ₂ ih₁ ih₂ | application ψ₁ ψ₂ ih₁ ih₂ => 
      constructor 
      . simp at h 
        exact ih₁ h.1 
      . simp at h 
        exact ih₂ h.2
    | existential ψ ih => 
      constructor 
      simp at h 
      exact ih h 
    | _ => constructor


section 
  variable {𝕊 : Type} {φ ψ χ : Pattern 𝕊} (hφ : φ.WellFormed) (hψ : ψ.WellFormed)

  /--
    Like `repeat` but with an upper limit.
  -/
  syntax "repeat_bounded" num tacticSeq : tactic 
  macro_rules 
  | `(tactic| repeat_bounded $n:num $seq:tacticSeq) => 
    open Lean in 
      let n := Syntax.toNat n 
      if n == 0 then 
        `(tactic| skip)
      else 
        `(tactic| first | ($seq) ; repeat_bounded $(quote (n - 1)) $seq | skip)

  -- TODO use a settable option instead of hardcoded constant 

  /--
    Tries to prove the well-formedness of a pattern by brute-force, unintelligent means.
  -/
  syntax "autowf" : tactic
  macro_rules | `(tactic| autowf) => `(tactic| repeat_bounded 10 (constructor <;> try assumption))
  macro_rules | `(tactic| autowf) => `(tactic| assumption)


  theorem wf_implication : WellFormed (φ ⇒ ψ) := by autowf 

  theorem wf_application : WellFormed (φ ; ψ) := by autowf 

  theorem wf_existential : WellFormed (∃∃ φ) := by autowf 

  theorem wf_symbol {σ : 𝕊} : WellFormed (symbol σ) := by autowf 

  theorem wf_evar {i : ℕ} : WellFormed (@evar 𝕊 i) := by autowf

  theorem wf_svar {i : ℕ} : WellFormed (@svar 𝕊 i) := by autowf

  theorem wf_bottom : WellFormed (⊥ : Pattern 𝕊) := by autowf
  
  theorem wf_disjunction : WellFormed (φ ⋁ ψ) := by autowf

  theorem wf_conjunction : WellFormed (φ ⋀ ψ) := by autowf
end 

/-
  Sanity checks
-/
namespace Hidden 
  def φ₀ : Pattern Empty := μ 0𝒮 
  def φ₁ : Pattern Empty := μ (0𝒮 ⇒ ⊥)
  def φ₂ : Pattern Empty := (μ (0𝒮 ⇒ ⊥)) ⇒ ⊥
  def φ₃ : Pattern Empty := μ (μ (1𝒮 ⇒ 0𝒮))

  assert : φ₀.wellFormed = true
  assert : φ₁.wellFormed = false 
  assert : φ₂.wellFormed = false  
  assert : φ₃.wellFormed = false 
end Hidden 

