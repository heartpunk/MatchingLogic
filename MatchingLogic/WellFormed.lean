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
  def hasPositiveOcc {𝕊} (φ : Pattern 𝕊) (X : SVar) : Bool :=
  match φ with 
  | φ ⇒ ψ => φ.hasNegativeOcc X ∨ ψ.hasPositiveOcc X
  | svar Y => if X = Y then true else false 
  | φ ; ψ => φ.hasPositiveOcc X ∨ ψ.hasPositiveOcc X
  | μ _ φ | ∃∃ _ φ => φ.hasPositiveOcc X 
  | _ => false 

  @[simp] 
  def hasNegativeOcc {𝕊} (φ : Pattern 𝕊) (X : SVar) : Bool :=
  match φ with 
  | φ ⇒ ψ => φ.hasPositiveOcc X ∨ ψ.hasNegativeOcc X 
  | φ ; ψ => φ.hasNegativeOcc X ∨ ψ.hasNegativeOcc X
  | μ _ φ | ∃∃ _ φ => φ.hasNegativeOcc X
  | _ => false
end 

/-
  Inductive definition of well formedness. 
  A pattern is well formed iff no bound set variable occurs under an odd number of implications.
-/
@[class]
inductive WellFormed {𝕊} : Pattern 𝕊 → Prop where 
| mu {X} {φ} : WellFormed φ → ¬φ.hasNegativeOcc X → WellFormed (μ X φ) 
| implication {φ ψ} : WellFormed φ → WellFormed ψ → WellFormed (φ ⇒ ψ) 
| application {φ ψ} : WellFormed φ → WellFormed ψ → WellFormed (φ ; ψ) 
| existential {x} {φ} : WellFormed φ → WellFormed (∃∃ x φ) 
| bottom : WellFormed ⊥
| svar {i} : WellFormed (svar i) 
| evar {i} : WellFormed (evar i)
| symbol {σ} : WellFormed (symbol σ)

/-
  Compute if a pattern is well formed, as a decision procedure for `WellFormed`
-/
@[simp]
def wellFormed {𝕊} (φ : Pattern 𝕊) : Bool := 
match φ with 
| μ X φ => φ.wellFormed ∧ ¬φ.hasNegativeOcc X 
| φ ; ψ | φ ⇒ ψ => φ.wellFormed ∧ ψ.wellFormed
| ∃∃ x φ => φ.wellFormed 
| _ => true  

/-
  TODO: Prove the compatibility between `WellFormed` and `wellFormed`.
-/
-- theorem wf_equivalent {𝕊} {φ : Pattern 𝕊} {depth : ℕ} : φ.WellFormed depth ↔ φ.wellFormed depth := by 
--   apply Iff.intro
--   . intros h 
--     induction h 
--     all_goals (simp [*])
--   . intros h 
--     induction φ generalizing depth with 
--     | mu φ' ih => 
--       constructor
--       . simp at h -- TODO: squeeze
--         exact ih h.1
--       . simp at h 
--         simp [*]
--     | implication ψ₁ ψ₂ ih₁ ih₂ | application ψ₁ ψ₂ ih₁ ih₂ => 
--       constructor 
--       . simp at h 
--         exact ih₁ h.1 
--       . simp at h 
--         exact ih₂ h.2
--     | existential ψ ih => 
--       constructor 
--       simp at h 
--       exact ih h 
--     | _ => constructor


section 
  variable {𝕊 : Type} {φ ψ χ : Pattern 𝕊} {x y : EVar} {X Y : SVar} [hφ : φ.WellFormed] [hψ : ψ.WellFormed]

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
  macro_rules | `(tactic| autowf) => `(tactic| repeat_bounded 100 (constructor <;> try assumption))
  macro_rules | `(tactic| autowf) => `(tactic| assumption)


  @[instance] theorem wf_implication : WellFormed (φ ⇒ ψ) := by autowf 

  @[instance] theorem wf_application : WellFormed (φ ; ψ) := by autowf 

  @[instance] theorem wf_existential : WellFormed (∃∃ x φ) := by autowf 

  @[instance] theorem wf_symbol {σ : 𝕊} : WellFormed (symbol σ) := by autowf 

  @[instance] theorem wf_evar : WellFormed (@evar 𝕊 x) := by autowf

  @[instance] theorem wf_svar : WellFormed (@svar 𝕊 X) := by autowf

  @[instance] theorem wf_bottom : WellFormed (⊥ : Pattern 𝕊) := by autowf
  
  @[instance] theorem wf_disjunction : WellFormed (φ ⋁ ψ) := by autowf

  @[instance] theorem wf_conjunction : WellFormed (φ ⋀ ψ) := by autowf

end 

/-
  Sanity checks
-/
namespace Hidden 
  def X : SVar := ⟨0⟩
  def Y : SVar := ⟨1⟩

  def φ₀ : Pattern Empty := μ X X
  def φ₁ : Pattern Empty := μ X (X ⇒ ⊥)
  def φ₂ : Pattern Empty := (μ X (X ⇒ ⊥)) ⇒ ⊥
  def φ₃ : Pattern Empty := μ X (μ Y (Y ⇒ X))

  assert : φ₀.wellFormed = true
  assert : φ₁.wellFormed = false 
  assert : φ₂.wellFormed = false  
  assert : φ₃.wellFormed = false 
end Hidden 

