import MatchingLogic.Definedness 
import Lean

open Lean PrettyPrinter Delaborator SubExpr

set_option autoImplicit false 

namespace ML


variable {𝕊 : Type} [HasDefined 𝕊] 

/-
  TODO:
  We have two options:
  - require the decidability of `∈` in the definition of `Premises`
  - have `noncomputable` definitions throughot 
  TO DECIDE
-/
noncomputable instance {φ : Pattern 𝕊} {Γ : Premises 𝕊} : Decidable (φ ∈ Γ) := @default _ (Classical.decidableInhabited _)

open Proof in
noncomputable def deductionTheorem {Γ : Premises 𝕊} [HasDefinedness Γ] {φ ψ : Pattern 𝕊} :
  Γ ∪ {ψ} ⊢ φ → 
  Γ ⊢ ⌊ψ⌋ ⇒ φ
| premise hmem => 
  if hmem_φ_Γ : φ ∈ Γ then 
    let p₁ : Γ ⊢ φ := .premise hmem_φ_Γ
    extraPremise p₁
  else 
    have h_φ_eq_ψ : φ = ψ := by 
      cases hmem 
      . contradiction 
      . assumption
    let l : Γ ⊢ ⌊ψ⌋ ⇒ ψ := totalImpl
    h_φ_eq_ψ ▸ totalImpl
| @weakeningDisj _ _ χ₁ χ₂ => 
  extraPremise weakeningDisj
| weakeningConj => extraPremise weakeningConj
| contractionDisj => extraPremise contractionDisj
| contractionConj => extraPremise contractionConj
| permutationDisj => extraPremise permutationDisj 
| permutationConj => extraPremise permutationConj
| exFalso => extraPremise exFalso
| excluddedMiddle => extraPremise excluddedMiddle
| existQuan => extraPremise existQuan
| existence => extraPremise existence 
| singleton => extraPremise singleton 
| propagationBottom => extraPremise propagationBottom
| propagationDisj => extraPremise propagationDisj 
| propagationExist => extraPremise propagationExist
| prefixpoint => extraPremise prefixpoint
| @modusPonens _ _ χ _ prf₁ prf₂ => 
  let prf₁' := deductionTheorem prf₁
  let prf₂' := deductionTheorem prf₂
  modusPonensExtraHyp prf₁' prf₂'
| @framing _ _ χ₁ χ₂ C prf => 
  /-
    Following "X. Chen, G. Roșu, Matching μ-Logic, Appendix C, Proof of Theorem 14."
  -/
  let l₁ : Γ ⊢ ⌊ψ⌋ ⇒ χ₁ ⇒ χ₂ := deductionTheorem prf 
  let l₂ : Γ ⊢ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := sorry 
  let l₃ : Γ ⊢ C[⌈∼ψ⌉] ⇒ ⌈∼ψ⌉ := sorry 
  let l₄ : Γ ⊢ C[χ₁] ⇒ C[(χ₂ ⋁ ⌈∼ψ⌉)] := sorry  
  let l₅ : Γ ⊢ C[χ₁] ⇒ C[χ₂] ⋁ C[⌈∼ψ⌉] := sorry 
  let l₆ : Γ ⊢ C[χ₁] ⋁ C[⌈∼ψ⌉] ⇒ C[χ₂] ⋁ C[⌈∼ψ⌉] := sorry 
  let l₇ : Γ ⊢ C[χ₁] ⇒ C[χ₂] ⇒ C[⌈∼ψ⌉] := sorry 
  let l₈ : Γ ⊢ ⌊ψ⌋ ⇒ C[χ₁] ⇒ C[χ₂] := sorry 
  l₈
| @existGen _ _ χ₁ χ₂ prf => 
  let l₁ := deductionTheorem prf
  let l₂ := modusPonens l₁ permutePremises
  let l₃ := existGen l₂
  let l₄ := modusPonens l₃ permutePremises
  l₄  
| knasterTarski prf => sorry  
| @substitution _ _ χ₁ χ₂ j prf => 
  let l₁ := deductionTheorem prf 
  let l₂ : Γ ⊢ (⌊ψ⌋ ⇒ χ₁).substSvar j χ₂ := @substitution _ _ _ _ j l₁
  have : (⌊ψ⌋ ⇒ χ₁).substSvar j χ₂ = ⌊ψ⌋.substSvar j χ₂ ⇒ χ₁.substSvar j χ₂ := by rfl
  let l₃ := this ▸ l₂ 
  have : ⌊ψ⌋.substSvar j χ₂ = ⌊ψ⌋ := sorry -- TODO: impose conditions such that this holds
  let l₄ := this ▸ l₃
  l₄