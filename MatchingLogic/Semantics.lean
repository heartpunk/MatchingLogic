import MatchingLogic.Util
import MatchingLogic.Pattern
import MatchingLogic.Proof 

namespace ML

set_option autoImplicit false 

section Semantics

  variable {𝕊 : Type}

  def interpretShiftStream { M : Type } 
    (evalEvar : ℕ → M) (a : M) (arg : ℕ) := 
    match arg with 
    | 0 => a 
    | i + 1 => evalEvar i 

  def lfp { M : Type } : (Set M → Set M) → Set M := sorry 
  def raiseFunction { M : Type } (f : M → M → Set M) : Set M → Set M → Set M := 
    fun A B m => ∃ a ∈ A, ∃ b ∈ B, f a b m

  structure Valuation (M : Type) (𝕊 : Type) where 
    evalEvar : ℕ → M
    evalSvar : ℕ → Set M
    evalSymb : 𝕊 → Set M
    evalApp : M → M → Set M

  def Valuation.shiftEVar { M : Type } { 𝕊 : Type} (eval : Valuation M 𝕊) (a : M) : Valuation M 𝕊 := 
    ⟨ interpretShiftStream eval.evalEvar a, eval.evalSvar, eval.evalSymb, eval.evalApp ⟩ 
  
  def Valuation.shiftSVar { M : Type } { 𝕊 : Type } (eval : Valuation M 𝕊) (A : Set M) : Valuation M 𝕊 :=
    ⟨ eval.evalEvar, interpretShiftStream eval.evalSvar A, eval.evalSymb, eval.evalApp ⟩ 

  def Pattern.interpret 
    { M : Type }
    (eval : Valuation M 𝕊)
    : Pattern 𝕊 → Set M  
  | evar i => { eval.evalEvar i }
  | ∃∃ φ => fun m => ∃ a : M, φ.interpret (eval.shiftEVar a) m
  | μ φ => lfp $ (fun A : Set M => φ.interpret (eval.shiftSVar A)) 
  | φ ⇒ ψ => fun m => (φ.interpret eval m) → (ψ.interpret eval m)
  | symbol σ => eval.evalSymb σ
  | svar i => eval.evalSvar i
  | p₁;p₂ => raiseFunction eval.evalApp (p₁.interpret eval) (p₂.interpret eval)
  | ⊥ => ∅ 

  -- Γ ⊧ φ 

  def Valuation.satisfies { M : Type } { 𝕊 : Type }
    (eval : Valuation M 𝕊)
    (φ : Pattern 𝕊) : Prop := φ.interpret eval = Set.univ 

  def Pattern.satisfies { M : Type } { 𝕊 : Type } 
    (φ : Pattern 𝕊) (ψ : Pattern 𝕊) : Prop := ∀ eval : Valuation M 𝕊, Valuation.satisfies eval φ → Valuation.satisfies eval ψ

  def Premises.satisfies (M : Type) { 𝕊 : Type }
    (Γ : Premises 𝕊) (φ : Pattern 𝕊) := ∀ eval : Valuation M 𝕊, (∀ γ ∈ Γ, (γ.interpret eval = Set.univ)) → (φ.interpret eval = Set.univ)


  notation Γ "-" M " ⊧ " φ => Premises.satisfies M Γ φ 

  theorem soundness { M : Type } { 𝕊 : Type } { φ : Pattern 𝕊 } { Γ : Premises 𝕊 } : Γ ⊢ φ → (Γ-M ⊧ φ) := by 
    intro prf 
    induction prf 
    repeat sorry 

end Semantics 