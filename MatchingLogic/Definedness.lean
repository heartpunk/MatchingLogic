import MatchingLogic.Pattern 
import MatchingLogic.Proof



namespace ML

set_option autoImplicit false 

/-
  Typeclass for signatures `𝕊` containing the definedness symbol, 
  we name it `defined`. 
-/
class HasDefined (𝕊 : Type) where 
  defined : 𝕊

/-
  The canonical signature having `definedness` as its only symbol.
-/
inductive Definedness where 
| defined

instance : HasDefined Definedness := ⟨Definedness.defined⟩

notation "⌈" φ "⌉" => (Pattern.symbol HasDefined.defined) ; φ 

/-
  The definedness axiom, named simply `definedness`: 
  `∀ x. ⌈x⌉`
-/
def definedness {𝕊} [HasDefined 𝕊] : Pattern 𝕊 := ∀∀ ⌈0ℰ⌉

def total {𝕊} [HasDefined 𝕊] (φ : Pattern 𝕊) : Pattern 𝕊 := ∼⌈∼φ⌉

notation "⌊" φ "⌋" => total φ

/-
  A set of premises `Γ` over a signature `𝕊` that contains the 
  `defined` symbol satisfies `HasDefinedness` if the definedness axioms belogns to `Γ`.
-/
class HasDefinedness {𝕊} [HasDefined 𝕊] (Γ : Premises 𝕊) where 
  hasDefinedness : definedness ∈ Γ 



section PrettyPrinting 
  open Lean PrettyPrinter Delaborator SubExpr 

  /-
    There has to be a sane way to do this so that it handles namespaces
  -/
  def isApplicationOfDefinedSymbolToPattern : TSyntax `term → Bool 
  | `(ML.Pattern.symbol HasDefined.defined)  
  | `(ML.Pattern.symbol bdefined)  
  | `(Pattern.symbol ML.HasDefined.defined)  
  | `(Pattern.symbol HasDefined.defined)  
  | `(Pattern.symbol Mdefined)  
  | `(symbol ML.HasDefined.defined)  
  | `(symbol HasDefined.defined)  
  | `(symbol defined) => true 
  | _ => false

  /-
    Forces the pretty printing of `(symbol defined) ; φ` as `⌈φ⌉`.
  -/
  @[delab app.ML.Pattern.application] def delabDefined : Delab := do 
    let e ← getExpr 
    guard $ e.getAppNumArgs == 3 
    let signature ← withAppFn $ withAppFn $ withAppArg $ Delaborator.delab 
    let first ← withAppFn $ withAppArg Delaborator.delab 
    let second ← withAppArg Delaborator.delab
    if isApplicationOfDefinedSymbolToPattern first then 
      `(⌈$second⌉)
    else 
      `($first ; $second)

end PrettyPrinting


section

  variable {𝕊 : Type} [HasDefined 𝕊] {Γ : Premises 𝕊} {φ ψ χ : Pattern 𝕊} 

  def implDefined : Γ ⊢ φ ⇒ ⌈φ⌉ := sorry 

  def totalImpl : Γ ⊢ ⌊φ⌋ ⇒ φ := sorry  

end 


