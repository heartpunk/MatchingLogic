import MatchingLogic.Pattern 
import MatchingLogic.Substitution

set_option autoImplicit false 

namespace ML

def Premises (𝕊 : Type) : Type := Set $ Pattern 𝕊  

attribute [reducible] Premises in instance {𝕊} : Membership (Pattern 𝕊) (Premises 𝕊) := inferInstance

namespace Premises 

variable {𝕊 : Type}

/-- Lifts a function on patterns to a function on sets of premises. -/
@[simp]
def map (f : Pattern 𝕊 → Pattern 𝕊) : Premises 𝕊 → Premises 𝕊 := Set.image f

@[simp]
def shiftEvar (Γ : Premises 𝕊) (place : ℕ := 1) (cutoff : ℕ := 0): Premises 𝕊 := 
  Γ.map $ Pattern.shiftEvar (place := place) (cutoff := cutoff)

/-- Notation for `Premises.shiftEvar` -/
prefix:max "⇑Pᵉ" => Premises.shiftEvar
