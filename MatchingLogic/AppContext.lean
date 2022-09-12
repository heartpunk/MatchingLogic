import MatchingLogic.Pattern 
import MatchingLogic.Substitution

set_option autoImplicit false 

namespace ML 

/--
  The type of application contexts.
  Application contexts are inductively constructed starting with `□`
  and applying patterns to the left or to the right. 
  For example, `φ ; (ψ ; (□ ; χ))` represents an application context.
  The intention is to then substiute `□` by a pattern, transforming the application context 
  into a concrete pattern of its respective shape.
-/
inductive AppContext (𝕊 : Type) where 
| empty : AppContext 𝕊
| left : Pattern 𝕊 → AppContext 𝕊 → AppContext 𝕊
| right : Pattern 𝕊 → AppContext 𝕊 → AppContext 𝕊 
deriving Inhabited, DecidableEq

namespace AppContext 

variable {𝕊 : Type}

/--
  Substitutes the `□` in an application context by a pattern,
  thus realizing the application context into a concrete pattern.
-/
@[simp]
def insert (φ : Pattern 𝕊) : AppContext 𝕊 → Pattern 𝕊
| empty => φ
| left ψ C'=> ψ ; (C'.insert φ)
| right ψ C' => (C'.insert φ) ; ψ

/-- Notation for `AppContext.insert`-/
notation C "[" φ "]" => insert φ C
/-- Notation for `AppContext.empty` -/
notation "□" => empty

@[simp]
def insertLeftAtBox (φ : Pattern 𝕊) : AppContext 𝕊 → AppContext 𝕊 
| empty => left φ empty 
| left ψ C => left ψ (C.insertLeftAtBox φ)
| right ψ C => right ψ (C.insertLeftAtBox φ)

variable {C : AppContext 𝕊} {φ ψ : Pattern 𝕊}

@[simp]
theorem insert_left_at_box : (C.insertLeftAtBox φ).insert ψ = C.insert (φ ; ψ) := by 
  induction C 
  all_goals simp [*]

/--
  Lifts a self-mapping of patterns to a self-mapping of application contexts.
-/
@[simp]
def map (f : Pattern 𝕊 → Pattern 𝕊) : AppContext 𝕊 → AppContext 𝕊
| empty => empty 
| left ψ C => left (f ψ) (map f C)
| right ψ C => right (f ψ) (map f C)

/--
  Applies `shiftEvar` to all patterns that compose an application context.
-/
@[simp]
def shiftEvar : AppContext 𝕊 → AppContext 𝕊
| empty => empty 
| left χ C => left χ.shiftEvar C.shiftEvar
| right χ C => right χ.shiftEvar C.shiftEvar 
-- We could alternatively define `AppContext.shiftEvar := Pattern.shiftEvar`. TO DECIDE. Same for `shiftSvar`.

/--
  Applies `shiftSvar` to all patterns that compose an application context.
-/
@[simp]
def shiftSvar : AppContext 𝕊 → AppContext 𝕊
| empty => empty 
| left χ C => left χ.shiftEvar C.shiftEvar
| right χ C => right χ.shiftEvar C.shiftEvar 

prefix:max "⇑ᵉ'" => shiftEvar 
prefix:max "⇑ˢ" => shiftSvar

@[simp] 
theorem shift_insert_evar : (C[φ]).shiftEvar = C.shiftEvar[φ.shiftEvar] := by 
  induction C <;> simp [*]

/--
  `hasFreeOccEvar C j` returns `true` iff `C` has a pattern `φ` containing a free occurrence of `j`.
-/
@[simp]
def hasFreeOccEvar (C : AppContext 𝕊) (j : ℕ) : Bool :=
match C with 
| empty => false 
| left χ C' | right χ C' => χ.hasFreeOccEvar j ∨ C'.hasFreeOccEvar j

/--
  Return all patterns that compose an application context, as a list.
-/
def toList : AppContext 𝕊 → List (Pattern 𝕊) 
| empty => []
| left χ C | right χ C => χ :: C.toList 