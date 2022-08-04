import MatchingLogic.Util
import MatchingLogic.GenericPattern

set_option autoImplicit false

class Bottom (α : Sort _) where bottom : α
class Conjunction (α : Sort _) where conjunction : α → α → α 
class Disjunction (α : Sort _) where disjunction : α → α → α 
class Implication (α : Sort _) where implication : α → α → α 
class Application (α : Sort _) where application : α → α → α 
class Mu (α : Sort _) where mu : α → α 
class Exist (α : Sort _) where exist : α → α 
class Subst (α : Sort _) where 
  substEvar : α → ℕ → α → α 
  substSvar : α → ℕ → α → α 
class Evar (α : Sort _) where evar : ℕ → α 
class Svar (α : Sort _) where svar : ℕ → α 

export Subst (substEvar)
export Subst (substSvar)
export Evar (evar)
export Svar (svar)

notation "⊥" => Bottom.bottom
infixr:60 "⇒" => Implication.implication
infixl:65 "⋁" => Disjunction.disjunction
infixl:65 "⋀" => Conjunction.conjunction
infixl:60 ";" => Application.application
notation "∃∃" => Exist.exist
notation "μ" => Mu.mu

/-
  An `AbstractPattern` is a type endowed with bottom, conjunction, disjunction, implication, application, mu and exists operations.
  **TODO** We would also need to require them to be endowed with a substitution operations.
  Patterns as concretely defined in applicative matching logic are of course instance of `AbstractPattern`.
  This is in principle all we need in order to define matching logic proofs, this is what `AbstractPattern` intends to represent.

  The benefit of this would be that the definition of proofs would be independent of the definition of patterns;
  we could the concrete kind of patterns (as long as they are indeed instances of `AbstractPattern`) without messing 
  with the definition of proofs.
-/
class AbstractPattern (α : Type _) (signature : Type) 
extends 
  Bottom α, Conjunction α, Disjunction α, Implication α, Application α, Mu α, Exist α, Subst α, Evar α, Svar α
where
  symbol : signature → α 

-- **TODO** try to rewrite `Proof.lean` in terms of `AbstractPattern` to see what happens.


open GPattern

variable {𝕊 : Type}
#check AMLPattern

-- open GPattern AMLBinder in 
-- instance : AbstractPattern (AMLPattern 𝕊) 𝕊 where 
--   bottom := binder mu $ var mu 0 -- μ X. X
--   -- conjunction := fun φ ψ => connective AMLConnective.implication () ψ 
--   disjunction := _ 
--   implication := connective AMLConnective.implication 
--   application := connective AMLConnective.application 
--   mu := binder mu  
--   exist := binder existential 
--   svar := var mu  
--   evar := var existential
--   substEvar := subst existential 
--   substSvar := subst mu 
--   symbol := symbol

