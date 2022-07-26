


class Bottom (α : Sort _) where bottom : α
class Conjunction (α : Sort _) where conjunction : α → α → α 
class Disjunction (α : Sort _) where disjunction : α → α → α 
class Implication (α : Sort _) where implication : α → α → α 
class Application (α : Sort _) where application : α → α → α 
class Mu (α : Sort _) where mu : α → α 
class Exist (α : Sort _) where exist : α → α 

notation "⊥" => Bottom.bottom
infixr:60 "⇒" => Implication.implication
infixl:65 "⋁" => Disjunction.disjunction
infixl:65 "⋀" => Conjunction.conjunction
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
class AbstractPattern (α : Type _) (signature : Type) extends Bottom α, Conjunction α, Disjunction α, Implication α, Application α, Mu α, Exist α where
  symbol : signature → α 

-- **TODO** try to rewrite `Proof.lean` in terms of `AbstractPattern` to see what happens.

