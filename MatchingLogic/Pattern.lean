import MatchingLogic.Signature 

set_option autoImplicit false

namespace ML 

notation "ℕ" => Nat

inductive Pattern (σ : Type) where 
| evar : Pattern σ 
| svar : ℕ → Pattern σ 
| bottom : Pattern σ 
| symbol : σ → Pattern σ 
| application : Pattern σ → Pattern σ → Pattern σ 
| implication : Pattern σ → Pattern σ → Pattern σ 
| existential : Pattern σ → Pattern σ 
| mu : Pattern σ → Pattern σ 
deriving DecidableEq

-- This is basically the `DecidableEq` instance that Lean derives above
instance {σ : Type} [DecidableEq σ] : DecidableEq $ Pattern σ := inferInstance 

namespace Pattern

  notation "⊥" => bottom 
  infixr:60 "⇒" => implication
  infixl:70 "$" => application
  notation "∃∃" => existential 
  notation "μ" => mu

  section 
    variable {σ : Type} (φ ψ : Pattern σ )

    def negation := φ ⇒ ⊥
    prefix:69 "∼" => negation 

    def disjunction := ∼φ ⇒ ψ
    infixl:65 "⋁" => disjunction

    def conjunction := ∼(∼φ ⋁ ∼ψ)
    infixl:65 "⋀" => conjunction

    def top : Pattern σ := ∼⊥
    notation "⊤" => top 

    def equivalence := (φ ⇒ ψ) ⋀ (ψ ⇒ φ)
    infix:50 "⇔" => equivalence

    def universal := ∼(∃∃ (∼φ))
    notation "∀∀" => universal

    -- We need substitution before defining ν 

  end 



  