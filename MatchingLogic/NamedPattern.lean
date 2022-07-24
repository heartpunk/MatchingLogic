
set_option autoImplicit false

inductive NamedPattern (Sign : Type) where 
| evar : String → NamedPattern Sign 
| svar : String → NamedPattern Sign 
| bottom : NamedPattern Sign 
| symbol : Sign → NamedPattern Sign 
| application : NamedPattern Sign → NamedPattern Sign → NamedPattern Sign 
| implication : NamedPattern Sign → NamedPattern Sign → NamedPattern Sign 
| existential : NamedPattern Sign → NamedPattern Sign 
| mu : NamedPattern Sign → NamedPattern Sign 
deriving DecidableEq, Inhabited




namespace NamedPattern

  section NotationsAndAbbreviations
    variable {Sign : Type} (φ ψ : NamedPattern Sign)
     
    notation "⊥" => bottom 
    infixr:60 "⇒" => implication
    infixl:70 "$" => application
    notation "∃∃" => existential 
    notation "μ" => mu

    def negation : NamedPattern Sign := φ ⇒ ⊥
    prefix:69 "∼" => negation 

    def disjunction := ∼φ ⇒ ψ
    infixl:65 "⋁" => disjunction

    def conjunction := ∼(∼φ ⋁ ∼ψ)
    infixl:65 "⋀" => conjunction

    def top : NamedPattern Sign := ∼⊥
    notation "⊤" => top 

    def equivalence := (φ ⇒ ψ) ⋀ (ψ ⇒ φ)
    infix:50 "⇔" => equivalence

    def universal := ∼(∃∃ (∼φ))
    notation "∀∀" => universal


  end NotationsAndAbbreviations


  abbrev NamingContext := List String  

  section Substitution 

    variable {𝕊 : Type}

  end Substitution