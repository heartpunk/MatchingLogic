import MatchingLogic.Pattern 

set_option autoImplicit false

namespace ML 

def Premises (𝕊 : Type) : Type := List $ Pattern 𝕊  

inductive AppContext (𝕊 : Type) : Type  
| empty 
| left : Pattern 𝕊 → AppContext 𝕊 
| right : Pattern 𝕊 → AppContext 𝕊 

def AppContext.insert {𝕊 : Type} (φ : Pattern 𝕊) : AppContext 𝕊 → Pattern 𝕊 
| .empty => φ  
| .left ψ => ψ;φ 
| .right ψ => φ;ψ 

attribute [reducible] Premises in 
instance {𝕊} : Membership (Pattern 𝕊) (Premises 𝕊) := inferInstance

inductive Proof {𝕊 : Type} (Γ : Premises 𝕊) : Pattern 𝕊 → Type 
| premise {φ : Pattern 𝕊} : φ ∈ Γ → Proof Γ φ
-- Propositional TODO 
| weakeningDisj {φ ψ} : Proof Γ $ φ ⇒ φ ⋁ ψ 
| weakeningConj {φ ψ} : Proof Γ $ φ ⋀ ψ ⇒ φ 
| contractionDisj {φ} : Proof Γ $ φ ⋁ φ ⇒ φ 
| contractionConj {φ} : Proof Γ $ φ ⇒ φ ⋀ φ  

| modusPonens {φ ψ} : Proof Γ φ → Proof Γ (φ ⇒ ψ) → Proof Γ ψ 
-- FOL 
| existQuan {φ ψ} : Proof Γ $ φ.substEvar 0 ψ ⇒ ∃∃ φ 
| existGen {φ ψ} : Proof Γ (φ ⇒ ψ) → Proof Γ ((∃∃ φ) ⇒ ψ)
-- Frame reasoning 
| existence : Proof Γ $ ∃∃ (.evar 0) 
| propagationBottom {C : AppContext 𝕊} : Proof Γ $ C.insert ⊥ ⇒ ⊥ 
| propagationDisj {φ ψ} {C : AppContext 𝕊} : Proof Γ $ (C.insert (φ ⋁ ψ)) ⇒ C.insert φ ⋁ C.insert ψ 
| propagationExist {φ} {C : AppContext 𝕊} : Proof Γ $ C.insert (∃∃ φ) ⇒ ∃∃ (C.insert φ)
| framing {φ ψ : Pattern _} {C: AppContext _}: Proof Γ (φ ⇒ ψ) → Proof Γ (C.insert φ ⇒ C.insert ψ)
-- Fixed point reasoning 
| substitution {φ} {ψ} {j} : Proof Γ φ → Proof Γ (φ.substSvar j ψ)
| prefixpoint {φ} : Proof Γ $ (φ.substSvar 0 (μ φ)) ⇒ μ φ
| knasterTarski {φ ψ} : Proof Γ ((φ.substSvar 0 ψ) ⇒ ψ) → Proof Γ (μ φ ⇒ ψ)

inductive Definedness | defined 
notation "⌈" x "⌉" => Pattern.symbol Definedness.defined ; x

def definednessAxiom : Pattern Definedness := ∀∀ (⌈.evar 0⌉)
