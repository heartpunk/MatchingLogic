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

-- We probably should add well-formedness condition on all involved patterns 
-- so that only `Γ ⊢ φ` implies `WellFormed φ`.
inductive Proof {𝕊 : Type} (Γ : Premises 𝕊) : Pattern 𝕊 → Type 
| premise {φ : Pattern 𝕊} : φ ∈ Γ → Proof Γ φ
-- Propositional Axioms 
| weakeningDisj {φ ψ} : Proof Γ $ φ ⇒ φ ⋁ ψ 
| weakeningConj {φ ψ} : Proof Γ $ φ ⋀ ψ ⇒ φ 
| contractionDisj {φ} : Proof Γ $ φ ⋁ φ ⇒ φ 
| contractionConj {φ} : Proof Γ $ φ ⇒ φ ⋀ φ  
| permutationDisj {φ ψ} : Proof Γ $ φ ⋁ ψ ⇒ ψ ⋁ φ 
| permutationConj {φ ψ} : Proof Γ $ φ ⋀ ψ ⇒ ψ ⋀ φ
| exFalso {φ} : Proof Γ $ ⊥ ⇒ φ
-- Propositional rules 
| modusPonens {φ ψ} : Proof Γ φ → Proof Γ (φ ⇒ ψ) → Proof Γ ψ 
| syllogism {φ ψ χ} : Proof Γ (φ ⇒ ψ) → Proof Γ (ψ ⇒ χ) → Proof Γ (φ ⇒ χ)
| importation {φ ψ χ} : Proof Γ (φ ⇒ (ψ ⇒ χ)) → Proof Γ (φ ⋀ ψ ⇒ χ)
| exportation {φ ψ χ} : Proof Γ (φ ⋀ ψ ⇒ χ) → Proof Γ (φ ⇒ (ψ ⇒ χ))
-- FOL 
| existQuan {φ ψ} : Proof Γ $ φ.substEvar 0 ψ ⇒ ∃∃ φ 
| existGen {φ ψ} : Proof Γ (φ ⇒ ψ) → Proof Γ ((∃∃ φ) ⇒ ψ)
-- Technical rules 
| existence : Proof Γ $ ∃∃ (.evar 0) 
| singleton {C₁ C₂ : AppContext 𝕊} {i : ℕ} {φ} : Proof Γ (∼(C₁.insert $ .evar i ⋀ φ) ⋀ (C₂.insert $ .evar i ⋀ ∼φ))
-- Frame reasoning
| propagationBottom {C : AppContext 𝕊} : Proof Γ $ C.insert ⊥ ⇒ ⊥ 
| propagationDisj {φ ψ} {C : AppContext 𝕊} : Proof Γ $ (C.insert (φ ⋁ ψ)) ⇒ C.insert φ ⋁ C.insert ψ 
| propagationExist {φ} {C : AppContext 𝕊} : Proof Γ $ C.insert (∃∃ φ) ⇒ ∃∃ (C.insert φ)
| framing {φ ψ : Pattern _} {C: AppContext _}: Proof Γ (φ ⇒ ψ) → Proof Γ (C.insert φ ⇒ C.insert ψ)
-- Fixed point reasoning 
| substitution {φ} {ψ} {j} : Proof Γ φ → Proof Γ (φ.substSvar j ψ)
| prefixpoint {φ} : Proof Γ $ (φ.substSvar 0 (μ φ)) ⇒ μ φ
| knasterTarski {φ ψ} : Proof Γ ((φ.substSvar 0 ψ) ⇒ ψ) → Proof Γ (μ φ ⇒ ψ)

-- notation Γ "⊢" φ => Proof Γ φ
infix:(arrow_precedence + 1) "⊢" => Proof

namespace Proof 

/-
  If `Γ ⊢ φ` and `Γ ⊆ Δ`, then `Δ ⊢ φ`
-/  
def weaken {𝕊} {φ : Pattern 𝕊} {Γ Δ : Premises 𝕊} (h : Γ ⊆ Δ) : Γ ⊢ φ → Δ ⊢ φ 
| premise hmem => premise $ h hmem 
| weakeningDisj => weakeningDisj
| weakeningConj => weakeningConj
| contractionDisj => contractionDisj 
| contractionConj => contractionConj
| permutationDisj => permutationDisj
| permutationConj => permutationConj
| exFalso => exFalso 
| modusPonens prf₁ prf₂ => modusPonens (prf₁.weaken h) (prf₂.weaken h)
| syllogism prf₁ prf₂  => syllogism (prf₁.weaken h) (prf₂.weaken h) 
| importation prf => importation $ prf.weaken h 
| exportation prf => exportation $ prf.weaken h 
| existQuan => existQuan 
| existGen prf => existGen $ prf.weaken h 
| existence => existence 
| singleton => singleton 
| propagationBottom => propagationBottom
| propagationDisj => propagationDisj 
| propagationExist => propagationExist 
| framing prf => framing $ prf.weaken h 
| substitution prf => substitution $ prf.weaken h 
| prefixpoint => prefixpoint
| knasterTarski prf => knasterTarski $ prf.weaken h




section IntuitionisticTheorems 



end IntuitionisticTheorems