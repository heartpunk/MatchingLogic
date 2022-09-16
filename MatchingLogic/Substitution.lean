/- **WARNING** We will probably do a big refactoring of substitution, so this file will change a lot. -/
import MatchingLogic.Pattern 

set_option autoImplicit false 

namespace ML.Pattern 



section 
  variable {𝕊 : Type}


  @[simp]
  def substEvar (φ : Pattern 𝕊) (x : EVar) (χ : Pattern 𝕊) : Pattern 𝕊 := 
  match φ with 
  | evar y => if x = y then χ else evar y
  | v@(svar _) => v 
  | ∃∃ y φ => 
    if x = y then 
      ∃∃ y φ -- don't substitute a bound variable
    else 
      ∃∃ y (φ.substEvar x χ)
  | μ Y φ => μ Y (φ.substEvar x χ)
  | φ ; ψ => (φ.substEvar x χ) ; (ψ.substEvar x χ)
  | φ ⇒ ψ => (φ.substEvar x χ) ⇒ (ψ.substEvar x χ)
  | σ@(symbol _) => σ 
  | ⊥ => bottom

  -- WHICH IS BETTER?
  notation φ "[" x " ⇐ " ψ "]ᵉ" => substEvar φ x ψ
  notation φ "[" x " ⇐ᵉ " ψ "]" => substEvar φ x ψ

  -- TODO: define
  @[simp]
  def substitutableEvar (φ : Pattern 𝕊) (x : EVar) (ψ : Pattern 𝕊) : Bool := sorry 

  inductive SubstitutableEvar : Pattern 𝕊 → EVar → Pattern 𝕊 → Prop where 

  @[simp]
  theorem subst_var_var_eq_self_evar (φ : Pattern 𝕊) (x : EVar) : φ.substEvar x (.evar x) = φ := by
    induction φ with
    | evar y => 
      by_cases h : x = y <;> simp [*]
    | _ => simp [*] 

  
  @[simp]
  theorem subst_not_free_evar (φ : Pattern 𝕊) (x : EVar) (ψ : Pattern 𝕊) (not_fv : ¬φ.isFreeEvar x) : φ.substEvar x ψ = φ := by 
    induction φ with 
    | evar y => 
      by_cases h : x = y 
      . simp [*] at *
      . simp [*] at * 
    | existential y φ' ih => 
      by_cases h : x = y 
      . simp [*] at * 
      . simp [*] at * 
        specialize ih not_fv 
        simp [*] at *
    | implication φ' φ'' ih' ih'' | application φ' φ'' ih' ih'' => 
      simp [*] at *
      specialize ih' not_fv.1 
      specialize ih'' not_fv.2
      simp [*]
    | mu X φ' ih' => 
      simp [*] at * 
      specialize ih' not_fv 
      simp [*]
    | _ => simp [*]


  -- wrong definition 
  @[simp]
  def renameEvar (φ : Pattern 𝕊) (x : EVar) (y : EVar) : Pattern 𝕊 :=
  match φ with 
  | ∃∃ z φ => if x = z then ∃∃ y (φ.renameEvar x y) else ∃∃ z (φ.renameEvar x y)
  | μ X φ => μ X $ φ.renameEvar x y 
  | φ ⇒ ψ => φ.renameEvar x y ⇒ ψ.renameEvar x y 
  | φ ; ψ => φ.renameEvar x y ; ψ.renameEvar x y 
  | φ@_ => φ


  @[simp]
  def substSvar (φ : Pattern 𝕊) (X : SVar) (χ : Pattern 𝕊) : Pattern 𝕊 := 
  match φ with 
  | svar Y => if X = Y then χ else svar Y 
  | v@(evar _) => v 
  | μ Y φ => μ Y φ  
  | ∃∃ x φ => ∃∃ x (φ.substSvar X χ)
  | φ ; ψ => (φ.substSvar X χ) ; (ψ.substSvar X χ)
  | φ ⇒ ψ => (φ.substSvar X χ) ⇒ (ψ.substSvar X χ)
  | σ@(symbol _) => σ 
  | ⊥ => bottom
        

