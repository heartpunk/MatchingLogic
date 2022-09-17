/- **WARNING** We will probably do a big refactoring of substitution, so this file will change a lot. -/
import MatchingLogic.Pattern 

set_option autoImplicit false 

namespace ML.Pattern 



section EVarSubstitution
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


  -- inductive SubstitutableEvar (x : EVar) (ψ : Pattern 𝕊) : Pattern 𝕊 → Prop where 
  -- | existential (y : EVar) (φ : Pattern 𝕊) : (∃∃ y φ).isFreeEvar x → ¬φ.isFreeEvar x ∧ SubstitutableEvar x ψ φ → SubstitutableEvar x ψ (∃∃ y φ) 

  @[simp]
  def substitutableEvar (x : EVar) (ψ : Pattern 𝕊) : Pattern 𝕊 → Prop 
  | ∃∃ y φ => 
    if (∃∃ y φ).isFreeEvar x then 
      ¬ψ.isFreeEvar x ∧ substitutableEvar x ψ φ 
    else 
      true 
  | μ _ φ => substitutableEvar x ψ φ 
  | φ₁ ; φ₂ | φ₁ ⇒ φ₂ => substitutableEvar x ψ φ₁ ∧ substitutableEvar x ψ φ₂
  | _ => true

  theorem substitutable_evar_of_not_free_occ {φ ψ : Pattern 𝕊} {x : EVar} : ¬φ.isFreeEvar x → substitutableEvar x ψ φ := by 
    intros h 
    induction φ with 
    | existential y φ' ih =>
      -- simp at *
      -- specialize ih h 
      by_cases h' : x = y 
      . simp [*]
      . simp [*] at * 
        simp [*]
    | implication φ₁ φ₂ ih₁ ih₂ | application φ₁ φ₂ ih₁ ih₂ => 
      simp at * 
      exact ⟨ih₁ h.1, ih₂ h.2⟩
    | mu _ φ' ih => 
      simp at * 
      exact ih h 
    | _ => simp 

  theorem substitutable_evar_of_not_occ {φ ψ : Pattern 𝕊} {x : EVar} : ¬φ.isEvar x → substitutableEvar x ψ φ := 
    fun h => substitutable_evar_of_not_free_occ <| contraposition.1 evar_of_free_evar h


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

  
  -- TO DECIDE BETWEEN THE FOLLOWING DEFINITIONS

  @[simp]
  def renameEvar (φ : Pattern 𝕊) (x : EVar) (y : EVar) (boundOcc : Bool := false) : Pattern 𝕊 :=
  match φ with 
  | evar z => 
    if boundOcc then 
      if x = z then evar y else evar z
    else evar z 
  | ∃∃ z φ => if x = z then ∃∃ y (φ.renameEvar x y true) else ∃∃ z (φ.renameEvar x y boundOcc)
  | μ X φ => μ X $ φ.renameEvar x y boundOcc
  | φ ⇒ ψ => φ.renameEvar x y boundOcc ⇒ ψ.renameEvar x y boundOcc
  | φ ; ψ => φ.renameEvar x y boundOcc ; ψ.renameEvar x y boundOcc 
  | φ@_ => φ

  @[simp]
  def renameEvar' (φ : Pattern 𝕊) (x : EVar) (y : EVar) : Pattern 𝕊 :=
  match φ with 
  | ∃∃ z φ => 
    if x = z then 
      ∃∃ y (((φ.renameEvar' x y)).substEvar x y)
    else 
      ∃∃ z (φ.renameEvar' x y)
  | μ X φ => μ X $ φ.renameEvar x y
  | φ ⇒ ψ => φ.renameEvar x y ⇒ ψ.renameEvar x y
  | φ ; ψ => φ.renameEvar x y ; ψ.renameEvar x y 
  | φ@_ => φ

end EVarSubstitution











section SVarSubstitution
  variable {𝕊 : Type}

  @[simp]
  def substSvar (φ : Pattern 𝕊) (X : SVar) (χ : Pattern 𝕊) : Pattern 𝕊 := 
  match φ with 
  | svar Y => if X = Y then χ else svar Y 
  | v@(evar _) => v 
  | μ Y φ => if X = Y then μ Y φ else μ Y (φ.substSvar X χ) 
  | ∃∃ x φ => ∃∃ x (φ.substSvar X χ)
  | φ ; ψ => (φ.substSvar X χ) ; (ψ.substSvar X χ)
  | φ ⇒ ψ => (φ.substSvar X χ) ⇒ (ψ.substSvar X χ)
  | σ@(symbol _) => σ 
  | ⊥ => bottom

  notation φ "[" x " ⇐ " ψ "]ˢ" => substEvar φ x ψ
  notation φ "[" x " ⇐ˢ " ψ "]" => substEvar φ x ψ


  /-- `substitutableForSvarIn X ψ φ ` means that `ψ` is substiutable for `X` in `φ`,
      in other words the substitution `φ[X ⇐ ψ]` is capture-avoiding.
  -/
  @[simp]
  def substitutableForSvarIn (X : SVar) (ψ : Pattern 𝕊) : Pattern 𝕊 → Bool 
  | μ Y φ => 
    if (μ Y φ).isFreeSvar X then 
      ¬ψ.isFreeSvar X ∧ substitutableForSvarIn X ψ φ 
    else 
      true 
  | ∃∃ _ φ => substitutableForSvarIn X ψ φ 
  | φ₁ ; φ₂ | φ₁ ⇒ φ₂ => substitutableForSvarIn X ψ φ₁ ∧ substitutableForSvarIn X ψ φ₂
  | _ => true
  
  theorem substitutable_svar_of_not_free_occ {φ ψ : Pattern 𝕊} {X : SVar} : ¬φ.isFreeSvar X → substitutableForSvarIn X ψ φ := by 
    intros h 
    induction φ with 
    | mu Y φ' ih =>
      -- simp at *
      -- specialize ih h 
      by_cases h' : X = Y 
      . simp [*]
      . simp [*] at * 
        simp [*]
    | implication φ₁ φ₂ ih₁ ih₂ | application φ₁ φ₂ ih₁ ih₂ => 
      simp at * 
      exact ⟨ih₁ h.1, ih₂ h.2⟩
    | existential _ φ' ih => 
      simp at * 
      exact ih h 
    | _ => simp 

  theorem substitutable_svar_of_not_occ {φ ψ : Pattern 𝕊} {X : SVar} : ¬φ.isSvar X → substitutableForSvarIn X ψ φ := 
    fun h => substitutable_svar_of_not_free_occ <| contraposition.1 svar_of_free_svar h

  theorem substitutable_svar_into_closed {φ ψ : Pattern 𝕊} {X : SVar} : φ.muClosed → ψ.substitutableForSvarIn X φ := 
    fun h => substitutable_svar_of_not_free_occ <| h _

  theorem substitutable_svar_of_closed {φ ψ : Pattern 𝕊} {X : SVar} : ψ.muClosed → ψ.substitutableForSvarIn X φ := by 
    intros h 
    induction φ with 
    | mu Y φ' ih => 
      by_cases h' : X = Y 
      . simp [*]
      . specialize h X 
        simp [*]
    | _ => simp [*]


  @[simp]
  theorem subst_var_var_eq_self_svar (φ : Pattern 𝕊) (X : SVar) : φ.substSvar X (.svar X) = φ := by
    induction φ with
    | svar Y => 
      by_cases h : X = Y <;> simp [*]
    | _ => simp [*] 

  
  @[simp]
  theorem subst_not_free_svar (φ : Pattern 𝕊) (X : SVar) (ψ : Pattern 𝕊) (not_fv : ¬φ.isFreeSvar X) : φ.substSvar X ψ = φ := by 
    induction φ with 
    | svar Y => 
      by_cases h : X = Y
      . simp [*] at *
      . simp [*] at * 
    | mu Y φ' ih => 
      by_cases h : X = Y
      . simp [*] at * 
      . simp [*] at * 
        specialize ih not_fv 
        simp [*] at *
    | implication φ' φ'' ih' ih'' | application φ' φ'' ih' ih'' => 
      simp [*] at *
      specialize ih' not_fv.1 
      specialize ih'' not_fv.2
      simp [*]
    | existential _ φ' ih' => 
      simp [*] at * 
      specialize ih' not_fv 
      simp [*]
    | _ => simp [*]


end SVarSubstitution