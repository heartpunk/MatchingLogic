import MatchingLogic.Variable

set_option autoImplicit false

namespace ML 
/--
  `Pattern 𝕊` is the type of applicative matching μ-logic patterns over a signature `𝕊`.
  It is defined as an inductive type parametrized by a `Type`.
  The signature, `𝕊`, can thus be any `Type`, to be understood as the type of the symbols.
-/
inductive Pattern (𝕊 : Type) where
| /-- `Pattern.evar i` is a element variable with de Bruijn index `i`. -/
  evar : EVar → Pattern 𝕊 
| /-- `Pattern.svar i` is a set variable with de Bruijn index `i`. -/
  svar : SVar → Pattern 𝕊 
| /-- `Pattern.bottom` represents logical falsehood. -/
  bottom : Pattern 𝕊 
| /-- `Pattern.symbol σ` is the pattern over signature `𝕊` constructed from a symbol `σ`, where `σ : 𝕊` -/
  symbol : 𝕊 → Pattern 𝕊 
| /-- `Pattern.application φ ψ` is the application of `φ` in `ψ` -/
  application : Pattern 𝕊 → Pattern 𝕊 → Pattern 𝕊 
| /-- `Pattern.implication φ ψ` is the implication from `φ` to `ψ` -/
  implication : Pattern 𝕊 → Pattern 𝕊 → Pattern 𝕊 
| /-- `Pattern.existential φ` represents to existential quantification on pattern `φ` 
  (where, as usual, the variable becoming bound is the free `evar` with de Bruijn index in `φ`)-/
  existential : EVar → Pattern 𝕊 → Pattern 𝕊 
| /-- `Pattern.mu φ` represents to existential quantification on pattern `φ` 
  (where, as usual, the variable becoming bound is the free `svar` with de Bruijn index in `φ`)-/
  mu : SVar → Pattern 𝕊 → Pattern 𝕊 
deriving DecidableEq, Inhabited

namespace Pattern

section NotationsAndAbbreviations

  variable {𝕊 : Type} (φ ψ : Pattern 𝕊)

  /-- Notation for `Pattern.bottom` -/
  notation "⊥" => bottom 

  /-- Notation for `Pattern.implication` -/
  infixr:60 " ⇒ " => implication

  /-- Notation for `Pattern.application` -/
  infixl:70 " ; " => application

  /-- Notation for `Pattern.existential -/
  notation "∃∃" => existential

  /-- Notation for `Pattern.mu` -/
  notation "μ " => mu

  -- /-- Notation for `Pattern.evar i` -/
  -- notation:max index "ℰ" => evar index 

  -- /-- Notation for `Pattern.svar i` -/
  -- notation:max index "𝒮" => svar index

  /-- Negation of a pattern. -/
  def negation := φ ⇒ ⊥
  prefix:69 "∼" => negation 

  /-- Disjunction of two patterns. -/
  def disjunction := ∼φ ⇒ ψ 
  /-- Notation for `Pattern.disjunction -/
  infixl:65 " ⋁ " => disjunction

  /-- Conjunction of two patterns. -/
  def conjunction := ∼(∼φ ⋁ ∼ψ)
  /-- Notation for `Pattern.conjunction` -/
  infixl:65 " ⋀ " => conjunction

  /-- The canonical "true" pattern, defined as the negation of `⊥`. -/
  def top : Pattern 𝕊 := ∼⊥
  /-- Notation for `Pattern.top` -/
  notation "⊤" => top 

  /-- The equivalence (or bidirectional implication) of two patterns. -/
  def equivalence := (φ ⇒ ψ) ⋀ (ψ ⇒ φ)
  /-- Notation for `Pattern.equivalence` -/
  infix:50 " ⇔ " => equivalence

  /-- Universal quantification over a pattern. -/
  def universal (x : EVar) (φ : Pattern 𝕊) := ∼(∃∃ x (∼φ))
  /-- Notation for `Pattern.universal` -/
  notation "∀∀ " => universal

  instance : Coe EVar (Pattern 𝕊) := ⟨evar⟩

  instance : Coe SVar (Pattern 𝕊) := ⟨svar⟩

end NotationsAndAbbreviations


section Variables

  variable {𝕊 : Type}

  @[simp]
  def evars : Pattern 𝕊 → List EVar 
  | evar x => [x]
  | svar _ => []
  | ∃∃ _ φ => φ.evars  
  | μ _ φ => φ.evars 
  | φ ⇒ ψ | φ ; ψ => φ.evars ++ ψ.evars 
  | _ => [] 

  @[simp]
  def isEvar (φ : Pattern 𝕊) (x : EVar) : Bool := 
  match φ with 
  | evar y => if x = y then true else false 
  | ∃∃ _ φ | μ _ φ => φ.isEvar x 
  | φ ; ψ | φ ⇒ ψ => φ.isEvar x ∨ ψ.isEvar x
  | _ => false 

  theorem evar_equiv_def (φ : Pattern 𝕊) (x : EVar) : x ∈ φ.evars ↔ φ.isEvar x := by 
    induction φ with 
    | evar y => 
      by_cases h : x = y 
      . simp [*]
      . simp [*]
    | _ => simp [*] at *

  @[simp]
  def freeEvars : Pattern 𝕊 → List EVar 
  | evar x => [x]
  | svar _ => []
  | ∃∃ x φ => φ.freeEvars.remove x 
  | μ _ φ => φ.freeEvars 
  | φ ⇒ ψ | φ ; ψ => φ.freeEvars ++ ψ.freeEvars 
  | _ => [] 

  @[simp]
  def isFreeEvar (φ : Pattern 𝕊) (x : EVar) : Bool :=
  match φ with 
  | evar y => if x = y then true else false 
  | svar _ => false 
  | ∃∃ y φ => if x = y then false else φ.isFreeEvar x 
  | μ _ φ => φ.isFreeEvar x
  | φ ⇒ ψ | φ ; ψ => φ.isFreeEvar x ∨ ψ.isFreeEvar x 
  | _ => false

  theorem free_evar_equiv_def (φ : Pattern 𝕊) (x : EVar) : x ∈ φ.freeEvars ↔ φ.isFreeEvar x := by 
    induction φ with 
    | evar y => 
      by_cases h : x = y 
      . simp [*]
      . simp [*]
    | existential y φ' ih => 
      apply Iff.intro <;> intros h 
      . by_cases h' : x = y 
        . dsimp at h
          rw [List.mem_remove_iff] at h 
          rw [h'] at h 
          exact False.elim <| h.2 rfl
        . dsimp at h 
          rw [List.mem_remove_iff] at h 
          have := ih.1 h.1
          simp [*]
      . by_cases h' : x = y 
        . simp [List.mem_remove_iff, *] at *
        . simp [List.mem_remove_iff, *] at * ; assumption
    | _ => simp [*] at *




    all_goals simp [*] at * 


  theorem evar_of_free_evar {φ : Pattern 𝕊} {x : EVar} : φ.isFreeEvar x → φ.isEvar x := by 
    intros h 
    induction φ with 
    | evar y => 
      by_cases h' : x = y <;> simp [*] at * 
    | existential y φ' ih => 
      by_cases h' : x = y
      . simp [*] at * 
      . simp [*] at h 
        specialize ih h 
        simp [*]
    | implication φ₁ φ₂ ih₁ ih₂ | application φ₁ φ₂ ih₁ ih₂ => 
      simp at h 
      cases h with 
      | inl h => 
        specialize ih₁ h
        simp [*]
      | inr h =>
        specialize ih₂ h 
        simp [*]
    | mu _ φ ih => 
      simp at h 
      specialize ih h 
      simp [*]
    | _ => simp [*] at *
  
  @[simp]
  theorem free_var_appl (φ ψ : Pattern 𝕊) (x : EVar) : (φ ; ψ).isFreeEvar x ↔ φ.isFreeEvar x ∨ ψ.isFreeEvar x := by simp

  theorem exists_binds (φ : Pattern 𝕊) (x : EVar) : ¬(∃∃ x φ).isFreeEvar x := by simp

  @[simp]
  def hasBinderOnEvar (φ : Pattern 𝕊) (x : EVar) : Bool := 
  match φ with 
  | ∃∃ y φ => if x = y then true else φ.hasBinderOnEvar x 
  | μ _ φ => φ.hasBinderOnEvar x
  | φ ; ψ | φ ⇒ ψ => φ.hasBinderOnEvar x ∨ ψ.hasBinderOnEvar x 
  | _ => false 

  -- we could also give a recursive definition for this, 
  -- but that's a somewhat complicated definition.
  -- TO DECIDE
  @[simp]
  def isBoundEvar (φ : Pattern 𝕊) (x : EVar) : Bool := φ.isEvar x ∧ ¬φ.isFreeEvar x 

  instance {φ : Pattern Empty} {x : EVar} : Decidable (isFreeEvar φ x) := inferInstance

  @[simp]
  theorem not_free_evar_exist (φ : Pattern 𝕊) (x : EVar) : ¬(∃∃ x φ).isFreeEvar x := by 
    intros h 
    induction φ <;> simp at h  



  @[simp]
  def svars : Pattern 𝕊 → List SVar 
  | evar _ => []
  | svar X => [X]
  | ∃∃ _ φ | μ _ φ => φ.svars  
  | φ ⇒ ψ | φ ; ψ => φ.svars ++ ψ.svars 
  | _ => [] 

  @[simp]
  def isSvar (φ : Pattern 𝕊) (X : SVar) : Bool := 
  match φ with 
  | svar Y => if X = Y then true else false 
  | ∃∃ _ φ | μ _ φ => φ.isSvar X 
  | φ ; ψ | φ ⇒ ψ => φ.isSvar X ∨ ψ.isSvar X
  | _ => false 



  @[simp]
  def freeSvars : Pattern 𝕊 → List SVar 
  | evar _ => []
  | svar X => [X]
  | ∃∃ _ φ => φ.freeSvars 
  | μ X φ => φ.freeSvars.remove X
  | φ ⇒ ψ | φ ; ψ => φ.freeSvars ++ ψ.freeSvars 
  | _ => [] 

  @[simp]
  def isFreeSvar (φ : Pattern 𝕊) (X : SVar) : Bool :=
  match φ with 
  | svar Y => if X = Y then true else false 
  | evar _ => false 
  | μ Y φ => if X = Y then false else φ.isFreeSvar X
  | ∃∃ _ φ => φ.isFreeSvar X
  | φ ⇒ ψ | φ ; ψ => φ.isFreeSvar X ∨ ψ.isFreeSvar X
  | _ => false

  @[simp]
  theorem not_free_svar_mu (φ : Pattern 𝕊) (X : SVar) : ¬(μ X φ).isFreeSvar X := by 
    intros h 
    induction φ <;> simp at h 

  theorem svar_of_free_svar {φ : Pattern 𝕊} {X : SVar} : φ.isFreeSvar X → φ.isSvar X := by 
  intros h 
  induction φ with 
  | svar Y => 
    by_cases h' : X = Y <;> simp [*] at * 
  | mu Y φ' ih => 
    by_cases h' : X = Y
    . simp [*] at * 
    . simp [*] at h 
      specialize ih h 
      simp [*]
  | implication φ₁ φ₂ ih₁ ih₂ | application φ₁ φ₂ ih₁ ih₂ => 
    simp at h 
    cases h with 
    | inl h => 
      specialize ih₁ h
      simp [*]
    | inr h =>
      specialize ih₂ h 
      simp [*]
  | existential _ φ ih => 
    simp at h 
    specialize ih h 
    simp [*]
  | _ => simp [*] at *

  @[simp]
  def getFreshEvar : Pattern 𝕊 → EVar 
  | φ => .getFresh φ.evars 

  -- there are various equivalent definitions of closedness that can be given.
  @[simp]
  def existClosed : Pattern 𝕊 → Prop 
  | φ => ∀ x : EVar, ¬φ.isFreeEvar x 

  @[simp]
  def muClosed : Pattern 𝕊 → Prop 
  | φ => ∀ X : SVar, ¬φ.isFreeSvar X

  /-- Returns the number of `μ`'s present in a pattern. -/
  @[simp]
  def muCount : Pattern 𝕊 → ℕ 
  | μ _ φ => φ.muCount + 1
  | φ ; ψ | φ ⇒ ψ => φ.muCount + ψ.muCount 
  | ∃∃ _ φ => φ.muCount 
  | _ => 0

  /-- Returns the number of `∃`'s present in a pattern. -/
  @[simp]
  def existCount : Pattern 𝕊 → ℕ 
  | ∃∃ _ φ => φ.existCount + 1
  | φ;ψ | φ ⇒ ψ => φ.existCount + ψ.existCount 
  | μ _ φ => φ.existCount 
  | _ => 0
  
  /-- Returns the highest number of nested `μ`'s in a pattern. -/
  @[simp]
  def muDepth : Pattern 𝕊 → ℕ 
  | μ _ φ => φ.muDepth + 1 
  | φ ; ψ | φ ⇒ ψ => max φ.muDepth ψ.muDepth 
  | ∃∃ _ φ => φ.muDepth 
  | _ => 0

  /-- Returns the highest number of nested `∃`'s in a pattern. -/
  @[simp]
  def existDepth : Pattern 𝕊 → ℕ 
  | ∃∃ _ φ => φ.existDepth + 1 
  | φ ; ψ | φ ⇒ ψ => max φ.existDepth ψ.existDepth 
  | μ _ φ => φ.existDepth 
  | _ => 0

end Variables

