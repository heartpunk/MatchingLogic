import MatchingLogic.EVar

set_option autoImplicit false

namespace ML 
-- Very badly explained
/--
  `Pattern 𝕊` is the type of applicative matching μ-logic patterns over a signature `𝕊`.
  It is defined as an inductive type parametrized by a `Type`.
  The signature, `𝕊`, can thus be any `Type`, to be understood as the type of the symbols.

  We use de Bruijn indices to represent variables. 
  A bound variable is represented by a natural number. 
  The binder corresponding to `i` is the `i`-th outermost binder, 
  counting from the occurrence of `i` outside. 
  For example 
  `∃ x. ∃ y. ∃ z. x (y z)` corresponds to
  `∃ ∃ ∃ 2 1 0`.

  If an index occurrence is larger than the number of binders under which it occurrs
  (with counting starting from `0`), then it represents a free variable. 
  Free variable are to be understood in order: we talk the first free variable, 
  second, and so on. Free variable occurrence are counted starting from the number of quantifiers 
  under which they occurr.
  # Example #
  `0 ∃ (1 0 (∃ 2 0))` means `x ∃ y. x y ∃ z. x z` where we choses the name `x` for `0`-th free variable.
  Thus, there is only *one* distinct free variable in the pattern above, 
  although it is represent by `0`, `1` and `2` in different scopes. 
  But in all the three scopes above, `0`, `1` and `2` are the *first* free de Bruijn index,
  thus they all correspond to the same "zeroth free variable".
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


section 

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

  instance {φ : Pattern Empty} {x : EVar} : Decidable (isFreeEvar φ x) := inferInstance

  @[simp]
  theorem not_free_evar_exist (φ : Pattern 𝕊) (x : EVar) : ¬(∃∃ x φ).isFreeEvar x := by 
    intros h 
    induction φ <;> simp at h  

  @[simp]
  def freeSvars : Pattern 𝕊 → List SVar 
  | evar _ => []
  | svar X => [X]
  | ∃∃ _ φ => φ.freeSvars 
  | μ X φ => φ.freeSvars.remove X
  | φ ⇒ ψ | φ ; ψ => φ.freeSvars ++ ψ.freeSvars 
  | _ => [] 

  @[simp]
  def getFreshEvar : Pattern 𝕊 → EVar 
  | φ => .getFresh φ.evars 

  @[simp]
  def existClosed : Pattern 𝕊 → Bool 
  | φ => φ.freeEvars.isEmpty

  @[simp]
  def muClosed : Pattern 𝕊 → Bool 
  | φ => φ.freeSvars.isEmpty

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

end 

