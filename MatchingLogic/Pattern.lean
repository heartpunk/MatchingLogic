import MatchingLogic.Util

set_option autoImplicit false

namespace ML 
-- Very badly explained
/--
  The type of applicative matching logic patterns over a given signature.
  It is defined as an inductive type parametrized by a `Type`.
  The parameter represent the signature, which can be any `Type`.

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
inductive Pattern (Sign : Type) where
| evar : ℕ → Pattern Sign 
| svar : ℕ → Pattern Sign 
| bottom : Pattern Sign 
| symbol : Sign → Pattern Sign 
| application : Pattern Sign → Pattern Sign → Pattern Sign 
| implication : Pattern Sign → Pattern Sign → Pattern Sign 
| existential : Pattern Sign → Pattern Sign 
| mu : Pattern Sign → Pattern Sign 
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
  notation "∃∃ " => existential 

  /-- Notation for `Pattern.mu` -/
  prefix:72 "μ " => mu

  /-- Notation for `Pattern.evar i` -/
  notation:max index "ℰ" => evar index 

  /-- Notation for `Pattern.svar i` -/
  notation:max index "𝒮" => svar index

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
  def universal := ∼(∃∃ (∼φ))
  /-- Notation for `Pattern.universal` -/
  notation "∀∀ " => universal

end NotationsAndAbbreviations


section 

  variable {𝕊 : Type}

  /-- Returns the number of `μ`'s present in a pattern. -/
  @[simp]
  def muCount : Pattern 𝕊 → ℕ 
  | μ φ => φ.muCount + 1
  | φ ; ψ | φ ⇒ ψ => φ.muCount + ψ.muCount 
  | ∃∃ φ => φ.muCount 
  | _ => 0

  /-- Returns the number of `∃`'s present in a pattern. -/
  @[simp]
  def existCount : Pattern 𝕊 → ℕ 
  | ∃∃ φ => φ.existCount + 1
  | φ;ψ | φ ⇒ ψ => φ.existCount + ψ.existCount 
  | μ φ => φ.existCount 
  | _ => 0
  
  /-- Returns the highest number of nested `μ`'s in a pattern. -/
  @[simp]
  def muDepth : Pattern 𝕊 → ℕ 
  | μ φ => φ.muDepth + 1 
  | φ ; ψ | φ ⇒ ψ => max φ.muDepth ψ.muDepth 
  | ∃∃ φ => φ.muDepth 
  | _ => 0

  /-- Returns the highest number of nested `∃`'s in a pattern. -/
  @[simp]
  def existDepth : Pattern 𝕊 → ℕ 
  | ∃∃ φ => φ.existDepth + 1 
  | φ ; ψ | φ ⇒ ψ => max φ.existDepth ψ.existDepth 
  | μ φ => φ.existDepth 
  | _ => 0

  /-- Returns the list of all set variables occurring in a pattern (ignoring scopes). -/
  @[simp]
  def svars : Pattern 𝕊 → List ℕ
  | svar j => [j]
  | φ ; ψ => φ.svars ++ ψ.svars
  | φ ⇒ ψ => φ.svars ++ ψ.svars 
  | μ φ => φ.svars 
  | ∃∃ φ => φ.svars 
  | _ => []

  /-- Returns the list of all element variables occurring in a pattern (ignoring scopes). -/
  @[simp]
  def evars : Pattern 𝕊 → List ℕ
  | evar j => [j]
  | φ ; ψ => φ.evars ++ ψ.evars
  | φ ⇒ ψ => φ.evars ++ ψ.evars 
  | μ φ => φ.evars 
  | ∃∃ φ => φ.evars 
  | _ => []
  /-- Returns the highest set variable occurring in a pattern. -/
  @[simp]
  def maxSvar : Pattern 𝕊 → Option ℕ := List.maximum? ∘ svars
  
  /-- Returns the highest element variable occurring in a pattern. -/
  @[simp]
  def maxEvar : Pattern 𝕊 → Option ℕ := List.maximum? ∘ evars

  -- This should be an easy result but tedious. We need some linear arithmetic automation.
  example {𝕊} (φ : Pattern 𝕊) : φ.muDepth < φ.muCount := sorry 

end 

section ConvertingToNamedRepresentation

  /-- Determines the names of the free variables when converting from de Bruijn to named representation. -/
  abbrev NamingContext := List String  

  /-- 
    Given a `NamingContext`, returns a name not present in it.
    **DUMMY IMPLEMENTATION**, does not yet satisfy spec.
  -/
  def NamingContext.generateFresh : NamingContext → String 
  | ctx => "x" ++ toString ctx.length 

  /--
    Inserts a fresh name at the head of a `NamingContext`.
  -/
  def NamingContext.shift : NamingContext → NamingContext
  | ctx => ctx.generateFresh :: ctx

  -- might be useful when printing patterns over the empty signature
  instance : ToString Empty := ⟨Empty.rec⟩

  /-- 
    Converts a pattern into a representation with named variables.
    Needs two `NamingContext`'s (i.e. `List String`'s) in order to determine 
    names for the free variables. 
    
    Names for bound variable are dummy-generated.
  -/
  def printWithNames {𝕊 : Type} [ToString 𝕊] (ctxEvar : NamingContext) (ctxSvar : NamingContext) : 
    Pattern 𝕊 → String
  | svar i => ctxSvar.get! i 
  | evar i => ctxEvar.get! i 
  | μ φ => "(μ " ++ ctxSvar.shift.get! 0 ++ ". " ++ (φ.printWithNames ctxEvar ctxSvar.shift) ++ ")"
  | ∃∃ φ => "(∃∃" ++ ctxEvar.shift.get! 0 ++ ". " ++ (φ.printWithNames ctxEvar.shift ctxSvar) ++ ")"
  | φ ; ψ => "(" ++ φ.printWithNames ctxEvar ctxSvar ++ " " ++ ψ.printWithNames ctxEvar ctxSvar ++ ")"
  | φ ⇒ ψ => "(" ++ φ.printWithNames ctxEvar ctxSvar ++ " ⇒ " ++ ψ.printWithNames ctxEvar ctxSvar ++ ")"
  | symbol σ => toString σ
  | ⊥ => "⊥"

  def p : Pattern Unit := (2𝒮 ; μ (0𝒮 ; 3𝒮)) ⇒ 1𝒮
  #eval ((2𝒮 ; μ (0𝒮 ; 3𝒮)) ⇒ 1𝒮 : Pattern Empty).printWithNames ["a", "b", "c"] ["A", "B", "C"]

end ConvertingToNamedRepresentation