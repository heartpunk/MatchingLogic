set_option autoImplicit false

namespace ML 

notation "ℕ" => Nat

inductive Pattern (Sign : Type) where 
| evar : ℕ → Pattern Sign 
| svar : ℕ → Pattern Sign 
| bottom : Pattern Sign 
| symbol : Sign → Pattern Sign 
| application : Pattern Sign → Pattern Sign → Pattern Sign 
| implication : Pattern Sign → Pattern Sign → Pattern Sign 
| conjunction : Pattern Sign → Pattern Sign → Pattern Sign 
| disjunction : Pattern Sign → Pattern Sign → Pattern Sign 
| existential : Pattern Sign → Pattern Sign 
| mu : Pattern Sign → Pattern Sign 
deriving DecidableEq, Inhabited

namespace Pattern

  section NotationsAndAbbreviations
    variable {𝕊 : Type} (φ ψ : Pattern 𝕊)

    notation "⊥" => bottom 
    infixr:60 "⇒" => implication
    infixl:65 "⋁" => disjunction
    infixl:65 "⋀" => conjunction
    infixl:70 ";" => application
    notation "∃∃" => existential 
    notation "μ" => mu
    notation:max index "ℰ" => evar index 
    notation:max index "𝒮" => svar index

    def negation := φ ⇒ ⊥
    prefix:69 "∼" => negation 

    def top : Pattern 𝕊 := ∼⊥
    notation "⊤" => top 

    def equivalence := (φ ⇒ ψ) ⋀ (ψ ⇒ φ)
    infix:50 "⇔" => equivalence

    def universal := ∼(∃∃ (∼φ))
    notation "∀∀" => universal

    -- We need substitution before defining ν 

  end NotationsAndAbbreviations

  section Substitution 

    /-
      Following `Benjamin Pierce. Types and Programming Languages`.
    -/

    variable {𝕊 : Type}

    def countMu : Pattern 𝕊 → ℕ 
    | μ φ => φ.countMu + 1
    | φ;ψ => φ.countMu + ψ.countMu 
    | φ ⇒ ψ => φ.countMu + ψ.countMu 
    | ∃∃ φ => φ.countMu 
    | _ => 0

    def countExists : Pattern 𝕊 → ℕ 
    | ∃∃ φ => φ.countExists + 1
    | φ;ψ => φ.countExists + ψ.countExists 
    | φ ⇒ ψ => φ.countExists + ψ.countExists 
    | μ φ => φ.countExists 
    | _ => 0



    def shiftEvar (φ : Pattern 𝕊) (place : ℕ := 1) (cutoff : ℕ := 0) := 
    match φ with 
    | evar i => if i < cutoff then evar i else evar (i + place)
    | ∃∃ φ => ∃∃ (φ.shiftEvar place (cutoff + 1))
    | μ φ => μ (φ.shiftEvar place cutoff)
    | φ ; ψ => (φ.shiftEvar place cutoff) ; (ψ.shiftEvar place cutoff)
    | φ ⇒ ψ => (φ.shiftEvar place cutoff) ⇒ (ψ.shiftEvar place cutoff)
    | φ ⋀ ψ => (φ.shiftEvar place cutoff) ⋀ (ψ.shiftEvar place cutoff)
    | φ ⋁ ψ => (φ.shiftEvar place cutoff) ⋁ (ψ.shiftEvar place cutoff)
    | φ@_ => φ

    def shiftSvar (φ : Pattern 𝕊) (place : ℕ := 1) (cutoff : ℕ := 0) := 
    match φ with 
    | svar i => if i < cutoff then svar i else svar (i + place)
    | μ φ => μ (φ.shiftSvar place (cutoff + 1))
    | ∃∃ φ => ∃∃ (φ.shiftSvar place cutoff)
    | φ ; ψ => (φ.shiftSvar place cutoff) ; (ψ.shiftSvar place cutoff)
    | φ ⇒ ψ => (φ.shiftSvar place cutoff) ⇒ (ψ.shiftSvar place cutoff)
    | φ ⋀ ψ => (φ.shiftSvar place cutoff) ⋀ (ψ.shiftSvar place cutoff)
    | φ ⋁ ψ => (φ.shiftSvar place cutoff) ⋁ (ψ.shiftSvar place cutoff)
    | φ@_ => φ

    /-
      There are two kinds of substitution, distinguished by the `varKind` parameter: evar and svar substitution.
      `φ.substEvar j χ` is the result of substituting (in a capture-avoiding manner) 
      the `j`-th free element variable of `φ` by `ψ`.

      Analogously for `substSvar`. 

      Note that `evar`s and `svar`s do not interact in any way with one another.
    -/

    def substEvar : Pattern 𝕊 → ℕ → Pattern 𝕊 → Pattern 𝕊 
    | evar i, j, χ => if i = j then χ else evar i 
    | v@(svar _), _, _ => v 
    | ∃∃ φ, j, χ => ∃∃ (substEvar φ (j + 1) χ.shiftEvar)  
    | μ φ, j, χ => μ (φ.substEvar j χ)
    | application φ ψ, j, χ => application (φ.substEvar j χ) (ψ.substEvar j χ)
    | φ ⇒ ψ, j, χ => (φ.substEvar j χ) ⇒ (ψ.substEvar j χ)
    | φ ⋀ ψ, j, χ => (φ.substEvar j χ) ⋀ (ψ.substEvar j χ)
    | φ ⋁ ψ, j, χ => (φ.substEvar j χ) ⋁ (ψ.substEvar j χ)
    | σ@(symbol _), _, _ => σ 
    | bottom, _, _ => bottom

    def substSvar : Pattern 𝕊 → ℕ → Pattern 𝕊 → Pattern 𝕊 
    | v@(evar _), _, _ => v
    | svar i, j, χ => if i = j then χ else svar i
    | ∃∃ φ, j, χ => ∃∃ (φ.substSvar j χ)  
    | μ φ, j, χ => μ (substSvar φ (j + 1) χ.shiftSvar)
    | application φ ψ, j, χ => application (φ.substSvar j χ) (ψ.substSvar j χ)
    | φ ⇒ ψ, j, χ => (φ.substSvar j χ) ⇒ (ψ.substSvar j χ)
    | φ ⋀ ψ, j, χ => (φ.substSvar j χ) ⋀ (ψ.substSvar j χ)
    | φ ⋁ ψ, j, χ => (φ.substSvar j χ) ⋁ (ψ.substSvar j χ)
    | σ@(symbol _), _, _ => σ 
    | bottom, _, _ => bottom

  end Substitution

end Pattern

#check True ∧ True

