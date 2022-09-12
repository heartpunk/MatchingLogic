/- **WARNING** We will probably do a big refactoring of substitution, so this file will change a lot. -/
import MatchingLogic.Pattern 

set_option autoImplicit false 

namespace ML.Pattern 



section 
  variable {𝕊 : Type}

  /- 
    Following `Benjamin Pierce. Types and Programming Languages`.
  -/

  /-
    Do we ever need to substitute a variable other than `0`.
  -/

  /--
    `φ.shiftEvar place cutoff` raises all free element variables with index higher than `cutoff` in a pattern by `place`.
    `place` has default value `1` and `cutoff` has default value `0`,
    so calling `shiftEvar φ` without these argument will raise 
    by `1` all free variables in `φ`.
  -/
  @[simp]
  def shiftEvar (φ : Pattern 𝕊) (place : ℕ := 1) (cutoff : ℕ := 0) := 
  match φ with 
  | evar i => if i < cutoff then evar i else evar (i + place)
  | ∃∃ φ => ∃∃ (φ.shiftEvar place (cutoff + 1))
  | μ φ => μ (φ.shiftEvar place cutoff)
  | φ ; ψ =>  (φ.shiftEvar place cutoff) ; (ψ.shiftEvar place cutoff)
  | φ ⇒ ψ => (φ.shiftEvar place cutoff) ⇒ (ψ.shiftEvar place cutoff)
  | φ@_ => φ

  theorem shift_impl_evar {φ ψ : Pattern 𝕊} (place : ℕ := 1) (cutoff : ℕ := 0) :
    (φ ⇒ ψ).shiftEvar place cutoff = φ.shiftEvar place cutoff ⇒ ψ.shiftEvar place cutoff := by simp

  @[simp]
  def downshiftEvar (φ : Pattern 𝕊) (cutoff : ℕ := 0) :=
  match φ with 
  | evar i => if i < cutoff then evar i else evar i.pred
  | ∃∃ φ => ∃∃ (φ.downshiftEvar (cutoff + 1))
  | μ φ => μ (φ.downshiftEvar cutoff)
  | φ ; ψ => (φ.downshiftEvar cutoff) ; (ψ.downshiftEvar cutoff)
  | φ ⇒ ψ => (φ.downshiftEvar cutoff) ⇒ (ψ.downshiftEvar cutoff)
  | φ@_ => φ

  /-- Notation for `Pattern.shiftEvar -/
  prefix:max "⇑ᵉ" => shiftEvar
  prefix:max "⇑ᵉ₁" => shiftEvar (cutoff := 1)
  /-- Notation for `Pattern.downshiftEvar` -/
  prefix:max "⇓ᵉ" => downshiftEvar 


  @[simp]
  theorem shift_downshift_evar {φ : Pattern 𝕊} {c : ℕ} : (φ.shiftEvar (cutoff := c)).downshiftEvar (cutoff := c) = φ := by 
    induction φ generalizing c with 
    | evar i => 
      by_cases h : i < c 
      . simp [*]
      . have : ¬(i + 1 < c) := not_lt_of_ge $ le_of_not_ge h
        simp [*]
    | existential φ' ih => 
      specialize @ih (c + 1)
      simpa
    | _ => simp [*]

  @[simp]
  theorem shift_cutoff_succ_evar {φ : Pattern 𝕊} (cutoff : ℕ := 0)
    : (φ.shiftEvar (cutoff := cutoff)).shiftEvar (cutoff := cutoff + 1) = (φ.shiftEvar (cutoff := cutoff)).shiftEvar (cutoff := cutoff) := sorry 

  @[simp]
  theorem shift_cutoff_zero_one_evar {φ : Pattern 𝕊} 
    : (φ.shiftEvar).shiftEvar (cutoff := 1) = φ.shiftEvar.shiftEvar := sorry 

  /--
    `φ.shiftSvar place cutoff` raises all free element variables with index higher than `cutoff` in a pattern by `place`.
    `place` has default value `1` and `cutoff` has default value `0`,
    so calling `shiftSvar φ` without these argument will raise 
    by `1` all free variables in `φ`.
  -/
  @[simp]
  def shiftSvar (φ : Pattern 𝕊) (place : ℕ := 1) (cutoff : ℕ := 0) := 
  match φ with 
  | svar i => if i < cutoff then svar i else svar (i + place)
  | μ φ => μ (φ.shiftSvar place (cutoff + 1))
  | ∃∃ φ => ∃∃ (φ.shiftSvar place cutoff)
  | φ ; ψ | φ ⇒ ψ => (φ.shiftSvar place cutoff) ; (ψ.shiftSvar place cutoff)
  | φ@_ => φ

  /-- Notation for `Pattern.shiftSvar` -/
  prefix:max "⇑ˢ" => shiftSvar

  /-
    There are two kinds of substitution: evar and svar substitution.
    `φ.substEvar j χ` is the result of substituting (in a capture-avoiding manner) 
    the `j`-th free element variable of `φ` by `ψ`.

    Analogously for `substSvar`. 

    Note that `evar`s and `svar`s do not interact in any way with one another.
  -/

  /--
    `substEvar φ j χ` substitutes in a capture-avoiding manner all free occurrences of the relatively `j`-th 
    free element variable by the pattern `χ`.
    THe index of a free variable occurrence is counted from the depth 
    (number of binders under which it occurrs).
    We say that a variable with index `i` is relatively the `j`-th if 
    `i = j + b`, where `b` is the number of binders (i.e. existential quantifiers)
    under which the variable occurrs. 
    ### Example: ###
    In the pattern `φ := ∃∃ (∃∃ (0ℰ ; 3ℰ)) ⇒ ∃∃ 2ℰ`,
    the `1`-th free variable refers to both the occurrences of `3ℰ` and `2ℰ`,
    as the firt one is under `2` binders (and `3 - 2 = 1`) and second one under `1` 
    binder (and `3 - 1 = 2`). 
    Thus, substituting variable `1` will give:
    `φ.substEvar 1 ⊥ = ∃∃ (∃∃ (0ℰ ; ⊥)) ⇒ ∃∃ ⊥`.
  -/
  @[simp]
  def substEvar (φ : Pattern 𝕊) (j : ℕ) (χ : Pattern 𝕊) : Pattern 𝕊 := 
  match φ with 
  | evar i => if i = j then χ else evar i 
  | v@(svar _) => v 
  | ∃∃ φ => ∃∃ (substEvar φ (j + 1) χ.shiftEvar)  
  | μ φ => μ (φ.substEvar j χ)
  | φ ; ψ => (φ.substEvar j χ) ; (ψ.substEvar j χ)
  | φ ⇒ ψ => (φ.substEvar j χ) ⇒ (ψ.substEvar j χ)
  | σ@(symbol _) => σ 
  | ⊥ => bottom

  @[simp]
  def substEvar' (φ : Pattern 𝕊) (j : ℕ) (χ : Pattern 𝕊) : Pattern 𝕊 :=
  match φ with 
  | evar i => if i < j then evar i else if j < i then evar (i - 1) else χ.shiftEvar i
  | svar j => svar j 
  | ∃∃ φ => ∃∃ (φ.substEvar' (j + 1) χ)
  | μ φ => μ (φ.substEvar' j χ)
  | φ ⇒ ψ => φ.substEvar' j χ ⇒ ψ.substEvar' j χ
  | φ ; ψ => φ.substEvar' j χ ; ψ.substEvar' j χ
  | symbol σ => symbol σ 
  | ⊥ => ⊥


  
  /--
    `substSvar φ j χ` substitutes in a capture-avoiding manner all free occurrences of the relatively `j`-th 
    free set variable by the pattern `χ`.
    THe index of a free variable occurrence is counted from the depth 
    (number of binders under which it occurrs).
    We say that a variable with index `i` is relatively the `j`-th if 
    `i = j + b`, where `b` is the number of binders (i.e. existential quantifiers)
    under which the variable occurrs. 
    ### Example: ###
    In the pattern `φ := μ (μ (0ℰ ; 3ℰ)) ⇒ μ 2ℰ`,
    the `1`-th free variable refers to both the occurrences of `3ℰ` and `2ℰ`,
    as the firt one is under `2` binders (and `3 - 2 = 1`) and second one under `1` 
    binder (and `3 - 1 = 2`). 
    Thus, substituting variable `1` will give:
    `φ.substSvar 1 ⊥ = μ (μ (0ℰ ; ⊥)) ⇒ μ ⊥`.
  -/
  @[simp]
  def substSvar (φ : Pattern 𝕊) (j : ℕ) (χ : Pattern 𝕊) : Pattern 𝕊 := 
  match φ with 
  | svar i => if i = j then χ else svar i 
  | v@(evar _) => v 
  | μ φ => μ (substSvar φ (j + 1) χ.shiftSvar)  
  | ∃∃ φ => ∃∃ (φ.substSvar j χ)
  | φ ; ψ => (φ.substSvar j χ) ; (ψ.substSvar j χ)
  | φ ⇒ ψ => (φ.substSvar j χ) ⇒ (ψ.substSvar j χ)
  | σ@(symbol _) => σ 
  | ⊥ => bottom
        


  namespace Test2 
    def φ : Pattern Empty := μ (μ (0𝒮 ; 3𝒮)) ⇒ μ 2𝒮
    assert : φ.substSvar 1 ⊥ = μ (μ (0𝒮 ; ⊥)) ⇒ μ ⊥
  end Test2

  /- This definition follows Benjaming Pierce.
     An alternative way seems to exists of defining substitution such that 
     instantiation is simply subsitution of the variable `0`, with no shiftinf required.
     This how it is done in 
     * flypitch: https://github.com/flypitch/flypitch/blob/master/src/fol.lean
     * la girafe sportive: https://github.com/knuton/la-girafe-sportive/blob/master/src/Subst.v

     Maybe we should switch to that approach (if not for other reasons, simply because we have those larger projects as examples of how to use it) 
   -/
  @[simp]  
  def instantiateEvar (φ ψ : Pattern 𝕊) :=
    (φ.substEvar 0 ψ.shiftEvar).downshiftEvar
  -- spec for this: 
  -- if φ ∈ 0...n+1 and ψ ∈ 0...n, then φ[ψ] ∈ 0...n 

  /-- Notation for `Pattern.instantiateEvar -/
  notation φ "[" ψ "]ᵉ" => instantiateEvar φ ψ

  @[simp]
  theorem instantiate_shift_zero_eq_self {φ : Pattern 𝕊} : (⇑ᵉφ)[0ℰ]ᵉ = φ := by 
    induction φ with 
    | evar i => simp 
    | existential φ' ih => 
      have : (φ'.shiftEvar (cutoff := 1)).substEvar 1 2ℰ = φ'.shiftEvar (cutoff := 1) := sorry -- to extract into a theorem
      simp -- why does `simp [*]` not solve it?
      rw [this]
      rw [shift_downshift_evar]
    | implication φ₁ φ₂ ih₁ ih₂ | application φ₁ φ₂ ih₁ ih₂ => 
      simp [*] at *
      rw [ih₁, ih₂]
      trivial
    | mu => simpa [*] 
    | _ => simp [*]





  /--
    `hasFreeOccSvar φ j` return `true` if a **relatively** `j`-th free set variable 
    occurrs in `φ` and `false` otherwise.
  -/
  @[simp]
  def hasFreeOccSvar (φ : Pattern 𝕊) (j : ℕ) : Bool := 
  match φ with 
  | svar i => if i = j then true else false 
  | μ φ => φ.hasFreeOccSvar (j + 1)
  | φ ; ψ | φ ⇒ ψ => φ.hasFreeOccSvar j ∨ ψ.hasFreeOccSvar j
  | ∃∃ φ => φ.hasFreeOccSvar j
  | _ => false 

  /--
    `hasFreeOccEvar φ j` return `true` if a **relatively** `j`-th free element variable 
    occurrs in `φ` and `false` otherwise.
  -/
  @[simp]
  def hasFreeOccEvar (φ : Pattern 𝕊) (j : ℕ) : Bool := 
  match φ with 
  | evar i => if i = j then true else false 
  | ∃∃ φ => φ.hasFreeOccEvar (j + 1)
  | φ ; ψ | φ ⇒ ψ => φ.hasFreeOccEvar j ∨ ψ.hasFreeOccEvar j
  | μ φ => φ.hasFreeOccEvar j
  | _ => false 

  @[simp]
  def countFreeOccSvar (φ : Pattern 𝕊) (j : ℕ) : ℕ := 
  match φ with 
  | svar i => if i = j then 1 else 0
  | μ φ => φ.countFreeOccSvar (j + 1)
  | φ ; ψ | φ ⇒ ψ => φ.countFreeOccSvar j + ψ.countFreeOccSvar j
  | ∃∃ φ => φ.countFreeOccSvar j
  | _ => 0

  /--
    `muClosed φ` holds if no index `i` occurrs as a free set variable in `φ`.
  -/
  def muClosed (φ : Pattern 𝕊) : Prop := 
    ∀ i : ℕ, ¬φ.hasFreeOccSvar i 

  def existClosed (φ : Pattern 𝕊) : Prop := 
    ∀ i : ℕ, ¬φ.hasFreeOccEvar i

  def φ₀ : Pattern Empty := μ 0𝒮 ⇒ ⊥ 
  theorem th : muClosed (μ 0𝒮 ⇒ ⊥ : Pattern Empty) := by 
    intros i 
    simp  
    exact PLift.down_up false

  section 
    variable {𝕊 : Type} {φ ψ : Pattern 𝕊} (hφ : φ.muClosed) (hψ : ψ.muClosed)

    attribute [simp] muClosed in
    theorem mu_closed_application : muClosed (φ ; ψ) := by 
      intros i 
      specialize hφ i 
      specialize hψ i 
      simp [*]
    
    theorem mu_closed_symbol (σ : 𝕊) : muClosed (symbol σ) := by simp
  end 

  namespace Test3 
    def φ₀ : Pattern Empty := μ (0𝒮 ; 2𝒮)
    assert : φ₀.hasFreeOccSvar 1 = true 
  end Test3 

  @[simp]
  theorem shift_evar_closed (φ : Pattern 𝕊) (place cutoff : ℕ) : φ.existClosed → φ.shiftEvar place cutoff = φ := sorry 

  /--
    If `i` (counted relatively) does not occurr free in `φ`,
    then substituting `i` leaves `φ` unchanged.
  -/
  theorem subst_neg_free_occ (φ ψ : Pattern 𝕊) (i : ℕ) :
    ¬φ.hasFreeOccSvar i → φ.substSvar i ψ = φ 
  := by 
    intros h 
    induction φ generalizing ψ i with 
    | svar j => 
      by_cases h' : j = i 
      . simp [*] at * 
      . simp [*]
    | mu φ ih => 
      simp [*] at *  
      specialize ih ψ.shiftSvar (i + 1) h
      exact ih 
    | application χ₁ χ₂ ih₁ ih₂ | implication χ₁ χ₂ ih₁ ih₂ => 
      simp at h 
      simp at ih₁ ih₂
      specialize ih₁ ψ i h.1
      specialize ih₂ ψ i h.2 
      simp [*]
    | existential χ ih => 
      specialize ih ψ i h
      simp [*]
    | _ => 
      simp [*]
  
  @[simp]
  theorem subst_self_evar (φ : Pattern 𝕊) (j : ℕ) : φ.substEvar j (.evar j) = φ := by 
    induction φ generalizing j with 
    | evar i => 
      by_cases h : i = j <;> simp [*]
    | existential φ' ih => 
      specialize ih (j + 1)
      simp [Nat.not_lt_zero, *]
    | _ => simp [*]

end

  namespace Test1
    def φ : Pattern Empty := ∃∃ (∃∃ (0ℰ ; 1ℰ ; 2ℰ ; 3ℰ)) ⇒ ∃∃ 2ℰ
    -- assert : φ.substEvar 1 ⊥ = ∃∃ (∃∃ (0ℰ ; ⊥)) ⇒ ∃∃ ⊥
    def ψ : Pattern Empty := ∃∃ 1ℰ ⇒ ∃∃ 2ℰ

    #reduce φ.substEvar' 0 ψ
    #reduce φ.substEvar 0 ψ   
    #reduce φ.instantiateEvar ψ  

    assert : φ.substEvar' 0 ψ = φ.instantiateEvar ψ
    #reduce ⇑ᵉ(φ.instantiateEvar 0ℰ)
    #reduce ((⇑ᵉφ).instantiateEvar 0ℰ)
    #reduce φ
  end Test1