import MatchingLogic.Util

set_option autoImplicit false

namespace ML 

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
  prefix:72 "μ" => mu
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

  variable {𝕊 : Type}

  @[simp]
  def muCount : Pattern 𝕊 → ℕ 
  | μ φ => φ.muCount + 1
  | φ;ψ => φ.muCount + ψ.muCount 
  | φ ⇒ ψ => φ.muCount + ψ.muCount 
  | φ ⋀ ψ => φ.muCount + ψ.muCount  
  | φ ⋁ ψ => φ.muCount + ψ.muCount   
  | ∃∃ φ => φ.muCount 
  | _ => 0

  @[simp]
  def existCount : Pattern 𝕊 → ℕ 
  | ∃∃ φ => φ.existCount + 1
  | φ;ψ => φ.existCount + ψ.existCount 
  | φ ⇒ ψ => φ.existCount + ψ.existCount 
  | φ ⋀ ψ => φ.existCount + ψ.existCount  
  | φ ⋁ ψ => φ.existCount + ψ.existCount   
  | μ φ => φ.existCount 
  | _ => 0
  
  @[simp]
  def muDepth : Pattern 𝕊 → ℕ 
  | μ φ => φ.muDepth + 1 
  | φ;ψ => max φ.muDepth ψ.muDepth 
  | φ ⇒ ψ => max φ.muDepth ψ.muDepth 
  | φ ⋀ ψ => max φ.muDepth ψ.muDepth 
  | φ ⋁ ψ => max φ.muDepth ψ.muDepth 
  | ∃∃ φ => φ.muDepth 
  | _ => 0

  @[simp]
  def existDepth : Pattern 𝕊 → ℕ 
  | ∃∃ φ => φ.existDepth + 1 
  | φ;ψ => max φ.existDepth ψ.existDepth 
  | φ ⇒ ψ => max φ.existDepth ψ.existDepth 
  | φ ⋀ ψ => max φ.existDepth ψ.existDepth 
  | φ ⋁ ψ => max φ.existDepth ψ.existDepth 
  | μ φ => φ.existDepth 
  | _ => 0  

  -- This should be an easy result but tedious. We need some linear arithmetic automation.
  example {𝕊} (φ : Pattern 𝕊) : φ.muDepth < φ.muCount := sorry 

  /-
    Following `Benjamin Pierce. Types and Programming Languages`.
  -/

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
    There are two kinds of substitution: evar and svar substitution.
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

section NotationsAndAbbreviations

  def nu {𝕊} (φ : Pattern 𝕊) := ∼μ (∼φ).substSvar 0 (∼0𝒮)
  prefix:72 "ν" => nu 

end NotationsAndAbbreviations



section BoundOccurrences 
  /-
    De Bruijn index `i` has a bound occurrence in `φ` (svar and evar variants)
  -/
  @[simp] 
  def hasBoundOccSvar {𝕊} (φ : Pattern 𝕊) (i : ℕ) (depth : ℕ := 0) : Bool :=
    match φ with 
    | svar j => if j = i  ∧ j < depth then true else false 
    | μ φ => φ.hasBoundOccSvar i (depth + 1)
    | φ ⇒ ψ => φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth
    | φ ; ψ => φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth
    | φ ⋁ ψ => φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth
    | φ ⋀ ψ => φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth
    | ∃∃ φ => φ.hasBoundOccSvar i depth   
    | _ => false 

  @[simp] 
  def hasBoundOccEvar {𝕊} (φ : Pattern 𝕊) (i : ℕ) (depth : ℕ := 0) : Bool :=
    match φ with 
    | svar i => if i = i ∧ i < depth then true else false 
    | ∃∃ φ => φ.hasBoundOccEvar i (depth + 1)
    | φ ⇒ ψ => φ.hasBoundOccEvar i depth ∨ ψ.hasBoundOccEvar i depth
    | φ ; ψ => φ.hasBoundOccEvar i depth ∨ ψ.hasBoundOccEvar i depth
    | φ ⋁ ψ => φ.hasBoundOccEvar i depth ∨ ψ.hasBoundOccEvar i depth
    | φ ⋀ ψ => φ.hasBoundOccEvar i depth ∨ ψ.hasBoundOccEvar i depth
    | μ φ => φ.hasBoundOccEvar i depth   
    | _ => false 

    variable {𝕊 : Type} {φ ψ : Pattern 𝕊} {i : ℕ} {depth : ℕ} 

    /-
      Trivial theorems. Useful for rewriting, etc.
    -/
    theorem bound_occ_svar_impl : (φ ⇒ ψ).hasBoundOccSvar i depth ↔ φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth := by simp 
    theorem bound_occ_svar_conj : (φ ⋀ ψ).hasBoundOccSvar i depth ↔ φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth := by simp 
    theorem bound_occ_svar_disj : (φ ⋁ ψ).hasBoundOccSvar i depth ↔ φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth := by simp 
    theorem bound_occ_svar_appl : (φ ; ψ).hasBoundOccSvar i depth ↔ φ.hasBoundOccSvar i depth ∨ ψ.hasBoundOccSvar i depth := by simp 
    theorem bound_occ_svar_exist : (∃∃ φ).hasBoundOccSvar i depth ↔ φ.hasBoundOccSvar i depth := by simp 
    theorem bound_occ_svar_mu : (μ φ).hasBoundOccSvar i depth ↔ φ.hasBoundOccSvar i (depth + 1) := by simp 
    
    theorem no_bound_occ_svar_of_gt_count_mu_aux {𝕊} {φ : Pattern 𝕊} {i : ℕ} {depth : ℕ} : φ.muCount + depth < i → ¬φ.hasBoundOccSvar i depth := by 
      intros h 
      induction φ generalizing depth with
      | bottom => simp
      | mu ψ ih => 
        dsimp at h 
        have : ∀ {x y : Nat}, x + 1 + y = x + y + 1 := by intros x y; rw [Nat.add_assoc, Nat.add_comm 1 y, ←Nat.add_assoc] 
        rw [this] at h
        have := @ih (depth + 1) (by rw [Nat.add_assoc] at h; assumption)
        simp [*]
      | implication ψ₁ ψ₂ ih₁ ih₂ => 
        dsimp at h
        specialize @ih₁ depth (by rw [Nat.add_comm ψ₁.muCount ψ₂.muCount, Nat.add_assoc, Nat.add_comm] at h; exact (lt_of_add_lt h).1)
        specialize @ih₂ depth (by rw [Nat.add_assoc] at h; exact (lt_of_add_lt h).2)
        simp [*]
      | conjunction ψ₁ ψ₂ ih₁ ih₂ => 
        dsimp at h
        specialize @ih₁ depth (by rw [Nat.add_comm ψ₁.muCount ψ₂.muCount, Nat.add_assoc, Nat.add_comm] at h; exact (lt_of_add_lt h).1)
        specialize @ih₂ depth (by rw [Nat.add_assoc] at h; exact (lt_of_add_lt h).2)
        simp [*]
      | disjunction ψ₁ ψ₂ ih₁ ih₂ => 
        dsimp at h
        specialize @ih₁ depth (by rw [Nat.add_comm ψ₁.muCount ψ₂.muCount, Nat.add_assoc, Nat.add_comm] at h; exact (lt_of_add_lt h).1)
        specialize @ih₂ depth (by rw [Nat.add_assoc] at h; exact (lt_of_add_lt h).2)
        simp [*]
      | application ψ₁ ψ₂ ih₁ ih₂ => 
        dsimp at h
        specialize @ih₁ depth (by rw [Nat.add_comm ψ₁.muCount ψ₂.muCount, Nat.add_assoc, Nat.add_comm] at h; exact (lt_of_add_lt h).1)
        specialize @ih₂ depth (by rw [Nat.add_assoc] at h; exact (lt_of_add_lt h).2)
        simp [*]
      | existential ψ ih => 
        specialize @ih depth h <;> simp [*]
      | svar k => 
        by_cases h' : k = i 
        . simp [*] at * <;> sorry 
        . simp [*] at *   
      | _ => simp

    /-
      If the variable index `i` is greater than the number of `μ` quantifiers in `φ`, 
      then index `i` has no bound occurrences.
    -/
    theorem no_bound_occ_of_gt_count_mu {𝕊} {φ : Pattern 𝕊} {i : ℕ} : φ.muCount < i → ¬φ.hasBoundOccSvar i := 
      no_bound_occ_svar_of_gt_count_mu_aux (depth := 0)
    

    theorem no_bound_occ_svar_of_gt_mu_depth_aux : φ.muDepth + depth < i → ¬φ.hasBoundOccSvar i depth := by
      -- an very specific and boring result on natural numbers
      have local_lemma : ∀ {x y z n: ℕ}, max x y + z < n → x + z < n ∧ y + z < n := sorry  
      intros h 
      induction φ generalizing depth with
      | svar j => 
        simp [*] at *
        by_cases h' : j = i 
        . simp [*]; sorry --easy 
        . simp [*] 
      | mu ψ ih => 
        dsimp at h
        have : ∀ {x y : Nat}, x + 1 + y = x + y + 1 := by intros x y; rw [Nat.add_assoc, Nat.add_comm 1 y, ←Nat.add_assoc] 
        rw [this] at h
        exact @ih (depth + 1) (by rw [Nat.add_assoc] at h; assumption)
      | implication ψ₁ ψ₂ ih₁ ih₂ => 
        have : ψ₁.muDepth + depth < i := (local_lemma h).1 
        specialize ih₁ this 
        have : ψ₂.muDepth + depth < i := (local_lemma h).2
        specialize ih₂ this 
        simp [*]
      | application ψ₁ ψ₂ ih₁ ih₂ => 
        have : ψ₁.muDepth + depth < i := (local_lemma h).1 
        specialize ih₁ this 
        have : ψ₂.muDepth + depth < i := (local_lemma h).2
        specialize ih₂ this 
        simp [*] 
      | conjunction ψ₁ ψ₂ ih₁ ih₂ => 
        have : ψ₁.muDepth + depth < i := (local_lemma h).1 
        specialize ih₁ this 
        have : ψ₂.muDepth + depth < i := (local_lemma h).2
        specialize ih₂ this 
        simp [*] 
      | disjunction ψ₁ ψ₂ ih₁ ih₂ => 
        have : ψ₁.muDepth + depth < i := (local_lemma h).1 
        specialize ih₁ this 
        have : ψ₂.muDepth + depth < i := (local_lemma h).2
        specialize ih₂ this 
        simp [*]
      | existential ψ ih => 
        specialize @ih depth h <;> simp [*]
      | _ => simp

    theorem no_bound_occ_svar_of_gt_mu_depth {𝕊} {φ : Pattern 𝕊} {i : ℕ} : φ.muDepth < i → ¬φ.hasBoundOccSvar i := 
      no_bound_occ_svar_of_gt_mu_depth_aux (depth := 0)

end BoundOccurrences


