import MatchingLogic.Util
import MatchingLogic.Pattern
import MatchingLogic.Proof 
import MatchingLogic.PrettyPrinterOptions
import MatchingLogic.Substitution

namespace ML

set_option autoImplicit false 
set_option Pattern.pp_interpret_hiding false


structure Interpretation (𝕊 : Type) (M : Type) where 
  evalSymb : 𝕊 → Set M 
  evalApp : M → M → Set M 

structure Valuation (M : Type) where 
  evalEvar : EVar → M 
  evalSvar : SVar → Set M 
  
variable {𝕊 : Type} {M : Type}

def lfp { M : Type } : (Set M → Set M) → Set M := sorry 
def raiseFunction { M : Type } (f : M → M → Set M) : Set M → Set M → Set M := 
  fun A B m => ∃ a ∈ A, ∃ b ∈ B, f a b m


@[simp]
def Pattern.interpret (I : Interpretation 𝕊 M) (eval : Valuation M) (φ : Pattern 𝕊) : Set M :=
match φ with 
| evar x => { eval.evalEvar x }
| ∃∃ x φ => fun m => ∃ a : M, φ.interpret I ⟨(Function.update eval.evalEvar x a), eval.evalSvar⟩ m
| μ X φ => lfp $ (fun A : Set M => φ.interpret I ⟨eval.evalEvar, (Function.update eval.evalSvar X A)⟩)
| φ ⇒ ψ => fun m => (φ.interpret I eval m) → (ψ.interpret I eval m)
| symbol σ => I.evalSymb σ
| svar i => eval.evalSvar i
| p₁;p₂ => fun m => ∃ a : M, ∃ b : M, (p₁.interpret I eval a) ∧ (p₂.interpret I eval b) ∧ I.evalApp a b m -- bypass the explicit use of `raiseFunction`, maybe is easier
| ⊥ => fun _ => False

/-- 
  Notation for `Pattern.interpret` which purposefully hides all the other parameters beyond the pattern
  (like the interpretation, variable valuation, etc.) as in most cases those are fixed and only obscure the view. 
  The notation is never to be typed; it is just for printing purposes. 
  Use `set_option pp_interpret_hiding false` to disable this pretty printing.   
-/
notation "∥" φ "//" e ", " I "∥" => Pattern.interpret I e φ
notation "∥" φ "∥" => _ 
open Lean PrettyPrinter Delaborator SubExpr in 
@[delab app.ML.Pattern.interpret] 
def delabInterpret : Delab := do 
  let e ← getExpr 
  guard $ e.getAppNumArgs == 6 -- careful: `Pattern.interpret` has actually `6` arguments, because `Set M` means `M → Prop`.
  let ppInterpretHiding ← getBoolOption Pattern.pp_interpret_hiding.name
  guard ppInterpretHiding 
  let pattern ← withAppFn $ withAppArg delab --the second last argument 
  `(∥$pattern∥)

variable (φ : Pattern Empty)

def Valuation.satifies (I : Interpretation 𝕊 M) (eval : Valuation M) : Pattern 𝕊 → Prop := 
  fun φ => ∀ m : M, φ.interpret I eval m

notation I "_at_" eval "⊧ᴵ" φ => Valuation.satifies I eval φ

@[simp]
def Interpretation.satisfies (I : Interpretation 𝕊 M) : Pattern 𝕊 → Prop :=
  fun φ => ∀ eval : Valuation M, I _at_ eval ⊧ᴵ φ

infix:(arrow_precedence + 1) " ⊧ᴵ " => Interpretation.satisfies

@[simp]
def Interpretation.satisfiesAll (I : Interpretation 𝕊 M) : Premises 𝕊 → Prop := 
  fun Γ => ∀ γ ∈ Γ, I ⊧ᴵ γ

infix:(arrow_precedence + 1) " ⊧ᴵP " => Interpretation.satisfiesAll

-- todo: better names 

@[simp]
def entails (Γ : Premises 𝕊) (φ : Pattern 𝕊) : Prop := 
  ∀ {M : Type} [Inhabited M] {I : Interpretation 𝕊 M}, I ⊧ᴵP Γ → I ⊧ᴵ φ

def substEVarValuation { M : Type } (eval : Valuation M) (x : EVar) (a : M) (arg : EVar) := if arg == x then a else eval.evalEvar arg 

infix:(arrow_precedence + 1) " ⊧ " => entails 

attribute [simp] or_def_imp_neg in
section 

  variable {Γ : Premises 𝕊} {φ ψ : Pattern 𝕊} {I : Interpretation 𝕊 M} {e : Valuation M}

  set_option Pattern.pp_interpret_hiding true  

  @[simp] 
  theorem interpret_bottom : ∀ {m : M}, ⊥.interpret I e m ↔ False := by simp

  
  @[simp]
  theorem interpret_neg : ∀ {m : M}, (∼φ).interpret I e m ↔ ¬φ.interpret I e m := by 
    intros m ; apply Iff.intro <;> (intros h ; simpa)

  @[simp]
  theorem interpret_impl : ∀ {m : M}, (φ ⇒ ψ).interpret I e m ↔ (φ.interpret I e m → ψ.interpret I e m) := by simp

  @[simp]
  theorem interpret_disj: ∀ {m : M}, (φ ⋁ ψ).interpret I e m ↔ φ.interpret I e m ∨ ψ.interpret I e m := by 
    intros m
    apply Iff.intro <;> intros h 
    . simpa 
    . rw [or_def_imp_neg] at h
      exact h

  -- all these kind of trivialities were very easy to solve Lean 3
  @[simp]
  theorem interpret_conj : ∀ {m : M}, (φ ⋀ ψ).interpret I e m ↔ φ.interpret I e m ∧ ψ.interpret I e m := sorry  

  -- ∃ x φ 
  set_option Pattern.pp_interpret_hiding false in 
  theorem interpret_exists_evar : ∀ {m : M} {x : EVar}, (∃∃ x φ).interpret I e m ↔ ∃ a : M, φ.interpret I ⟨ substEVarValuation e x a, e.evalSvar ⟩  m := by 
    sorry 
    -- intros 
    -- dsimp at * 
    -- apply Iff.intro 
    -- . intro 
    --   simp  
    -- . intro 
    --   simp 

  theorem weakening_disj_sound : Γ ⊧ φ ⇒ φ ⋁ ψ := by 
    intros _ _ _ _ _ _ _
    simp [*]

  theorem weakening_conj_sound : Γ ⊧ φ ⋀ ψ ⇒ φ := by 
    intros _ _ _ _ _ _ h 
    rw [interpret_conj] at h
    cases h <;> assumption 

  theorem contraction_disj_sound : Γ ⊧ φ ⋁ φ ⇒ φ := by 
    intros _ _ _ _ _ _ h 
    rw [interpret_disj] at h 
    cases h <;> assumption 

  theorem contraction_conj_sound : Γ ⊧ φ ⇒ φ ⋀ φ := by 
    intros _ _ _ _ _ _ h 
    rw [interpret_conj] at *
    simp at * 
    assumption 
  
  theorem permutation_disj_sound : Γ ⊧ φ ⋁ ψ ⇒ ψ ⋁ φ := by 
    intros _ _ _ _ _ _ h 
    rw [interpret_disj]  
    rwa [interpret_disj, Or.comm] at h

  theorem permutation_conj_sound : Γ ⊧ φ ⋀ ψ ⇒ ψ ⋀ φ := by 
    intros _ _ _ _ _ _ h 
    rw [interpret_conj] at h 
    rw [And.comm] at h
    rw [interpret_conj] at *
    assumption 

  theorem exFalso_sound : Γ ⊧ ⊥ ⇒ φ := by 
    intros _ _ _ _ _ _ h 
    rw [interpret_bottom] at h
    exact False.elim h 

  theorem excluddedMiddle_sound : Γ ⊧ φ ⋁ ∼φ := by 
    intros _ _ _ _ _ _ h 
    rw [interpret_neg] at h 
    assumption 
    
  theorem modus_ponens_sound : Γ ⊧ φ → Γ ⊧ φ ⇒ ψ → Γ ⊧ ψ := by 
    intros h₁ h₂ M _ I hΓ e m 
    specialize h₁ hΓ e m 
    specialize h₂ hΓ e m 
    rw [interpret_impl] at h₂
    exact h₂ h₁

  theorem syllogism_sound { χ : Pattern 𝕊 } : Γ ⊧ φ ⇒ ψ → Γ ⊧ ψ ⇒ χ → Γ ⊧ φ ⇒ χ := by 
    intros h₁ h₂ M _ I hΓ e m 
    specialize h₁ hΓ e m 
    specialize h₂ hΓ e m 
    rw [interpret_impl] at h₁ 
    rw [interpret_impl] at h₂ 
    rw [interpret_impl] at * 
    exact λ x => h₂ $ h₁ x

  theorem importation_sound { χ : Pattern 𝕊 } : Γ ⊧ φ ⇒ ψ ⇒ χ → Γ ⊧ (φ ⋀ ψ) ⇒ χ := by 
    intros h₀ _ _ _ I eval h 
    rw [interpret_impl] 
    rw [interpret_conj]
    exact λ x => And.elim (h₀ I eval h) x

  theorem exportation_sound { χ : Pattern 𝕊 } : Γ ⊧ (φ ⋀ ψ) ⇒ χ → Γ ⊧ φ ⇒ ψ ⇒ χ := by 
    intros h₀ _ _ I hΓ eval h 
    specialize h₀ hΓ eval h 
    rw [interpret_impl, interpret_conj] at h₀
    rw [interpret_impl, interpret_impl] at *
    intros hφ hψ
    exact h₀ $ And.intro hφ hψ

  theorem expansion_sound { χ : Pattern 𝕊 } : Γ ⊧ φ ⇒ ψ → Γ ⊧ χ ⋁ φ ⇒ χ ⋁ ψ := by 
    intros h₀ _ _ I hΓ eval h 
    specialize h₀ hΓ eval h 
    rw [interpret_impl] at h₀
    rw [interpret_impl, interpret_disj, interpret_disj] at *
    intro hφorψ
    apply Or.elim hφorψ 
    . exact Or.inl  
    . intro hφ 
      exact Or.inr $ h₀ hφ


  set_option Pattern.pp_interpret_hiding false in 
  @[simp]
  theorem subf_xy_eq_eval_xey {x y : EVar} { m : M } : Pattern.substitutableForEvarIn x y φ →  
    Pattern.interpret I e (Pattern.substEvar φ x y) m = φ.interpret I ⟨ substEVarValuation e x $ e.evalEvar y, e.evalSvar ⟩ m := by
    intro h
    induction φ 
    case evar z => 
      by_cases x_eq_y : x = z
      . sorry 
      . sorry 
    . sorry 
    . rw [interpret_bottom] 
      simp [Pattern.subst_not_free_evar]
    . sorry 
    . sorry 
    . sorry 
    . sorry 
    . sorry 

  set_option Pattern.pp_interpret_hiding false in 
  theorem existQuan_sound {x y : EVar} : Pattern.substitutableForEvarIn x y φ → Γ ⊧ φ[x ⇐ᵉ Pattern.evar y] ⇒ ∃∃ x φ := by 
    intros h₁ h₀ _ _ _ hΓ eval h 
    rw [interpret_exists_evar] at *
    rw [subf_xy_eq_eval_xey] at * 
    use (Valuation.evalEvar hΓ y)
    exact h₁ 


  theorem propagationBottomLeft_sound {c : Pattern 𝕊} : Γ ⊧ c ; ⊥ ⇒ ⊥ := by 
    intros _ _ _ _ _ _ h 
    cases h with | intro _ hexists =>
    cases hexists with | intro _ hand =>
    cases hand with | intro _ hbot =>
    cases hbot with | intro hleftbot _ =>  
    assumption 

    

  set_option Pattern.pp_interpret_hiding false in 
  theorem framing_right_sound {χ} : Γ ⊧ φ ⇒ ψ → Γ ⊧ χ ; φ ⇒ χ ; ψ := by 
    intros h 
    intros M _ I hΓ e m hφ
    dsimp at hφ ⊢
    cases hφ with | _ a ha => 
    cases ha with | _ b hb =>
    cases hb with | _ ha hb => 
    cases hb with | _ hb happ => 
    use a 
    use b 
    apply And.intro 
    . exact ha 
    . dsimp at h 
      specialize h hΓ e b
      rw [interpret_impl] at h
      exact ⟨h hb, happ⟩
 
--  set_option Pattern.pp_interpret_hiding false in 
  theorem framing_left_sound {χ} : Γ ⊧ φ ⇒ ψ → Γ ⊧ φ ; χ ⇒ ψ ; χ := by
    intros h 
    intros M _ I hΓ e m hφ
    dsimp at hφ ⊢ 
    cases hφ with | _ a ha => 
    cases ha with | _ b hb =>
    cases hb with | _ ha hb => 
    cases hb with | _ hb happ => 
    use a 
    use b 
    apply And.intro 
    . specialize h hΓ e a 
      dsimp at h 
      let hha := h ha 
      assumption  
    . trivial 

  instance : Morphism (Pattern.interpret I e) where
    morphism_false := fun _ => interpret_bottom
    morphism_impl := fun _ _ _ => interpret_impl 

  theorem tautology_sound [Inhabited M] : Tautology φ → Γ ⊧ φ := by 
    intro htaut
    intros _ _ _ _ _ m 
    exact htaut _ m
    

  -- set_option Pattern.pp_interpret_hiding false in 
  -- example (e₁ e₂ : Valuation M) : (∀ x : EVar, Pattern.isFreeEvar φ x → e₁.evalEvar x = e₂.evalEvar x) → φ.interpret I e₁ = φ.interpret I e₂ := by 
  --   intros h 
  --   induction φ with 
  --   | evar x => simp [*] 
  --   | svar X => sorry 
  --   | bottom => sorry 
  --   | symbol σ => sorry 
  --   | application a₁ a₂ => sorry 
  --   | implication h₁ h₂ => sorry 
  --   | existential x φ' ih => 
  --     dsimp
  --     ext m
  --     simp at h
  --     have : ∀ a, Function.update e₁.evalEvar a = Function.update e₂.evalEvar a := sorry 
  --     rw [this]
  --   | mu x φ' ih => sorry 

end 

#check @tautology_sound


theorem Proof.soundness [Inhabited M] {Γ : Premises 𝕊} {φ : Pattern 𝕊} : Γ ⊢ φ → Γ ⊧ φ 
| premise _ => sorry 
| tautology taut => tautology_sound taut
-- | weakeningDisj => weakening_disj_sound 
-- | weakeningConj => weakening_conj_sound 
-- | contractionDisj => contraction_disj_sound 
-- | contractionConj => contraction_conj_sound
-- | permutationDisj => permutation_disj_sound 
-- | permutationConj => permutation_conj_sound 
-- | exFalso => exFalso_sound 
-- | excluddedMiddle => excluddedMiddle_sound 
| modusPonens prf₁ prf₂ => modus_ponens_sound prf₁.soundness prf₂.soundness 
| syllogism prf₁ prf₂ => syllogism_sound prf₁.soundness prf₂.soundness
| importation prf => importation_sound prf.soundness
| exportation prf => exportation_sound prf.soundness  
| expansion prf => expansion_sound prf.soundness 
| existQuan => sorry --existQuan_sound 
| existGen _ prf => sorry 
| univQuan => sorry 
| univGen _ prf => sorry 
| existence => sorry 
| singleton => sorry 
| propagationBottomLeft => propagationBottomLeft_sound 
| propagationBottomRight => sorry 
| propagationDisjLeft => sorry 
| propagationDisjRight => sorry 
| propagationExistLeft => sorry 
| propagationExistRight => sorry 
-- | framing prf => sorry 
| framingLeft prf => framing_left_sound prf.soundness   
| framingRight prf => framing_right_sound prf.soundness 
| substitution prf₁ prf₂ => sorry 
| prefixpoint => sorry 
| knasterTarski prf₁ prf₂ => sorry 