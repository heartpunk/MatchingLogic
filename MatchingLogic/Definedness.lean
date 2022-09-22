import MatchingLogic.Pattern 
import MatchingLogic.Proof



namespace ML

set_option autoImplicit false 

/--
  Typeclass for signatures `𝕊` containing the definedness symbol, 
  we name it `defined`. 
-/
class HasDefined (𝕊 : Type) where 
  defined : 𝕊

/--
  The canonical signature having `definedness` as its only symbol.
-/
inductive Definedness where 
| defined

instance : HasDefined Definedness := ⟨Definedness.defined⟩

/-- Notation for `Pattern.symbol HasDefined.defined` -/
notation "⌈" φ "⌉" => (Pattern.symbol HasDefined.defined) ; φ 

/--
  The definedness axiom, named simply `definedness`: 
  `∀ x. ⌈x⌉`
-/
def definedness {𝕊} [HasDefined 𝕊] {x : EVar} : Pattern 𝕊 := ∀∀ x ⌈.evar x⌉

section variable {𝕊 : Type} [HasDefined 𝕊] 

  def total (φ : Pattern 𝕊) : Pattern 𝕊 := ∼⌈∼φ⌉
  notation "⌊" φ "⌋" => total φ

  def equal (φ ψ : Pattern 𝕊) : Pattern 𝕊 := ⌊φ ⇔ ψ⌋
  infix:50 " ≡ "  => equal  

  def member (x : EVar) (φ : Pattern 𝕊) : Pattern 𝕊 := ⌈.evar x ⋀ φ⌉
  infix:50 " ∈∈ " => member 

  def included (φ ψ : Pattern 𝕊) : Pattern 𝕊 := ⌊φ ⇒ ψ⌋
  infix:50 " ⊆⊆ " => included

end 

/--
  A set of premises `Γ` over a signature `𝕊` that contains the 
  `defined` symbol satisfies `HasDefinedness` if the definedness axioms belogns to `Γ`.
-/
class HasDefinedness {𝕊} [HasDefined 𝕊] (Γ : Premises 𝕊) where 
  hasDefinedness : ∀ {x}, @definedness _ _ x ∈ Γ 

/--
  Application context of the form `⌈□⌉`.
-/
def AppContext.CtxDefined {𝕊} [HasDefined 𝕊]: AppContext 𝕊 := .left (Pattern.symbol HasDefined.defined) .empty


section PrettyPrinting 
  open Lean PrettyPrinter Delaborator SubExpr 

  /-
    There has to be a sane way to do this so that it handles namespaces
  -/
  def isApplicationOfDefinedSymbolToPattern : TSyntax `term → Bool 
  | `(ML.Pattern.symbol HasDefined.defined)  
  | `(ML.Pattern.symbol bdefined)  
  | `(Pattern.symbol ML.HasDefined.defined)  
  | `(Pattern.symbol HasDefined.defined)  
  | `(Pattern.symbol Mdefined)  
  | `(symbol ML.HasDefined.defined)  
  | `(symbol HasDefined.defined)  
  | `(symbol defined) => true 
  | _ => false

  /--
    Forces the pretty printing of `(symbol defined) ; φ` as `⌈φ⌉`.
  -/
  @[delab app.ML.Pattern.application] def delabDefined : Delab := do 
    let e ← getExpr 
    guard $ e.getAppNumArgs == 3 
    let signature ← withAppFn $ withAppFn $ withAppArg $ Delaborator.delab 
    let first ← withAppFn $ withAppArg Delaborator.delab 
    let second ← withAppArg Delaborator.delab
    if isApplicationOfDefinedSymbolToPattern first then 
      `(⌈$second⌉)
    else 
      `($first ; $second)

end PrettyPrinting


section
  open Proof
  variable {𝕊 : Type} [HasDefined 𝕊] {Γ : Premises 𝕊} {φ ψ χ : Pattern 𝕊} {C : AppContext 𝕊}
    (wfφ : φ.WellFormed := by autowf)

  def equivImplEqual : 
    Γ ⊢ φ ⇔ ψ → 
    Γ ⊢ (φ ≡ ψ) 
    := 
    fun l₁ : Γ ⊢ φ ⇔ ψ => 
    let l₂ : Γ ⊢ ∼⌈∼(φ ⇔ ψ)⌉ := doubleNegCtx sorry (C := .left _ .empty) l₁ 
    let l₃ : Γ ⊢ φ ≡ ψ := l₂
    l₃

  def equalSelf : 
    Γ ⊢ φ ≡ φ := 
    let l₁ : Γ ⊢ φ ⇔ φ := equivSelf  
    let l₂ : Γ ⊢ φ ≡ φ := equivImplEqual l₁ 
    l₂

  variable [HasDefinedness Γ] 

  def definedness' {x : EVar} : Γ ⊢ ⌈.evar x⌉ := 
    let l₁ : Γ ⊢ ∀∀ x ⌈.evar x⌉ := premise sorry HasDefinedness.hasDefinedness  
    let l₂ : Γ ⊢ ∀∀ x ⌈.evar x⌉ ⇒ ⌈.evar x⌉.substEvar x (.evar x) := @univQuan _ _ (⌈.evar x⌉) x x 
    let l₃ : Γ ⊢ ∀∀ x ⌈.evar x⌉ ⇒ ⌈.evar x⌉ := by rw [Pattern.subst_var_var_eq_self_evar] at l₂ ; exact l₂
    modusPonens l₁ l₃ 

  def memberIntro {x : EVar} : 
    Γ ⊢ φ → 
    Γ ⊢ ∀∀ x (x ∈∈ φ) 
    := 
    fun l₁ : Γ ⊢ φ => 
    let l₂ : Γ ⊢ .evar x ⇒ φ := extraPremise sorry (by autowf) l₁
    let l₃ : Γ ⊢ .evar x ⇒ .evar x := implSelf
    let l₄ : Γ ⊢ .evar x ⇒ .evar x ⋀ φ := toRule (toRule conjIntro l₃) l₂
    let l₅ : Γ ⊢ ⌈.evar x⌉ ⇒ ⌈.evar x ⋀ φ⌉ := framing (C := .left _ .empty) l₄
    let l₆ : Γ ⊢ ⌈.evar x⌉ := definedness' 
    let l₇ : Γ ⊢ ⌈.evar x ⋀ φ⌉ := modusPonens l₆ l₅ 
    let l₈ : Γ ⊢ x ∈∈ φ := l₇ 
    let l₈ : Γ ⊢ ∀∀ x (x ∈∈ φ) := univGeneralization l₈ 
    l₈
  -- this take very long to typecheck and even crashes vscode
  -- recommend to left sorried at the moment, unless one wants to to work on its proof



  def ctxImplDefined : Γ ⊢ C[φ] ⇒ ⌈φ⌉ := 
    let x : EVar := EVar.getFresh (φ.evars ++ C.evars)
    -- the following two proof should probably be extracted
    have not_fv_φ : ¬φ.isFreeEvar x := by 
      have : x ∉ φ.evars ++ C.evars := EVar.get_fresh_is_fresh _
      rw [←Pattern.free_evar_equiv_def]
      rw [List.mem_append] at this 
      revert this 
      rw [←contraposition]
      intros h 
      rw [Pattern.free_evar_equiv_def] at h
      rw [Pattern.evar_equiv_def]
      exact Or.inl (Pattern.evar_of_free_evar h)
    have not_fv_C : ¬C.isFreeEvar x := by 
      have : x ∉ φ.evars ++ C.evars := EVar.get_fresh_is_fresh _
      rw [List.mem_append] at this 
      revert this 
      rw [←contraposition]
      intros h 
      rw [AppContext.evar_equiv_def]
      exact Or.inr (AppContext.evar_of_free_evar h)
    let l₁ : Γ ⊢ ⌈x⌉ := definedness' 
    let l₂ : Γ ⊢ ⌈x⌉ ⋁ ⌈φ⌉ := modusPonens l₁ disjIntroLeft
    let l₃ : Γ ⊢ ⌈x ⋁ φ⌉ := toRule (propagtionDisjR (C := .CtxDefined)) l₂ 
    let l₄ : Γ ⊢ ⌈(x ⋀ ∼φ) ⋁ φ⌉ := 
      let aux : ∀ (φ ψ), Γ ⊢ φ ⋁ ψ ⇒ φ ⋀ ∼ψ ⋁ ψ := fun φ ψ => tautology (wf := sorry) <| by 
        intros M _ f _ m 
        simp_rw [Morphism.morphism_impl, Morphism.morphism_disj, Morphism.morphism_conj, Morphism.morphism_neg]
        intros h 
        have := Classical.em <| f ψ m 
        cases this 
        . apply Or.inr 
          assumption
        . apply Or.inl 
          cases h 
          . trivial 
          . contradiction
      let l₁' : Γ ⊢ x ⋁ φ ⇒ (x ⋀ ∼φ) ⋁ φ := aux _ _
      let l₂' : Γ ⊢ ⌈x ⋁ φ⌉ ⇒ ⌈(x ⋀ ∼φ) ⋁ φ⌉ := framingRight sorry l₁' 
      toRule l₂' l₃
    let l₅ : Γ ⊢ ⌈x ⋀ ∼φ⌉ ⋁ ⌈φ⌉ := toRule (propagationDisj (C := .CtxDefined)) l₄ 
    let l₆ : Γ ⊢ C[x ⋀ φ] ⇒ ∼⌈x ⋀ ∼φ⌉ := 
      let l₁' : Γ ⊢ ∼(C[x ⋀ φ] ⋀ ⌈x ⋀ ∼φ⌉) := singleton sorry sorry sorry (C₁ := C) (C₂ := .CtxDefined) 
      let l₂' : Γ ⊢ C[x ⋀ φ] ⇒ ∼⌈x ⋀ ∼φ⌉ := toRule (negConjAsImpl sorry sorry) l₁'
      l₂'
    let l₇ : Γ ⊢ ∼⌈x ⋀ ∼φ⌉ ⇒ ⌈φ⌉ := l₅ 
    let l₈ : Γ ⊢ C[x ⋀ φ] ⇒ ⌈φ⌉ := syllogism sorry sorry sorry l₆ l₇ 
    let l₉ : Γ ⊢ C[x ⋀ φ] ⇒ ⌈φ⌉ := l₈
    let l₁₀ : Γ ⊢ ∃∃ x (C[x ⋀ φ]) ⇒ ⌈φ⌉ := existGen (by simp [*] at * ; assumption) l₉ 
    let l₁₁ : Γ ⊢ φ ⇒ (∃∃ x (x)) ⋀ φ := 
      let l₁' : Γ ⊢ φ ⇒ φ := implSelf 
      let l₂' : Γ ⊢ ∃∃ x (x) := existence 
      let l₃' : Γ ⊢ φ ⇒ ∃∃ x x := extraPremise sorry sorry l₂'
      let l₄' : Γ ⊢ φ ⇒ (∃∃ x x) ⋀ φ := conjIntroRule sorry sorry sorry l₃' l₁' 
      l₄'
    let l₁₂ : Γ ⊢ φ ⇒ ∃∃ x (x ⋀ φ) := syllogism sorry sorry sorry l₁₁ (pushConjInExist not_fv_φ)
    let l₁₃ : Γ ⊢ C[φ] ⇒ C[(∃∃ x (x ⋀ φ))] := framing l₁₂
    let l₁₄ : Γ ⊢ C[(∃∃ x (x ⋀ φ))] ⇒ ⌈φ⌉ := 
      let l₁' : Γ ⊢ C[(∃∃ x (x ⋀ φ))] ⇒ ∃∃ x (C[x ⋀ φ]) := propagationExist sorry not_fv_C
      syllogism sorry sorry sorry l₁' l₁₀ 
    let l₁₅ : Γ ⊢ C[φ] ⇒ ⌈φ⌉ := syllogism sorry sorry sorry l₁₃ l₁₄
    l₁₅
     

  def implDefined : Γ ⊢ φ ⇒ ⌈φ⌉ := ctxImplDefined (C := .empty)

  def totalImpl : Γ ⊢ ⌊φ⌋ ⇒ φ := 
    let l₁ : Γ ⊢ ∼φ ⇒ ⌈∼φ⌉ := implDefined
    let l₂ : Γ ⊢ ∼⌈∼φ⌉ ⇒ ∼∼φ := (negImplIntro) l₁
    let l₃ : Γ ⊢ ⌊φ⌋ ⇒ ∼∼φ := l₂
    syllogism sorry sorry sorry l₃ doubleNegElim 

end 


