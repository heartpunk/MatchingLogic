import MatchingLogic.Definedness 
import MatchingLogic.Substitution

set_option autoImplicit false 

namespace ML

variable {𝕊 : Type} [HasDefined 𝕊] 

/-
  TODO:
  We have two options:
  - require the decidability of `∈` in the definition of `Premises`
  - have `noncomputable` definitions throughot 
  TO DECIDE
-/
noncomputable instance {φ : Pattern 𝕊} {Γ : Premises 𝕊} : Decidable (φ ∈ Γ) := @default _ (Classical.decidableInhabited _)

/-
  We should do it first for closed `ψ` and no knaster-tarksi
-/

/--
  NOT USED YET.

  Describes the conditions on a proof of `Γ ∪ {ψ} ⊢ φ` for the deduction theorem to be applicable on it.
  At the time this means that the proof does not use the Knaster-Tarski rule and that `ψ` is `μ`- and `∃`-closed.
  In the future we should generalize the conditions.
-/
structure AdmissibleForDeductionTheorem {Γ} {φ ψ : Pattern 𝕊} (prf : Γ ∪ {ψ} ⊢ φ) where 
  mu_closed : ψ.muClosed 
  exist_closed : ψ.existClosed 
  no_kt : ¬prf.usesKnasterTarski


open Proof in
noncomputable def deductionTheorem {Γ : Premises 𝕊} [HasDefinedness Γ] {φ ψ : Pattern 𝕊} 
  (hψ_mu : ψ.muClosed) (hψ_exist : ψ.existClosed) (prf : Γ ∪ {ψ} ⊢ φ) (no_kt : ¬prf.usesKnasterTarski) :
  Γ ⊢ ⌊ψ⌋ ⇒ φ := 
match prf with 
| premise hmem => 
  if hmem_φ_Γ : φ ∈ Γ then 
    let p₁ : Γ ⊢ φ := .premise hmem_φ_Γ
    extraPremise p₁
  else 
    have h_φ_eq_ψ : φ = ψ := by 
      cases hmem 
      . contradiction 
      . assumption
    let l : Γ ⊢ ⌊ψ⌋ ⇒ ψ := totalImpl
    h_φ_eq_ψ ▸ totalImpl
| @weakeningDisj _ _ χ₁ χ₂ => 
  extraPremise weakeningDisj
| weakeningConj => extraPremise weakeningConj
| contractionDisj => extraPremise contractionDisj
| contractionConj => extraPremise contractionConj
| permutationDisj => extraPremise permutationDisj 
| permutationConj => extraPremise permutationConj
| exFalso => extraPremise exFalso
| excluddedMiddle => extraPremise excluddedMiddle
| existQuan => extraPremise existQuan
| existence => extraPremise existence 
| singleton => extraPremise singleton 
| propagationBottomLeft => extraPremise propagationBottomLeft
| propagationBottomRight => extraPremise propagationBottomRight
| propagationDisjLeft => extraPremise propagationDisjLeft 
| propagationDisjRight => extraPremise propagationDisjRight
| propagationExistLeft => extraPremise propagationExistLeft 
| propagationExistRight => extraPremise propagationExistRight
| prefixpoint => extraPremise prefixpoint
| @modusPonens _ _ χ χ' prf₁ prf₂ => 
  let prf₁' := deductionTheorem hψ_mu hψ_exist prf₁ (by simp at no_kt ; simp [no_kt]) 
  let prf₂' := deductionTheorem hψ_mu hψ_exist prf₂ (by simp at no_kt ; simp [no_kt])
  modusPonensExtraHyp prf₁' prf₂'
| @syllogism _ _ χ χ' χ'' prf₁ prf₂ => 
  let prf₁' := deductionTheorem hψ_mu hψ_exist prf₁ (by simp at no_kt ; simp [no_kt]) 
  let prf₂' := deductionTheorem hψ_mu hψ_exist prf₂ (by simp at no_kt ; simp [no_kt])
  syllogismExtraHyp prf₁' prf₂'
| importation prf => 
  let prf' := deductionTheorem hψ_mu hψ_exist prf (by simp at no_kt ; simp [no_kt])
  importationExtraHyp prf' 
| exportation prf => 
  let prf' := deductionTheorem hψ_mu hψ_exist prf (by simp at no_kt ; simp [no_kt])
  exportationExtraHyp prf' 
| expansion prf => 
  let prf' := deductionTheorem hψ_mu hψ_exist prf (by simp at no_kt ; simp [no_kt]) 
  expansionExtraHyp prf'
| @framingRight _ _ χ₁ χ₂ c prf => 
  /-
    Following "X. Chen, G. Roșu, Matching μ-Logic, Appendix C, Proof of Theorem 14."
  -/
  let l₁ : Γ ⊢ ⌊ψ⌋ ⇒ χ₁ ⇒ χ₂ := deductionTheorem hψ_mu hψ_exist prf (by simp [*] at * ; assumption)
  let l₂ : Γ ⊢ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := 
    let l₁' : Γ ⊢ ⌈∼ψ⌉ ⋁ ∼⌈∼ψ⌉ := excluddedMiddle 
    let l₂' : Γ ⊢ ⌈∼ψ⌉ ⋁ (χ₁ ⇒ χ₂) := l₁
    let l₃' : Γ ⊢ ⌈∼ψ⌉ ⇒ (χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := 
      let l₁'' : Γ ⊢ ⌈∼ψ⌉ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := disjIntroRight
      let l₂'' : Γ ⊢ ⌈∼ψ⌉ ⋀ χ₁ ⇒ ⌈∼ψ⌉ := conjElimLeft
      let l₃'' : Γ ⊢ ⌈∼ψ⌉ ⋀ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := syllogism l₂'' l₁'' 
      let l₄'' : Γ ⊢ ⌈∼ψ⌉ ⇒ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := exportation l₃''
      l₄''
    let l₄' : Γ ⊢ ∼⌈∼ψ⌉ ⇒ (χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := 
      let l₁'' : Γ ⊢ (⌊ψ⌋ ⇒ χ₁ ⇒ χ₂) ⋁ (⌊ψ⌋ ⇒ χ₁ ⇒ ⌈∼ψ⌉) := toRule disjIntroLeft l₁
      let l₂'' : Γ ⊢ (⌊ψ⌋ ⇒ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := toRule disjImpl2 l₁''
      l₂''
    let l₅' : Γ ⊢ ⌈∼ψ⌉ ⋁ ∼⌈∼ψ⌉ ⇒ (χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := disjIntroAtHyp l₃' l₄' 
    let l₆' : Γ ⊢ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := modusPonens l₁' l₅' 
    l₆'
  let l₃_aux := @ctxImplDefined _ _ Γ (∼ψ) (AppContext.left c .CtxDefined) 
  let l₃ : Γ ⊢ c ; ⌈∼ψ⌉ ⇒ ⌈∼ψ⌉ := l₃_aux
  let l₄ : Γ ⊢ c ; χ₁ ⇒ c ; (χ₂ ⋁ ⌈∼ψ⌉) := framingRight l₂  
  let l₅ : Γ ⊢ c ; χ₁ ⇒ c ; χ₂ ⋁ c ; ⌈∼ψ⌉ := syllogism l₄ propagationDisjLeft 
  let l₆ : Γ ⊢ c ; χ₂ ⋁ c ; ⌈∼ψ⌉ ⇒ c ; χ₂ ⋁ ⌈∼ψ⌉ := expansion l₃ 
  let l₇ : Γ ⊢ c ; χ₁ ⇒ c ; χ₂ ⋁ ⌈∼ψ⌉ := syllogism l₅ l₆  
  let l₈ : Γ ⊢ ⌊ψ⌋ ⇒ c ; χ₁ ⇒ c ; χ₂ := 
    let l₁' : Γ ⊢ c ; χ₁ ⇒ ⌈∼ψ⌉ ⋁ c ; χ₂ := syllogism l₇ permutationDisj 
    let l₂' : Γ ⊢ c ; χ₁ ⇒ ∼⌈∼ψ⌉ ⇒ c ; χ₂ := l₁'
    let l₃' : Γ ⊢ ∼⌈∼ψ⌉ ⇒ c ; χ₁ ⇒ c ; χ₂ := permuteHyps l₂'
    let l₄' : Γ ⊢ ⌊ψ⌋ ⇒ c ; χ₁ ⇒ c ; χ₂ := l₃'
    l₄'
  l₈
| @framingLeft _ _ χ₁ χ₂ c prf => 
  /-
    Following "X. Chen, G. Roșu, Matching μ-Logic, Appendix C, Proof of Theorem 14."
  -/
  let l₁ : Γ ⊢ ⌊ψ⌋ ⇒ χ₁ ⇒ χ₂ := deductionTheorem hψ_mu hψ_exist prf (by simp [*] at * ; assumption)
  let l₂ : Γ ⊢ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := 
    let l₁' : Γ ⊢ ⌈∼ψ⌉ ⋁ ∼⌈∼ψ⌉ := excluddedMiddle 
    let l₂' : Γ ⊢ ⌈∼ψ⌉ ⋁ (χ₁ ⇒ χ₂) := l₁
    let l₃' : Γ ⊢ ⌈∼ψ⌉ ⇒ (χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := 
      let l₁'' : Γ ⊢ ⌈∼ψ⌉ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := disjIntroRight
      let l₂'' : Γ ⊢ ⌈∼ψ⌉ ⋀ χ₁ ⇒ ⌈∼ψ⌉ := conjElimLeft
      let l₃'' : Γ ⊢ ⌈∼ψ⌉ ⋀ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := syllogism l₂'' l₁'' 
      let l₄'' : Γ ⊢ ⌈∼ψ⌉ ⇒ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := exportation l₃''
      l₄''
    let l₄' : Γ ⊢ ∼⌈∼ψ⌉ ⇒ (χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := 
      let l₁'' : Γ ⊢ (⌊ψ⌋ ⇒ χ₁ ⇒ χ₂) ⋁ (⌊ψ⌋ ⇒ χ₁ ⇒ ⌈∼ψ⌉) := toRule disjIntroLeft l₁
      let l₂'' : Γ ⊢ (⌊ψ⌋ ⇒ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := toRule disjImpl2 l₁''
      l₂''
    let l₅' : Γ ⊢ ⌈∼ψ⌉ ⋁ ∼⌈∼ψ⌉ ⇒ (χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉) := disjIntroAtHyp l₃' l₄' 
    let l₆' : Γ ⊢ χ₁ ⇒ χ₂ ⋁ ⌈∼ψ⌉ := modusPonens l₁' l₅' 
    l₆'
  let l₃_aux := @ctxImplDefined _ _ Γ (∼ψ) (AppContext.right c .CtxDefined) 
  let l₃ : Γ ⊢ ⌈∼ψ⌉ ; c ⇒ ⌈∼ψ⌉ := l₃_aux
  let l₄ : Γ ⊢ χ₁ ; c ⇒ (χ₂ ⋁ ⌈∼ψ⌉) ; c := framingLeft l₂  
  let l₅ : Γ ⊢ χ₁ ; c ⇒ χ₂ ; c ⋁ ⌈∼ψ⌉ ; c := syllogism l₄ propagationDisjRight
  let l₆ : Γ ⊢ χ₂ ; c ⋁ ⌈∼ψ⌉ ; c ⇒ χ₂ ; c ⋁ ⌈∼ψ⌉ := expansion l₃ 
  let l₇ : Γ ⊢ χ₁ ; c ⇒ χ₂ ; c ⋁ ⌈∼ψ⌉ := syllogism l₅ l₆  
  let l₈ : Γ ⊢ ⌊ψ⌋ ⇒ χ₁ ; c ⇒ χ₂ ; c := 
    let l₁' : Γ ⊢ χ₁ ; c ⇒ ⌈∼ψ⌉ ⋁ χ₂ ; c := syllogism l₇ permutationDisj 
    let l₂' : Γ ⊢ χ₁ ; c ⇒ ∼⌈∼ψ⌉ ⇒ χ₂ ; c := l₁'
    let l₃' : Γ ⊢ ∼⌈∼ψ⌉ ⇒ χ₁ ; c ⇒ χ₂ ; c := permuteHyps l₂'
    let l₄' : Γ ⊢ ⌊ψ⌋ ⇒ χ₁ ; c ⇒ χ₂ ; c := l₃'
    l₄'
  l₈
| existGen _ prf => sorry
  -- let prf' : (⇑PᵉΓ ∪ {⇑ᵉψ}) ⊢ χ₁ ⇒ ⇑ᵉχ₂ := sorry  
  -- let l₁ : ⇑Pᵉ Γ ⊢ ⇑ᵉ⌊ψ⌋ ⇒ χ₁ ⇒ ⇑ᵉχ₂ := deductionTheorem sorry sorry prf' (sorry)
  -- let l₂ : Γ ⊢ χ₁ ⇒ ⌊ψ⌋ ⇒ ⇑ᵉχ₂ := permuteHyps l₁
  -- let l₂' : Γ ⊢ χ₁ ⇒ ⇑ᵉ(⌊ψ⌋ ⇒ χ₂) := by 
  --   have : ⇑ᵉψ = ψ := sorry 
  --   rw [←this] at l₂
  --   sorry -- easy
  -- let l₃ := existGen l₂'
  -- let l₄ := permuteHyps l₃
  -- l₄  
| knasterTarski prf => False.elim (by simp at no_kt)
| @substitution _ _ χ₁ χ₂ j prf => sorry 
  -- let l₁ := deductionTheorem hψ_mu hψ_exist prf (by simp [*] at * ; assumption)
  -- let l₂ : Γ ⊢ (⌊ψ⌋ ⇒ χ₁).substSvar j χ₂ := @substitution _ _ _ _ j l₁
  -- have : (⌊ψ⌋ ⇒ χ₁).substSvar j χ₂ = ⌊ψ⌋.substSvar j χ₂ ⇒ χ₁.substSvar j χ₂ := by rfl
  -- let l₃ := this ▸ l₂ 
  -- have : ⌊ψ⌋.substSvar j χ₂ = ⌊ψ⌋ := by
  --   have : ⌊ψ⌋.muClosed := by dsimp at hψ_mu hψ_exist ; simp [hψ_mu]
  --   exact Pattern.subst_neg_free_occ ⌊ψ⌋ χ₂ j (this j)
  -- let l₄ := this ▸ l₃
  -- l₄
| _ => sorry 