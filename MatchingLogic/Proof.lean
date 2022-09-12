import MatchingLogic.Pattern 
import MatchingLogic.Substitution
import MatchingLogic.WellFormed
import MatchingLogic.AppContext
import MatchingLogic.Premises
import MatchingLogic.PrettyPrinterPattern

set_option autoImplicit false

namespace ML 


-- We probably should add well-formedness condition on all involved patterns 
-- so that only `Γ ⊢ φ` implies `WellFormed φ`.
inductive Proof {𝕊 : Type} : Premises 𝕊 → Pattern 𝕊 → Type 
| premise {Γ} {φ : Pattern 𝕊} : φ ∈ Γ → Proof Γ φ
-- Propositional Axioms 
| weakeningDisj {Γ} {φ ψ} : Proof Γ $ φ ⇒ φ ⋁ ψ 
| weakeningConj {Γ} {φ ψ} : Proof Γ $ φ ⋀ ψ ⇒ φ 
| contractionDisj {Γ} {φ} : Proof Γ $ φ ⋁ φ ⇒ φ 
| contractionConj {Γ} {φ} : Proof Γ $ φ ⇒ φ ⋀ φ  
| permutationDisj {Γ} {φ ψ} : Proof Γ $ φ ⋁ ψ ⇒ ψ ⋁ φ 
| permutationConj {Γ} {φ ψ} : Proof Γ $ φ ⋀ ψ ⇒ ψ ⋀ φ
| exFalso {Γ} {φ} : Proof Γ $ ⊥ ⇒ φ
| excluddedMiddle {Γ} {φ} : Proof Γ $ φ ⋁ ∼φ
-- Propositional rules 
| modusPonens {Γ} {φ ψ} : Proof Γ φ → Proof Γ (φ ⇒ ψ) → Proof Γ ψ 
| syllogism {Γ} {φ ψ χ} : Proof Γ (φ ⇒ ψ) → Proof Γ (ψ ⇒ χ) → Proof Γ (φ ⇒ χ)
| importation {Γ} {φ ψ χ} : Proof Γ (φ ⇒ ψ ⇒ χ) → Proof Γ (φ ⋀ ψ ⇒ χ)
| exportation {Γ} {φ ψ χ} : Proof Γ (φ ⋀ ψ ⇒ χ) → Proof Γ (φ ⇒ ψ ⇒ χ) 
| expansion {Γ} {φ ψ χ} : Proof Γ (φ ⇒ ψ) → Proof Γ (χ ⋁ φ ⇒ χ ⋁ ψ) 
-- FOL 
-- | existQuan {φ ψ} : Proof Γ $ φ.substEvar 0 ψ ⇒ ∃∃ φ 
-- ** WARNING: ** the existential rule is probably unsound as it stands. 
-- We need to figure out how to properly do it. 
| existQuan {Γ} {φ} {i} : Proof Γ (φ[.evar i]ᵉ ⇒ ∃∃ φ)
| existGen {Γ} {φ ψ} : Proof (⇑PᵉΓ) (φ ⇒ ⇑ᵉψ) → Proof Γ ((∃∃ φ) ⇒ ψ)
-- it should probably be formulated as:
-- | existGen {φ ψ} : Proof ⇑ᵉΓ (φ ⇒ ⇑ᵉψ) → Proof Γ (∃∃ φ ⇒ ψ)
| univQuan {Γ} {φ} {i} : Proof Γ $ ∀∀ φ ⇒ φ.substEvar 0 (.evar i)
| univGen {Γ} {φ ψ} : Proof Γ (ψ.shiftEvar ⇒ φ) → Proof Γ (ψ ⇒ (∀∀ φ))
-- Technical rules 
| existence {Γ} : Proof Γ $ ∃∃ (0ℰ) 
| singleton {Γ} {C₁ C₂ : AppContext 𝕊} {i : ℕ} {φ} : Proof Γ $ ∼((C₁.insert $ .evar i ⋀ φ) ⋀ (C₂.insert $ .evar i ⋀ ∼φ))
-- Frame reasoning
-- | propagationBottom {C : AppContext 𝕊} : Proof Γ $ C.insert ⊥ ⇒ ⊥ 
| propagationBottomLeft {Γ} {c} : Proof Γ $ c ; ⊥ ⇒ ⊥ 
| propagationBottomRight {Γ} {c} : Proof Γ $ ⊥ ; c ⇒ ⊥ 
| propagationDisjLeft {Γ} {φ ψ} {c} : Proof Γ $ (c ; (φ ⋁ ψ)) ⇒ (c ; φ) ⋁ (c ; ψ) 
| propagationDisjRight {Γ} {φ ψ} {c} : Proof Γ $ ((φ ⋁ ψ) ; c) ⇒ (φ ; c) ⋁ (ψ ; c) 
-- | propagationExist {φ} {C : AppContext 𝕊} : Proof Γ $ C.insert (∃∃ φ) ⇒ ∃∃ (C.insert φ)
| propagationExistLeft {Γ} {φ} {c} : (Proof Γ $ c ; (∃∃ φ) ⇒ ∃∃ (⇑ᵉc ; φ))
| propagationExistRight {Γ} {φ} {c} : (Proof Γ $ (∃∃ φ) ; c ⇒ ∃∃ (φ ; ⇑ᵉc))
-- | framing {φ ψ : Pattern _} {C: AppContext _}: Proof Γ (φ ⇒ ψ) → Proof Γ (C.insert φ ⇒ C.insert ψ)
| framingLeft {Γ} {φ ψ χ : Pattern 𝕊} : Proof Γ (φ ⇒ ψ) → Proof Γ (φ ; χ ⇒ ψ ; χ) 
| framingRight {Γ} {φ ψ χ : Pattern 𝕊} : Proof Γ (φ ⇒ ψ) → Proof Γ (χ ; φ ⇒ χ ; ψ) 
-- Fixed point reasoning 
| substitution {Γ} {φ} {ψ} {j} : Proof Γ φ → Proof Γ (φ.substSvar j ψ)
| prefixpoint {Γ} {φ} : Proof Γ $ (φ.substSvar 0 (μ φ)) ⇒ μ φ
| knasterTarski {Γ} {φ ψ} : Proof Γ ((φ.substSvar 0 ψ) ⇒ ψ) → Proof Γ (μ φ ⇒ ψ)

infix:(arrow_precedence + 1) " ⊢ " => Proof

prefix:max "ᴹ" => Proof.modusPonens

namespace Proof 

/--
  Returns `true` iff a proof uses the `knasterTarksi` rule.
-/
@[simp]
def usesKnasterTarski {𝕊} {Γ : Premises 𝕊} {φ : Pattern 𝕊} (prf : Proof Γ φ) : Bool :=
match prf with  
-- The Axioms
| premise _ | weakeningDisj | weakeningConj | contractionDisj 
| contractionConj | permutationDisj | permutationConj | exFalso | excluddedMiddle 
| existQuan | univQuan | existence | singleton | propagationBottomLeft 
| propagationBottomRight | propagationDisjLeft | propagationDisjRight 
| propagationExistLeft | propagationExistRight | prefixpoint 
  => false 
  -- Binary rules 
| modusPonens prf₁ prf₂ | syllogism prf₁ prf₂ 
  => prf₁.usesKnasterTarski ∨ prf₂.usesKnasterTarski 
-- Unary rules
| importation prf | exportation prf | expansion prf 
| existGen prf | univGen prf | framingLeft prf | framingRight prf 
| substitution prf 
  => prf.usesKnasterTarski
| knasterTarski _ => true 

def shiftEvar {𝕊} {Γ : Premises 𝕊} {φ : Pattern 𝕊} (place : ℕ := 1) (cutoff : ℕ := 0) : 
  Γ ⊢ φ → Γ.shiftEvar place cutoff ⊢ φ.shiftEvar place cutoff := sorry  
-- fun prf => match prf with 
-- | premise _ => premise $ _
-- | weakeningDisj => weakeningDisj 
-- | weakeningConj => weakeningConj
-- | contractionDisj => contractionDisj 
-- | contractionConj => contractionConj
-- | permutationDisj => permutationDisj
-- | permutationConj => permutationConj
-- | exFalso => exFalso 
-- | excluddedMiddle => excluddedMiddle
-- | modusPonens prf₁ prf₂ => modusPonens (prf₁.shiftEvar place cutoff) (prf₂.shiftEvar place cutoff)
-- | syllogism prf₁ prf₂ => syllogism (prf₁.shiftEvar place cutoff) (prf₂.shiftEvar place cutoff)
-- | importation prf => importation $ prf.shiftEvar place cutoff 
-- | exportation prf => exportation $ prf.shiftEvar place cutoff 
-- | expansion prf => expansion $ prf.shiftEvar place cutoff 
-- | existQuan => sorry
-- | @existGen _ Γ φ' φ'' prf => 
--   let prf' := prf.shiftEvar place (cutoff + 1)
--   by 
--     rw [Pattern.shift_impl_evar] at prf'
--     rw [Pattern.shift_cutoff_succ_evar] at prf'
-- | univQuan => univQuan 
-- | univGen prf => univGen $ prf.shiftEvar place cutoff
-- | existence => existence 
-- | singleton => singleton 
-- | propagationBottomLeft => propagationBottomLeft
-- | propagationBottomRight => propagationBottomRight
-- | propagationDisjLeft => propagationDisjLeft
-- | propagationDisjRight => propagationDisjRight
-- | propagationExistLeft => propagationExistLeft 
-- | propagationExistRight => propagationExistRight 
-- -- | framing prf => framing $ prf.shiftEvar place cutoff 
-- | framingLeft prf => framingLeft $ prf.shiftEvar place cutoff 
-- | framingRight prf => framingRight $ prf.shiftEvar place cutoff 
-- | substitution prf => substitution $ prf.shiftEvar place cutoff 
-- | prefixpoint => prefixpoint
-- | knasterTarski prf => knasterTarski $ prf.shiftEvar place cutoff


-- /--
--   If `Γ ⊢ φ` and `Γ ⊆ Δ`, then `Δ ⊢ φ`
-- -/  
-- def weaken {𝕊} {φ : Pattern 𝕊} {Γ Δ : Premises 𝕊} (h : Γ ⊆ Δ) : Γ ⊢ φ → Δ ⊢ φ 
-- | premise hmem => premise $ h hmem 
-- | weakeningDisj => weakeningDisj 
-- | weakeningConj => weakeningConj
-- | contractionDisj => contractionDisj 
-- | contractionConj => contractionConj
-- | permutationDisj => permutationDisj
-- | permutationConj => permutationConj
-- | exFalso => exFalso 
-- | excluddedMiddle => excluddedMiddle
-- | modusPonens prf₁ prf₂ => modusPonens (prf₁.weaken h) (prf₂.weaken h)
-- | syllogism prf₁ prf₂ => syllogism (prf₁.weaken h) (prf₂.weaken h)
-- | importation prf => importation $ prf.weaken h 
-- | exportation prf => exportation $ prf.weaken h 
-- | expansion prf => expansion $ prf.weaken h 
-- | existQuan => existQuan 
-- | existGen prf => existGen $ prf.weaken _
-- | univQuan => univQuan 
-- | univGen prf => univGen $ prf.weaken h
-- | existence => existence 
-- | singleton => singleton 
-- | propagationBottomLeft => propagationBottomLeft
-- | propagationBottomRight => propagationBottomRight
-- | propagationDisjLeft => propagationDisjLeft
-- | propagationDisjRight => propagationDisjRight
-- | propagationExistLeft => propagationExistLeft 
-- | propagationExistRight => propagationExistRight 
-- -- | framing prf => framing $ prf.weaken h 
-- | framingLeft prf => framingLeft $ prf.weaken h 
-- | framingRight prf => framingRight $ prf.weaken h 
-- | substitution prf => substitution $ prf.weaken h 
-- | prefixpoint => prefixpoint
-- | knasterTarski prf => knasterTarski $ prf.weaken h


/-
  TODO: establish a naming convention for ML proofs
-/
/-
  It might be a good to restate the axioms and rules as trivial theorems and use those in further proofs,
  so that we have fewer things to change if for some reason we need to change something in the proof system.
-/

section TheoremsAndRules 

  section Propositional

    variable {𝕊 : Type} {Γ : Premises 𝕊} {φ ψ χ θ : Pattern 𝕊} (wfφ : φ.WellFormed := by autowf)



    /--
      The same as `modusPonens`, but with the premises in a different order.
    -/
    def toRule (prf : Γ ⊢ φ ⇒ ψ) : Γ ⊢ φ → Γ ⊢ ψ := 
      fun prf' => modusPonens prf' prf

    /--
      `toRule` applied twice. Turns an implication with two hypotheses into a rule with two premises.
    -/
    def toRule2 (prf : Γ ⊢ φ ⇒ ψ ⇒ χ) : Γ ⊢ φ → Γ ⊢ ψ → Γ ⊢ χ :=
      fun prf' prf'' => toRule (toRule prf prf') prf''
    
    def disjIntroLeft : Γ ⊢ φ ⇒ φ ⋁ ψ := 
      weakeningDisj 

    def disjIntroRight : Γ ⊢ φ ⇒ ψ ⋁ φ := 
      syllogism disjIntroLeft permutationDisj

    def disjImpl : Γ ⊢ (φ ⇒ ψ) ⋁ (φ ⇒ χ) ⇒ (φ ⇒ ψ ⋁ χ) := sorry 

    def disjImpl2 : Γ ⊢ (φ ⇒ ψ ⇒ χ) ⋁ (φ ⇒ ψ ⇒ θ) ⇒ (φ ⇒ ψ ⇒ χ ⋁ θ) := sorry 
  
    def disjIntroAtHyp : Γ ⊢ φ ⇒ χ → Γ ⊢ ψ ⇒ χ → Γ ⊢ φ ⋁ ψ ⇒ χ :=
      fun l₁ : Γ ⊢ φ ⇒ χ => 
      let l₂ : Γ ⊢ χ ⋁ φ ⇒ χ ⋁ χ := expansion l₁
      let l₃ : Γ ⊢ χ ⋁ χ ⇒ χ := contractionDisj 
      fun l₄ : Γ ⊢ ψ ⇒ χ => 
      let l₅ : Γ ⊢ φ ⋁ χ ⇒ χ ⋁ φ := permutationDisj
      let l₆ : Γ ⊢ χ ⋁ φ ⇒ χ := syllogism l₂ l₃
      let l₇ : Γ ⊢ φ ⋁ ψ ⇒ φ ⋁ χ := expansion l₄
      let l₈ : Γ ⊢ φ ⋁ χ ⇒ χ := syllogism l₅ l₆
      syllogism l₇ l₈

    def conjElimLeft : Γ ⊢ φ ⋀ ψ ⇒ φ := weakeningConj  

    def conjElimRight : Γ ⊢ φ ⋀ ψ ⇒ ψ := syllogism permutationConj conjElimLeft 

    def conjIntro : Γ ⊢ (φ ⇒ ψ) ⇒ (φ ⇒ χ) ⇒ (φ ⇒ ψ ⋀ χ) := sorry 

    def implProjLeft : Γ ⊢ φ ⇒ (ψ ⇒ φ) := 
      exportation weakeningConj

    def implProjRight : Γ ⊢ φ ⇒ ψ ⇒ ψ := 
      exportation conjElimRight

    def implSelf : Γ ⊢ φ ⇒ φ := 
      syllogism contractionConj weakeningConj

    def extraPremise : Γ ⊢ φ → Γ ⊢ ψ ⇒ φ := fun p => 
      modusPonens p implProjLeft

    def conjIntroRule : Γ ⊢ φ ⇒ ψ → Γ ⊢ φ ⇒ χ → Γ ⊢ φ ⇒ ψ ⋀ χ := 
      let l₁ : Γ ⊢ ψ ⋀ χ ⇒ ψ ⋀ χ := implSelf
      let l₂ : Γ ⊢ ψ ⇒ χ ⇒ ψ ⋀ χ := exportation l₁
      fun l₃ : Γ ⊢ φ ⇒ ψ => 
      let l₄ : Γ ⊢ φ ⇒ χ ⇒ ψ ⋀ χ := syllogism l₃ l₂
      let l₅ : Γ ⊢ χ ⋀ φ ⇒ φ ⋀ χ := permutationConj
      let l₆ : Γ ⊢ φ ⋀ χ ⇒ ψ ⋀ χ := importation l₄
      let l₇ : Γ ⊢ χ ⋀ φ ⇒ ψ ⋀ χ := syllogism l₅ l₆
      fun l₈ : Γ ⊢ φ ⇒ χ =>
      let l₉ : Γ ⊢ χ ⇒ (φ ⇒ ψ ⋀ χ) := exportation l₇  
      let l₁₀ : Γ ⊢ φ ⇒ φ ⇒ ψ ⋀ χ := syllogism l₈ l₉
      let l₁₁ : Γ ⊢ φ ⋀ φ ⇒ ψ ⋀ χ := importation l₁₀
      syllogism contractionConj l₁₁


    def modusPonensExtraHyp : Γ ⊢ φ ⇒ ψ → Γ ⊢ φ ⇒ ψ ⇒ χ → Γ ⊢ φ ⇒ χ := 
      fun l₁ l₂ => syllogism (conjIntroRule implSelf l₁) (importation l₂)  

    -- bad name
    def modusPonensThm : Γ ⊢ (φ ⇒ ψ ⇒ χ) ⋀ (φ ⇒ ψ) ⋀ φ ⇒ χ :=
      let ψ' := (φ ⇒ ψ ⇒ χ) ⋀ (φ ⇒ ψ)
      let φ' := ψ' ⋀ φ 
      let l₁ : Γ ⊢ φ' ⇒ ψ' := conjElimLeft
      let l₂ : Γ ⊢ ψ' ⇒ φ ⇒ ψ := conjElimRight
      let l₃ : Γ ⊢ φ' ⇒ φ := conjElimRight 
      let l₄ : Γ ⊢ φ' ⇒ φ ⇒ ψ := syllogism l₁ l₂
      let l₅ : Γ ⊢ φ' ⇒ ψ := modusPonensExtraHyp l₃ l₄
      let l₆ : Γ ⊢ ψ' ⇒ φ ⇒ ψ ⇒ χ := conjElimLeft  
      let l₇ : Γ ⊢ φ' ⇒ φ ⇒ ψ ⇒ χ := syllogism l₁ l₆
      let l₈ : Γ ⊢ φ' ⇒ ψ ⇒ χ := modusPonensExtraHyp l₃ l₇
      let l₉ : Γ ⊢ φ' ⇒ χ := modusPonensExtraHyp l₅ l₈
      l₉ 

    def implDistribLeft : Γ ⊢ (φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ ψ) ⇒ (φ ⇒ χ) := 
      exportation $ exportation modusPonensThm

    def implDistribRight : Γ ⊢ ((φ ⇒ ψ) ⇒ (φ ⇒ χ)) ⇒ (φ ⇒ ψ ⇒ χ) := 
      let θ := (φ ⇒ ψ) ⇒ (φ ⇒ χ)
      let σ := (θ ⋀ φ) ⋀ ψ
      let l₁ : Γ ⊢ σ ⇒ θ := sorry 
      let l₂ : Γ ⊢ θ ⇒ φ ⇒ χ := sorry 
      sorry

    def syllogismExtraHyp : Γ ⊢ φ ⇒ ψ ⇒ χ → Γ ⊢ φ ⇒ χ ⇒ θ → Γ ⊢ φ ⇒ ψ ⇒ θ := 
      fun l₁ : Γ ⊢ φ ⇒ ψ ⇒ χ => 
      let l₂ : Γ ⊢ (φ ⇒ ψ) ⇒ (φ ⇒ χ) := toRule implDistribLeft l₁
      fun l₃ : Γ ⊢ φ ⇒ χ ⇒ θ =>  
      let l₄ : Γ ⊢ (φ ⇒ χ) ⇒ (φ ⇒ θ) := toRule implDistribLeft l₃
      let l₅ : Γ ⊢ (φ ⇒ ψ) ⇒ (φ ⇒ θ) := syllogism l₂ l₄
      let l₆ : Γ ⊢ φ ⇒ ψ ⇒ θ := toRule implDistribRight l₅
      l₆

    def permuteHyps : Γ ⊢ φ ⇒ ψ ⇒ χ → Γ ⊢ ψ ⇒ φ ⇒ χ := 
      fun l₁ : Γ ⊢ φ ⇒ ψ ⇒ χ => 
      let l₂ : Γ ⊢ φ ⋀ ψ ⇒ χ := importation l₁
      let l₃ : Γ ⊢ ψ ⋀ φ ⇒ χ := syllogism permutationConj l₂
      exportation l₃


    def disjIntroAtHypThm : Γ ⊢ (φ ⇒ χ) ⋀ (ψ ⇒ χ) ⇒ (φ ⋁ ψ ⇒ χ) := 
      let l₁ : Γ ⊢ (φ ⇒ χ) ⋀ (ψ ⇒ χ) ⇒ φ ⇒ χ := conjElimLeft
      let l₂ : Γ ⊢ φ ⇒ (φ ⇒ χ) ⋀ (ψ ⇒ χ) ⇒ χ := permuteHyps l₁
      let l₃ : Γ ⊢ (φ ⇒ χ) ⋀ (ψ ⇒ χ) ⇒ ψ ⇒ χ := conjElimRight 
      let l₄ : Γ ⊢ ψ ⇒ (φ ⇒ χ) ⋀ (ψ ⇒ χ) ⇒ χ := permuteHyps l₃
      let l₅ : Γ ⊢ φ ⋁ ψ ⇒ (φ ⇒ χ) ⋀ (ψ ⇒ χ) ⇒ χ := disjIntroAtHyp l₂ l₄
      permuteHyps l₅

    def conjIntroAtConclThm : Γ ⊢ (φ ⇒ ψ) ⇒ (φ ⇒ χ) ⇒ (φ ⇒ ψ ⋀ χ) :=
      let l₁ : Γ ⊢ ((φ ⇒ ψ) ⋀ (φ ⇒ χ)) ⋀ φ ⇒ φ := conjElimRight
      let l₂ : Γ ⊢ ((φ ⇒ ψ) ⋀ (φ ⇒ χ)) ⋀ φ ⇒ (φ ⇒ ψ) := syllogism conjElimLeft conjElimLeft
      let l₃ : Γ ⊢ ((φ ⇒ ψ) ⋀ (φ ⇒ χ)) ⋀ φ ⇒ ψ := modusPonensExtraHyp l₁ l₂
      let l₄ : Γ ⊢ ((φ ⇒ ψ) ⋀ (φ ⇒ χ)) ⋀ φ ⇒ (φ ⇒ χ) := syllogism conjElimLeft conjElimRight
      let l₅ : Γ ⊢ ((φ ⇒ ψ) ⋀ (φ ⇒ χ)) ⋀ φ ⇒ χ := modusPonensExtraHyp l₁ l₄
      let l₆ : Γ ⊢ ((φ ⇒ ψ) ⋀ (φ ⇒ χ)) ⋀ φ ⇒ ψ ⋀ χ := conjIntroRule l₃ l₅
      exportation $ exportation l₆

    def exportationExtraHyp : Γ ⊢ φ ⇒ (ψ ⋀ χ ⇒ θ) → Γ ⊢ φ ⇒ ψ ⇒ χ ⇒ θ := sorry 

    def importationExtraHyp : Γ ⊢ φ ⇒ ψ ⇒ χ ⇒ θ → Γ ⊢ φ ⇒ (ψ ⋀ χ ⇒ θ) := sorry

    def expansionExtraHyp : Γ ⊢ φ ⇒ ψ ⇒ χ → Γ ⊢ φ ⇒ (θ ⋁ ψ ⇒ θ ⋁ χ) := 
      fun l₁ : Γ ⊢ φ ⇒ ψ ⇒ χ => 
      sorry
    

    def doubleNegIntro : Γ ⊢ φ ⇒ ∼∼φ := sorry 

    def equivSelf : Γ ⊢ φ ⇔ φ := sorry


  end Propositional 


  section FirstOrder 

    variable {𝕊 : Type} {Γ : Premises 𝕊} {φ ψ χ θ : Pattern 𝕊} 

    def existShiftImplSelf : Γ ⊢ ∃∃ ⇑ᵉφ ⇒ φ := 
      let l₁ : ⇑PᵉΓ ⊢ ⇑ᵉφ ⇒ ⇑ᵉφ := implSelf 
      existGen l₁
    
    def selfImplExistShift : Γ ⊢ φ ⇒ ∃∃ ⇑ᵉφ :=   
      let l₁ : Γ ⊢ (⇑ᵉφ)[0ℰ]ᵉ ⇒ ∃∃ ⇑ᵉφ := existQuan
      let l₂ : Γ ⊢ φ ⇒ ∃∃ ⇑ᵉφ := by rw [Pattern.instantiate_shift_zero_eq_self] at l₁ ; exact l₁
      l₂

  end FirstOrder 





  section ContextReasoning

    variable {𝕊 : Type} {Γ : Premises 𝕊} {φ ψ χ θ : Pattern 𝕊} {C : AppContext 𝕊}


    def propagationBottom {C : AppContext 𝕊} : Γ ⊢ C[⊥] ⇒ ⊥ := 
    match h:C with 
    | .empty => implSelf
    | .left χ C' => 
      let l₁ : Γ ⊢ C'[⊥] ⇒ ⊥ := @propagationBottom C'
      let l₂ : Γ ⊢ C[⊥] ⇒ χ ; ⊥ := by rw [h] ; exact framingRight l₁
      let l₃ : Γ ⊢ χ ; ⊥ ⇒ ⊥ := propagationBottomLeft 
      by rw [←h] ; exact syllogism l₂ l₃
    | .right χ C' => 
      let l₁ : Γ ⊢ C'[⊥] ⇒ ⊥ := @propagationBottom C'
      let l₂ : Γ ⊢ C[⊥] ⇒ ⊥ ; χ := by rw [h] ; exact framingLeft l₁
      let l₃ : Γ ⊢ ⊥ ; χ ⇒ ⊥ := propagationBottomRight
      by rw [←h] ; exact syllogism l₂ l₃

    def propagationBottomR : Γ ⊢ ⊥ ⇒ C[⊥] := exFalso

    def propagationDisj {C : AppContext 𝕊} : Γ ⊢ C[φ ⋁ ψ] ⇒ C[φ] ⋁ C[ψ] := 
    match h:C with 
    | .empty => implSelf 
    | .left χ C' => 
      let l₁ : Γ ⊢ C'[φ ⋁ ψ] ⇒ C'[φ] ⋁ C'[ψ] := @propagationDisj C'
      let l₂ : Γ ⊢ C[φ ⋁ ψ] ⇒ χ ; (C'[φ] ⋁ C'[ψ]) := by rw[h] ; exact framingRight l₁
      let l₃ : Γ ⊢ χ ; (C'[φ] ⋁ C'[ψ]) ⇒ (χ ; C'[φ]) ⋁ (χ ; C'[ψ]) := propagationDisjLeft
      by 
        rw [←h]
        have : χ ; C'[φ] = C[φ] := by rw [h] ; rfl  
        rw [←this]
        have : χ ; C'[ψ] = C[ψ] := by rw [h] ; rfl  
        rw [←this] 
        exact syllogism l₂ l₃
    | .right χ C' => 
      let l₁ : Γ ⊢ C'[φ ⋁ ψ] ⇒ C'[φ] ⋁ C'[ψ] := @propagationDisj C'
      let l₂ : Γ ⊢ C[φ ⋁ ψ] ⇒ (C'[φ] ⋁ C'[ψ]) ; χ := by rw[h] ; exact framingLeft l₁
      let l₃ : Γ ⊢ (C'[φ] ⋁ C'[ψ]) ; χ ⇒ (C'[φ] ; χ) ⋁ (C'[ψ] ; χ) := propagationDisjRight
      by 
        rw [←h]
        have : C'[φ] ; χ = C[φ] := by rw [h] ; rfl  
        rw [←this]
        have : C'[ψ] ; χ = C[ψ] := by rw [h] ; rfl  
        rw [←this] 
        exact syllogism l₂ l₃

    def propagtionDisjR {C : AppContext 𝕊} : Γ ⊢ C[φ] ⋁ C[ψ] ⇒ C[φ ⋁ ψ] := 
    match h:C with 
    | .empty => implSelf 
    | .left χ C' => 
      let l₁ : Γ ⊢ C'[φ] ⋁ C'[ψ] ⇒ C'[φ ⋁ ψ] := @propagtionDisjR C'
      let l₂ : Γ ⊢ C'[φ] ⇒ C'[φ ⋁ ψ] := syllogism disjIntroLeft l₁ 
      let l₃ : Γ ⊢ χ ; C'[φ] ⇒ χ ; C'[φ ⋁ ψ] := framingRight l₂
      let l₄ : Γ ⊢ C[φ] ⇒ C[φ ⋁ ψ] := by 
        have : χ ; C'[φ] = C[φ] := by rw [h] ; rfl
        rw [this] at l₃
        have : χ ; C'[φ ⋁ ψ] = C[φ ⋁ ψ] := by rw [h] ; rfl  
        rw [this] at l₃
        exact l₃
      let l₂' : Γ ⊢ C'[ψ] ⇒ C'[φ ⋁ ψ] := syllogism disjIntroRight l₁ 
      let l₃' : Γ ⊢ χ ; C'[ψ] ⇒ χ ; C'[φ ⋁ ψ] := framingRight l₂'
      let l₄' : Γ ⊢ C[ψ] ⇒ C[φ ⋁ ψ] := by 
        have : χ ; C'[ψ] = C[ψ] := by rw [h] ; rfl
        rw [this] at l₃'
        have : χ ; C'[φ ⋁ ψ] = C[φ ⋁ ψ] := by rw [h] ; rfl  
        rw [this] at l₃'
        exact l₃'
      by 
        rw [←h]
        exact disjIntroAtHyp l₄ l₄'
    | .right χ C' => 
      let l₁ : Γ ⊢ C'[φ] ⋁ C'[ψ] ⇒ C'[φ ⋁ ψ] := @propagtionDisjR C'
      let l₂ : Γ ⊢ C'[φ] ⇒ C'[φ ⋁ ψ] := syllogism disjIntroLeft l₁ 
      let l₃ : Γ ⊢ C'[φ] ; χ ⇒ C'[φ ⋁ ψ] ; χ := framingLeft l₂
      let l₄ : Γ ⊢ C[φ] ⇒ C[φ ⋁ ψ] := by 
        have : C'[φ] ; χ = C[φ] := by rw [h] ; rfl
        rw [this] at l₃
        have : C'[φ ⋁ ψ] ; χ = C[φ ⋁ ψ] := by rw [h] ; rfl  
        rw [this] at l₃
        exact l₃
      let l₂' : Γ ⊢ C'[ψ] ⇒ C'[φ ⋁ ψ] := syllogism disjIntroRight l₁ 
      let l₃' : Γ ⊢ C'[ψ] ; χ ⇒ C'[φ ⋁ ψ] ; χ := framingLeft l₂'
      let l₄' : Γ ⊢ C[ψ] ⇒ C[φ ⋁ ψ] := by 
        have : C'[ψ] ; χ = C[ψ] := by rw [h] ; rfl
        rw [this] at l₃'
        have : C'[φ ⋁ ψ] ; χ = C[φ ⋁ ψ] := by rw [h] ; rfl  
        rw [this] at l₃'
        exact l₃'
      by 
        rw [←h]
        exact disjIntroAtHyp l₄ l₄'

    def propagationExist {C : AppContext 𝕊} : Γ ⊢ (C[∃∃ φ]) ⇒ (∃∃ (C.shiftEvar [φ])) :=  
    match h:C with 
    | .empty => implSelf
    | .left χ C' => 
      let l₁ : Γ ⊢ (C'[∃∃ φ]) ⇒ (∃∃ (C'.shiftEvar[φ])) := @propagationExist C' 
      let l₂ : Γ ⊢ χ ; (C'[∃∃ φ]) ⇒ χ ; (∃∃ (C'.shiftEvar[φ])) := framingRight l₁
      let l₃ : Γ ⊢ χ ; (∃∃ (C'.shiftEvar[φ])) ⇒ (∃∃ (χ.shiftEvar ; C'.shiftEvar[φ])) := propagationExistLeft 
      let l₄ : Γ ⊢ χ ; (C'[∃∃ φ]) ⇒ (∃∃ (χ.shiftEvar ; C'.shiftEvar[φ])) := syllogism l₂ l₃
      by 
        have : χ.shiftEvar ; C'.shiftEvar[φ] = C.shiftEvar[φ] := by rw [h] ; rfl
        rw [this] at l₄
        have : χ ; C'[∃∃ φ] = C[∃∃ φ] := by rw[h] ; rfl 
        rw [this] at l₄
        rw [←h]
        exact l₄
    | .right χ C' => 
      let l₁ : Γ ⊢ (C'[∃∃ φ]) ⇒ (∃∃ (C'.shiftEvar[φ])) := @propagationExist C' 
      let l₂ : Γ ⊢ (C'[∃∃ φ]) ; χ ⇒ (∃∃ (C'.shiftEvar[φ])) ; χ := framingLeft l₁
      let l₃ : Γ ⊢ (∃∃ (C'.shiftEvar[φ])) ; χ ⇒ (∃∃ (C'.shiftEvar[φ] ; χ.shiftEvar)) := propagationExistRight 
      let l₄ : Γ ⊢ (C'[∃∃ φ]) ; χ ⇒ (∃∃ (C'.shiftEvar[φ] ; χ.shiftEvar)) := syllogism l₂ l₃
      by 
        have : C'.shiftEvar[φ] ; χ.shiftEvar = C.shiftEvar[φ] := by rw [h] ; rfl
        rw [this] at l₄
        have : C'[∃∃ φ] ; χ = C[∃∃ φ] := by rw[h] ; rfl 
        rw [this] at l₄
        rw [←h]
        exact l₄

    -- /- This worked when the proof system was defined wrong -/
    -- def propagationExistR {C : AppContext 𝕊} : Γ ⊢ (∃∃ (C.shiftEvar[φ])) ⇒ (C[∃∃ φ]) :=
    -- match h:C with 
    -- | .empty => implSelf 
    -- | .left χ C' => 
    --   let l₁ : Γ ⊢ (∃∃ (C'.shiftEvar[φ])) ⇒ (C'[∃∃ φ]) := @propagationExistR C' 
    --   let l₂ : Γ ⊢ C'.shiftEvar[φ][0ℰ]ᵉ ⇒ ∃∃ (C'.shiftEvar[φ]) := existQuan
    --   let l₃ : Γ ⊢ C'.shiftEvar[φ][0ℰ]ᵉ ⇒ (C'[∃∃ φ]) := syllogism l₂ l₁
    --   let l₄ : Γ ⊢ C'[φ[0ℰ]ᵉ] ⇒ (C'[∃∃ φ]) := sorry 
    --   let l₅ : ⇑PᵉΓ ⊢ ⇑ᵉ(C'[φ[0ℰ]ᵉ]) ⇒ ⇑ᵉ(C'[∃∃ φ]) :=  
    --     let l₁' : ⇑PᵉΓ ⊢ ⇑ᵉ(C'[φ[0ℰ]ᵉ] ⇒ C'[∃∃ φ]) := l₄.shiftEvar
    --     by rw [Pattern.shift_impl_evar] at l₁'; exact l₁'
    --   let l₆ : ⇑PᵉΓ ⊢ ⇑ᵉχ ; ⇑ᵉ(C'[φ[0ℰ]ᵉ]) ⇒ ⇑ᵉχ ; ⇑ᵉ(C'[∃∃ φ]) := framingRight l₅ 
    --   let l₇ : ⇑PᵉΓ ⊢ ⇑ᵉ(C[φ[0ℰ]ᵉ]) ⇒ ⇑ᵉ(C[∃∃ φ]) := by simpa [*] -- to prove more elementary 
    --   let l₈ : ⇑PᵉΓ ⊢ (C.shiftEvar[φ]) ⇒ ⇑ᵉ(C[∃∃ φ]) :=
    --     let l₁' : ⇑PᵉΓ ⊢ (C.shiftEvar[φ.shiftEvar[0ℰ]ᵉ]) ⇒ ⇑ᵉ(C[∃∃ φ]) := sorry
    --     by rw [Pattern.instantiate_shift_zero_eq_self] at l₁' ; exact l₁'
    --   let l₉ : Γ ⊢ ∃∃ (C.shiftEvar[φ]) ⇒ (C[∃∃ φ]) := existGen l₈
    --   by rw [←h]; exact l₉  -- this is stupid, we just rewrite left to then rewrite right 
    -- | .right χ C' => 
    --   let l₁ : Γ ⊢ (∃∃ (C'[φ])) ⇒ (C'[∃∃ φ]) := @propagationExistR C' (by simp at not_fv ; simp [*])
    --   let l₂ : Γ ⊢ (C'[φ]).substEvar 0 0ℰ ⇒ (∃∃ (C'[φ])) := existQuan
    --   let l₃ : Γ ⊢ (C'[φ]).substEvar 0 0ℰ ⇒ (C'[∃∃ φ]) := syllogism l₂ l₁
    --   let l₄ : Γ ⊢ (C'[φ]).substEvar 0 0ℰ ; χ ⇒ (C'[∃∃ φ]) ; χ := framingLeft l₃
    --   let l₅ : Γ ⊢ (C[φ]).substEvar 0 0ℰ ⇒ (C[∃∃ φ]) := by 
    --     rw [Pattern.subst_self_evar] at l₄ ⊢
    --     simpa [*]
    --   let l₆ : Γ ⊢ (C[φ]) ⇒ (C[∃∃ φ]) := by rw [Pattern.subst_self_evar] at l₅ ; exact l₅
    --   let l₇ : Γ ⊢ ∃∃ (C[φ]) ⇒ (C[∃∃ φ]) := existGen (by rw [←h] at not_fv ; assumption) l₆
    --   by rw [←h] ; exact l₇

    def framing {C : AppContext 𝕊} : Γ ⊢ φ ⇒ ψ → Γ ⊢ C[φ] ⇒ C[ψ] := 
    fun l₁ : Γ ⊢ φ ⇒ ψ => 
    match h:C with 
    | .empty => l₁ 
    | .left χ C' => 
      let l₂ : Γ ⊢ C'[φ] ⇒ C'[ψ] := framing l₁
      let l₃ : Γ ⊢ χ ; C'[φ] ⇒ χ ; C'[ψ] := framingRight l₂
      l₃
    | .right χ C' => 
      let l₂ : Γ ⊢ C'[φ] ⇒ C'[ψ] := framing l₁
      let l₃ : Γ ⊢ C'[φ] ; χ ⇒ C'[ψ] ; χ := framingLeft l₂
      l₃

    def doubleNegCtx : 
      Γ ⊢ φ → 
      Γ ⊢ ∼C[∼φ] 
      := 
      fun l₁ : Γ ⊢ φ => 
      let l₂ : Γ ⊢ ∼φ ⇒ ⊥ := modusPonens l₁ doubleNegIntro 
      let l₃ : Γ ⊢ C[∼φ] ⇒ C[⊥] := framing l₂
      let l₄ : Γ ⊢ C[⊥] ⇒ ⊥ := propagationBottom
      let l₅ : Γ ⊢ C[∼φ] ⇒ ⊥ := syllogism l₃ l₄
      let l₆ : Γ ⊢ ∼C[∼φ] := l₅
      l₆

  end ContextReasoning




end TheoremsAndRules





