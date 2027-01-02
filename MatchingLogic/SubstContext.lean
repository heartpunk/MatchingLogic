import MatchingLogic.Pattern
import MatchingLogic.Proof

namespace ML


example (x y : ℕ) : (x + y) = 1 → (x = 1 ∧ y = 0) ⊕' (y = 1 ∧ x = 0) := by
  intros h
  cases x with
  | zero =>
    apply PSum.inr
    omega
  | succ x' =>
    cases y with
    | zero =>
      apply PSum.inl
      omega
    | succ y' =>
      omega

inductive SubstContext (𝕊 : Type) : Type where
| box : SubstContext 𝕊
| applicationLeft : Pattern 𝕊 → SubstContext 𝕊 → SubstContext 𝕊
| applicationRight : SubstContext 𝕊 → Pattern 𝕊 → SubstContext 𝕊
| implicationLeft : Pattern 𝕊 → SubstContext 𝕊 → SubstContext 𝕊
| implicationRight : SubstContext 𝕊 → Pattern 𝕊 → SubstContext 𝕊
| existential : EVar → SubstContext 𝕊 → SubstContext 𝕊
| mu : SVar → SubstContext 𝕊 → SubstContext 𝕊

@[simp]
def SubstContext.insert {𝕊} (φ : Pattern 𝕊) (C : SubstContext 𝕊) :=
  match C with
  | box => φ
  | applicationLeft ψ C' => ψ ⬝ (C'.insert φ)
  | applicationRight C' ψ => (C'.insert φ) ⬝ ψ
  | implicationLeft ψ C' => ψ ⇒ (C'.insert φ)
  | implicationRight C' ψ => (C'.insert φ) ⇒ ψ
  | existential x C' => ∃∃ x (C'.insert φ)
  | mu X C' => μ X (C'.insert φ)

@[simp]
def SubstContext.muFree {𝕊} (C : SubstContext 𝕊) : Bool :=
  match C with
  | mu _ _ => false
  | box => true
  | applicationLeft _ C' => C'.muFree
  | applicationRight C' _ => C'.muFree
  | implicationLeft _ C' => C'.muFree
  | implicationRight C' _ => C'.muFree
  | existential _ C' => C'.muFree

/--
  Local admissibility of applying the two directions of Proof.muMonotone
  at every enclosing μ-binder. Other context constructors introduce no
  additional conditions.
-/
@[simp]
def SubstContext.equivAdmissible {𝕊} (φ ψ : Pattern 𝕊) : SubstContext 𝕊 → Prop
  | .box => True
  | .applicationLeft _ C => C.equivAdmissible φ ψ
  | .applicationRight C _ => C.equivAdmissible φ ψ
  | .implicationLeft _ C => C.equivAdmissible φ ψ
  | .implicationRight C _ => C.equivAdmissible φ ψ
  | .existential _ C => C.equivAdmissible φ ψ
  | .mu X C =>
    C.equivAdmissible φ ψ ∧
    (μ X (C.insert φ)).Positive ∧
    (μ X (C.insert ψ)).Positive ∧
    Pattern.substitutableForSvarIn X (μ X (C.insert ψ)) (C.insert φ ⇒ C.insert ψ) ∧
    Pattern.substitutableForSvarIn X (μ X (C.insert φ)) (C.insert ψ ⇒ C.insert φ)

/-- Restricted derivability congruence, using the existing object-language proof rules. -/
def SubstContext.preservesEquiv {𝕊} (Γ : Premises 𝕊) (φ ψ : Pattern 𝕊)
    (C : SubstContext 𝕊) (hC : C.equivAdmissible φ ψ) (h : Γ ⊢ φ ⇔ ψ) :
    Γ ⊢ C.insert φ ⇔ C.insert ψ :=
  match C with
  | .box => h
  | .applicationLeft χ C' =>
    Proof.framingEquiv (C := AppContext.empty.left χ) (C'.preservesEquiv Γ φ ψ hC h)
  | .applicationRight C' χ =>
    Proof.framingEquiv (C := AppContext.empty.right χ) (C'.preservesEquiv Γ φ ψ hC h)
  | .implicationLeft _χ C' =>
    Proof.implPreservesEquivLeft.toRule (C'.preservesEquiv Γ φ ψ hC h)
  | .implicationRight C' _χ =>
    Proof.implPreservesEquivRight.toRule (C'.preservesEquiv Γ φ ψ hC h)
  | .existential _x C' =>
    Proof.existPreservesEquiv (C'.preservesEquiv Γ φ ψ hC h)
  | .mu _X C' =>
    let ih := C'.preservesEquiv Γ φ ψ hC.1 h
    let ih₁ := Proof.conjElimLeft.toRule ih
    let ih₂ := Proof.conjElimRight.toRule ih
    Proof.conjIntroRule'
      (Proof.muMonotone hC.2.2.1 hC.2.2.2.1 ih₁)
      (Proof.muMonotone hC.2.1 hC.2.2.2.2 ih₂)

theorem SubstContext.equivAdmissible_of_muFree {𝕊} (φ ψ : Pattern 𝕊)
    (C : SubstContext 𝕊) (hμ : C.muFree) : C.equivAdmissible φ ψ := by
  induction C <;> simp_all

def SubstContext.preservesEquivMuFree {𝕊} (Γ : Premises 𝕊) (φ ψ : Pattern 𝕊)
    (C : SubstContext 𝕊) (hμ : C.muFree) :
    Γ ⊢ φ ⇔ ψ → Γ ⊢ C.insert φ ⇔ C.insert ψ :=
  C.preservesEquiv Γ φ ψ (C.equivAdmissible_of_muFree φ ψ hμ)

/--
  Open problem: unrestricted object-language derivability congruence from
  the original unfinished definition. This is a specification, not an
  asserted or proved theorem. The original μ case attempted to apply
  Proof.muMonotone in both directions without positivity or substitutability
  evidence; neither requirement follows from an arbitrary input proof.

  Pointwise semantic congruence of the interpretations is distinct from
  producing a derivation in this proof system.
-/
def SubstContext.UnrestrictedEquivCongruence (𝕊 : Type) : Prop :=
  ∀ (Γ : Premises 𝕊) (φ ψ : Pattern 𝕊) (C : SubstContext 𝕊),
    Nonempty ((Γ ⊢ φ ⇔ ψ) → Γ ⊢ C.insert φ ⇔ C.insert ψ)

section RegressionChecks

private def X : SVar := ⟨0⟩
private def Y : SVar := ⟨1⟩
private def x : EVar := ⟨0⟩

-- An admissible nonidentity equivalence through two μ-binders.
private def A : Pattern Unit := .svar X
private def B : Pattern Unit := A ⋀ ⊤
private def nested : SubstContext Unit := .mu X (.mu Y .box)

example : (∅ : Premises Unit) ⊢ nested.insert A ⇔ nested.insert B :=
  nested.preservesEquiv ∅ A B (by
    simp [nested, A, B, X, Y, Pattern.positive_equivalent,
      Pattern.conjunction, Pattern.negation, Pattern.top, Pattern.substitutableForSvarIn])
    (Proof.tautology (by
      intro M _ f _ m
      simp [A, B, Pattern.equivalence, Pattern.conjunction, Pattern.negation, Pattern.top]))

-- A derivable equivalence that does not supply positivity under μ.
private def nonpositiveBody : Pattern Unit := .svar X ⇒ .svar X

example : (∅ : Premises Unit) ⊢ nonpositiveBody ⇔ ⊤ := by
  apply Proof.tautology
  intro M _ f _ m
  simp [nonpositiveBody, Pattern.equivalence, Pattern.conjunction, Pattern.negation, Pattern.top]

example : ¬ (SubstContext.mu X .box).equivAdmissible nonpositiveBody ⊤ := by
  simp [SubstContext.equivAdmissible, nonpositiveBody, Pattern.positive_equivalent]

-- Positivity alone does not ensure capture-safe substitution.
private def captureBody : Pattern Unit := (.evar x) ⬝ (∃∃ x (.svar X))

example : (∅ : Premises Unit) ⊢ captureBody ⇔ captureBody := Proof.equivSelf

example : (μ X captureBody).Positive := by
  rw [Pattern.positive_equivalent]
  decide

example : ¬ (SubstContext.mu X .box).equivAdmissible captureBody captureBody := by
  simp [captureBody, Pattern.positive_equivalent, Pattern.substitutableForSvarIn]

end RegressionChecks

end ML
