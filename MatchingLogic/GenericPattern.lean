




/-
  A "generic pattern" `GPattern` over a signature `Symbol` has a number of binders and 
  a number of *binary* connectives. Their number and possibly names or other info are 
  specified by the `Binder` and `Connective` parameters. 

  We can define substitution and other syntactic operation on generic patterns,
  therefore getting them for free different different variant of matching logic.

  Maybe this is a bad idea, we do not know yet. 
-/


-- Proving termination becomes very tricky with n-ary connectives. We limit ourselves to binary ones.
inductive GPattern (Binder : Type) (Connective : Type) (Symbol : Type) 
| var : Binder → Nat → GPattern Binder Connective Symbol
| binder : Binder → GPattern Binder Connective Symbol → GPattern Binder Connective Symbol
-- | connective (arity : Nat) : Connective → (Fin arity → GPattern Binder Connective Symbol) → GPattern Binder Connective Symbol
| connective : Connective → GPattern Binder Connective Symbol → GPattern Binder Connective Symbol → GPattern Binder Connective Symbol
| symbol : Symbol → GPattern Binder Connective Symbol
deriving DecidableEq, Inhabited

namespace GPattern

section Substitution

  variable {Binder Connective Symbol : Type} [DecidableEq Binder]

  local notation "ℙ" => GPattern Binder Connective Symbol

  /-
    Following `Benjamin Pierce. Types and Programming Languages`.
  -/

  def shift (varKind : Binder) (x : ℙ) (place : Nat := 1) (cutoff : Nat := 0) : ℙ := 
  match x with 
  | x@(var kind index) => if varKind = kind  
    then if index < cutoff then var kind index else var kind (index + place)
    else x
  | binder kind x => if varKind = kind
    then binder varKind (shift varKind x place (cutoff + 1))
    else binder kind (shift varKind x place cutoff)
  | connective conn x₁ x₂ => connective conn (x₁.shift varKind place cutoff) (x₂.shift varKind place cutoff)
  | x@(symbol _) => x

  def subst (varKind : Binder) : ℙ → Nat → ℙ → ℙ
  | x@(var kind index), j, χ => if varKind = kind 
    then if index = j then χ else x 
    else x
  | binder kind x, j, χ => if varKind = kind  
    then binder kind (subst varKind x (j + 1) (χ.shift varKind))
    else binder kind (subst varKind x j χ)
  | connective kind x y, j, χ => connective kind (x.subst varKind j χ) (y.subst varKind j χ)
  | x@(symbol _), _, _ => x


end Substitution




section AML 

  /-
    Definition of applicative matching logic as a particular case of generic patterns. 
    This should the same objects defined concretely in `Pattern.lean`. 
    If everything is correct, the substitution function defined here generically should behave on `AMLPattern`
    the same way as `Pattern.subst` from the file `Pattern.lean` (unless that one is also written incorrectly).
  -/

  inductive AMLBinder | mu | existential deriving DecidableEq
  
  inductive AMLConnective | implication | application deriving DecidableEq

  def AMLPattern (𝕊 : Type) := GPattern AMLBinder AMLConnective 𝕊

end AML 


section IntuitionisticML 

  /-
    In intuitionistic matching logic we would take forall, conjunction and disjunction as additional primitives.
    Like this:
  -/

  inductive IMLBinder | mu | existential | universal deriving DecidableEq

  inductive IMLConnective | implication | disjunction | conjunction deriving DecidableEq

  def IMLPattern (𝕊 : Type) := GPattern IMLBinder IMLConnective 𝕊

end IntuitionisticML