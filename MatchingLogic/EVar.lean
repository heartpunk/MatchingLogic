import MatchingLogic.Util

set_option autoImplicit false

namespace ML

@[simp]
def getFresh : List ℕ → ℕ
| [] => 0 
| x :: xs => (max x (getFresh xs)) + 1 

example (a b : ℕ) : a ≤ b → a < b + 1 := by ls

theorem lt_get_fresh {xs : List ℕ} {x : ℕ} (h : x ∈ xs) : x < getFresh xs := by 
  induction xs with 
  | nil => simp at h 
  | cons hd tl ih => 
    cases h with 
    | head => 
      dsimp
      have : x ≤ max x (getFresh tl) := le_max_left x (getFresh tl)
      exact Nat.lt_succ_of_le this
    | tail _ hmem => 
      dsimp 
      specialize ih hmem
      have : getFresh tl ≤ max hd (getFresh tl) := le_max_right hd (getFresh tl)
      have := le_trans (le_of_lt ih) this 
      exact Nat.lt_succ_of_le this
      



theorem get_fresh_is_fresh (xs : List ℕ) : getFresh xs ∉ xs := 
  fun h => lt_irrefl _ $ lt_get_fresh h 


structure EVar where 
  val : Nat 
deriving DecidableEq, Inhabited

namespace EVar 

  @[simp]
  def getFresh : List EVar → EVar 
  | xs => ⟨ML.getFresh $ xs.map EVar.val⟩

  theorem get_fresh_is_fresh (xs : List EVar) : getFresh xs ∉ xs := sorry -- immediate

end EVar 








structure SVar where 
  val : Nat
deriving DecidableEq, Inhabited

namespace SVar 

  @[simp]
  def getFresh : List SVar → SVar 
  | xs => ⟨ML.getFresh $ xs.map SVar.val⟩

  theorem get_fresh_is_fresh (xs : List SVar) : getFresh xs ∉ xs := sorry -- immediate

end SVar 

