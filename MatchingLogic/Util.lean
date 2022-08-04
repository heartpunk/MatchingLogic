set_option autoImplicit false

notation "ℕ" => Nat

theorem max_le {x y m : ℕ} : m ≤ x → m ≤ y → m ≤ max x y := by 
  intros hx hy 
  dsimp [max]
  by_cases h : y < x <;> simp [*, h]

theorem lt_of_add_lt {x y z : ℕ} : x + y < z → x < z ∧ y < z := sorry

theorem lt_of_succ_lt {x y : ℕ} : x + 1 < y → x < y := sorry 

theorem succ_to_end {x y : ℕ} : x + 1 + y = x + y + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 y, ←Nat.add_assoc]


def typeof {α : Sort _} (_ : α) := α

@[simp]
def Prod.swap {α β : Type _} : α × β → β × α 
| (a, b) => (b, a)

@[simp]
def Prod.fold {α : Sort _} (f : α → α → α) : α × α → α × α → α × α 
| (x₁, y₁), (x₂, y₂) => (f x₁ x₂, f y₁ y₂)
