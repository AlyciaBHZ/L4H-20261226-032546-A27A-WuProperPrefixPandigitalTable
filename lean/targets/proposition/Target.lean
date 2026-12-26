import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Perm.Basic

def wuPrefixValue (b : ℕ) (ds : List ℕ) (i : ℕ) : ℕ :=
  Nat.ofDigits b (ds.take i).reverse

def wuDigits (b : ℕ) (ds : List ℕ) : Prop :=
  2 ≤ b ∧ ds.Perm (List.range b) ∧ ds.head? ≠ some 0 ∧
  ∀ i : ℕ, 1 ≤ i → i ≤ b - 1 → i ∣ wuPrefixValue b ds i

def isWuNumber (m : ℕ) : Prop :=
  ∃ b : ℕ, ∃ ds : List ℕ, wuDigits b ds ∧ m = wuPrefixValue b ds b

def wuInitial : List ℕ :=
  [2,19,75,99,108,135,228,2102,8525,10535,13685,13710,26075,31835,44790,
   203367,247215,477543,518703,576495,620343,743823,3850399,6996535,
   6996871,6996920,7375543,8947631,11128712,12306056,78473956,89789620,156414388,222029284,306600196]

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, m ≤ 306600196 → (isWuNumber m ↔ m ∈ wuInitial)
