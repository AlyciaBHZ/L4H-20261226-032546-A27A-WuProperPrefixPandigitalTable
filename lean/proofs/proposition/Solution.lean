import Target

theorem wuLower (b d : ℕ) (ds : List ℕ) (hd : d ≠ 0) :
    b ^ ds.length ≤ Nat.ofDigits b (d::ds).reverse := by
  rw [List.reverse_cons, Nat.ofDigits_append, List.length_reverse,
      Nat.ofDigits_singleton]
  exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_right _ (by omega))

theorem wuBound {b : ℕ} {ds : List ℕ} (h : wuDigits b ds)
    (lim : wuPrefixValue b ds b ≤ 306600196) : b ≤ 9 := by
  have hl := h.2.1.length_eq
  rw [List.length_range] at hl
  have hb := h.1
  unfold wuPrefixValue at lim
  rw [List.take_of_length_le (by omega)] at lim
  cases ds with
  | nil => simp at hl; omega
  | cons d t =>
    have hn : d ≠ 0 := by simpa using h.2.2.1
    simp only [List.length_cons] at hl
    by_cases hx : b ≤ 9
    · exact hx
    have h1 : 10^9 ≤ b^t.length :=
      (Nat.pow_le_pow_left (by omega : 10 ≤ b) 9).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 := h1.trans ((wuLower b d t hn).trans lim)
    omega

def wuTree (b : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, v, _ => [v]
  | k+1, i, v, xs => xs.flatMap fun d =>
    if (i ≠ 1 ∨ d ≠ 0) ∧ (i = b ∨ i ∣ d+b*v) then
      wuTree b k (i+1) (d+b*v) (xs.erase d) else []

def wuAll (b : ℕ) := wuTree b b 1 0 (List.range b)

theorem checkNine : (wuAll 9).all (fun m => decide (m > 306600196 ∨ m ∈ wuInitial)) = true := by
  decide +kernel

theorem wuCover {b : ℕ} (tail pre xs : List ℕ)
    (hp : tail.Perm xs) (h : wuDigits b (pre ++ tail)) :
    wuPrefixValue b (pre ++ tail) b ∈
      wuTree b tail.length (pre.length+1) (Nat.ofDigits b pre.reverse) xs := by
  have hl := h.2.1.length_eq
  rw [List.length_range, List.length_append] at hl
  induction tail generalizing pre xs with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hl
    simp [wuTree, wuPrefixValue, ← hl]
  | cons d t ih =>
    have hd : d ∈ xs := hp.mem_iff.mp (by simp)
    have ht : t.Perm (xs.erase d) :=
      List.Perm.cons_inv (hp.trans (List.perm_cons_erase hd))
    have hn : pre.length+1 ≠ 1 ∨ d ≠ 0 := by
      cases pre with
      | nil => exact Or.inr (by simpa using h.2.2.1)
      | cons => left; simp
    have hv : pre.length+1 = b ∨ pre.length+1 ∣ d+b*Nat.ofDigits b pre.reverse := by
      by_cases he : pre.length+1 = b
      · exact Or.inl he
      right
      rw [List.length_cons] at hl
      have hi := h.2.2.2 (pre.length+1) (by omega) (by omega)
      have eq : pre ++ d::t = (pre ++ [d]) ++ t := by simp
      have le : pre.length+1 ≤ (pre ++ [d]).length := by simp
      unfold wuPrefixValue at hi
      rw [eq, List.take_append_of_le_length le, List.take_of_length_le (by simp)] at hi
      simpa [Nat.ofDigits_cons] using hi
    rw [List.length_cons, wuTree, List.mem_flatMap]
    refine ⟨d, hd, ?_⟩
    rw [ite_eq_left ⟨hn,hv⟩]
    simpa [Nat.ofDigits_cons] using ih (pre ++ [d]) (xs.erase d) ht (by simpa using h) (by simp at hl ⊢; omega)

theorem wuComplete {b : ℕ} {ds : List ℕ} (h : wuDigits b ds) :
    wuPrefixValue b ds b ∈ wuAll b := by
  have hl := h.2.1.length_eq
  rw [List.length_range] at hl
  simpa [hl,wuAll] using wuCover ds [] (List.range b) h.2.1 (by simpa using h)

theorem wuCert {m b : ℕ} {ds : List ℕ}
    (h : 2 ≤ b ∧ ds.Perm (List.range b) ∧ ds.head? ≠ some 0 ∧
      (∀ i : Fin b, 1 ≤ i.val → i.val ∣ wuPrefixValue b ds i.val) ∧
      m = wuPrefixValue b ds b) : isWuNumber m := by
  refine ⟨b,ds,⟨h.1,h.2.1,h.2.2.1,?_⟩,h.2.2.2.2⟩
  intro i hi lt
  exact h.2.2.2.1 ⟨i,by omega⟩ hi

theorem wuReal {m : ℕ} (h : m ∈ wuInitial) : isWuNumber m := by
  simp only [wuInitial,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wuCert (b:=2) (ds:=[1, 0]) (by decide +kernel)
  · exact wuCert (b:=3) (ds:=[2, 0, 1]) (by decide +kernel)
  · exact wuCert (b:=4) (ds:=[1, 0, 2, 3]) (by decide +kernel)
  · exact wuCert (b:=4) (ds:=[1, 2, 0, 3]) (by decide +kernel)
  · exact wuCert (b:=4) (ds:=[1, 2, 3, 0]) (by decide +kernel)
  · exact wuCert (b:=4) (ds:=[2, 0, 1, 3]) (by decide +kernel)
  · exact wuCert (b:=4) (ds:=[3, 2, 1, 0]) (by decide +kernel)
  · exact wuCert (b:=5) (ds:=[3, 1, 4, 0, 2]) (by decide +kernel)
  · exact wuCert (b:=6) (ds:=[1, 0, 3, 2, 4, 5]) (by decide +kernel)
  · exact wuCert (b:=6) (ds:=[1, 2, 0, 4, 3, 5]) (by decide +kernel)
  · exact wuCert (b:=6) (ds:=[1, 4, 3, 2, 0, 5]) (by decide +kernel)
  · exact wuCert (b:=6) (ds:=[1, 4, 3, 2, 5, 0]) (by decide +kernel)
  · exact wuCert (b:=6) (ds:=[3, 2, 0, 4, 1, 5]) (by decide +kernel)
  · exact wuCert (b:=6) (ds:=[4, 0, 3, 2, 1, 5]) (by decide +kernel)
  · exact wuCert (b:=6) (ds:=[5, 4, 3, 2, 1, 0]) (by decide +kernel)
  · exact wuCert (b:=7) (ds:=[1, 5, 0, 4, 6, 2, 3]) (by decide +kernel)
  · exact wuCert (b:=7) (ds:=[2, 0, 4, 6, 5, 1, 3]) (by decide +kernel)
  · exact wuCert (b:=7) (ds:=[4, 0, 2, 6, 1, 5, 3]) (by decide +kernel)
  · exact wuCert (b:=7) (ds:=[4, 2, 6, 0, 1, 5, 3]) (by decide +kernel)
  · exact wuCert (b:=7) (ds:=[4, 6, 2, 0, 5, 1, 3]) (by decide +kernel)
  · exact wuCert (b:=7) (ds:=[5, 1, 6, 2, 4, 0, 3]) (by decide +kernel)
  · exact wuCert (b:=7) (ds:=[6, 2, 1, 5, 4, 0, 3]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[1, 6, 5, 4, 0, 2, 3, 7]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[3, 2, 5, 4, 1, 0, 6, 7]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[3, 2, 5, 4, 1, 6, 0, 7]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[3, 2, 5, 4, 1, 6, 7, 0]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[3, 4, 1, 0, 5, 2, 6, 7]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[4, 2, 1, 0, 3, 6, 5, 7]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[5, 2, 3, 4, 7, 6, 1, 0]) (by decide +kernel)
  · exact wuCert (b:=8) (ds:=[5, 6, 7, 4, 3, 2, 1, 0]) (by decide +kernel)
  · exact wuCert (b:=9) (ds:=[1, 7, 3, 5, 8, 6, 0, 2, 4]) (by decide +kernel)
  · exact wuCert (b:=9) (ds:=[2, 0, 6, 8, 5, 3, 1, 7, 4]) (by decide +kernel)
  · exact wuCert (b:=9) (ds:=[3, 5, 6, 2, 8, 0, 1, 7, 4]) (by decide +kernel)
  · exact wuCert (b:=9) (ds:=[5, 1, 3, 7, 0, 6, 8, 2, 4]) (by decide +kernel)
  · exact wuCert (b:=9) (ds:=[7, 1, 0, 8, 2, 6, 3, 5, 4]) (by decide +kernel)

theorem wuLimit {b m : ℕ} (lo : 2 ≤ b) (hi : b ≤ 9) (h : m ∈ wuAll b)
    (hm : m ≤ 306600196) : m ∈ wuInitial := by
  have hv : (wuAll b).all (fun x => decide (x > 306600196 ∨ x ∈ wuInitial)) = true := by
    have cases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hh := of_decide_eq_true (List.all_eq_true.mp hv m h)
  exact hh.resolve_left (by omega)
theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  refine ⟨?_,wuReal⟩
  rintro ⟨b,ds,h,rfl⟩
  exact wuLimit h.1 (wuBound h hm) (wuComplete h) hm
