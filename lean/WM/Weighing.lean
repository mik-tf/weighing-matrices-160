import WM.Sum
/-!
# Weighing matrices and the basic constructions

A weighing matrix `W(n, k)` is an `n × n` matrix with entries in `{0, 1, -1}`
satisfying `W Wᵀ = k I`. Matrices are functions `Nat → Nat → Int`; only the
entries with both indices below `n` matter.
-/

namespace WM

theorem ite_pos' {c : Prop} [Decidable c] (h : c) {α : Sort _} {a b : α} :
    (if c then a else b) = a := by simp [h]
theorem ite_neg' {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} {a b : α} :
    (if c then a else b) = b := by simp [h]

def Tern (x : Int) : Prop := x = 0 ∨ x = 1 ∨ x = -1

theorem Tern.mul {x y : Int} (hx : Tern x) (hy : Tern y) : Tern (x * y) := by
  unfold Tern at *
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

theorem Tern.neg {x : Int} (hx : Tern x) : Tern (-x) := by
  unfold Tern at *; omega

structure IsW (n k : Nat) (W : Nat → Nat → Int) : Prop where
  tern : ∀ i j, i < n → j < n → Tern (W i j)
  gram : ∀ i j, i < n → j < n →
    sumN n (fun l => W i l * W j l) = if i = j then (k : Int) else 0

/-- A weighing matrix `W(n, k)` exists. -/
def HasW (n k : Nat) : Prop := ∃ W, IsW n k W

theorem HasW.cast {n k n' k' : Nat} (h : HasW n k) (hn : n = n') (hk : k = k') :
    HasW n' k' := hn ▸ hk ▸ h

/-- The zero matrix is a `W(n, 0)`. -/
theorem HasW.zero (n : Nat) : HasW n 0 :=
  ⟨fun _ _ => 0, fun _ _ _ _ => Or.inl rfl, fun i j _ _ => by simp⟩

/-- The identity matrix is a `W(n, 1)`. -/
theorem HasW.one (n : Nat) : HasW n 1 := by
  refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_⟩
  · intro i j _ _; unfold Tern; split <;> simp
  · intro i j _ hj
    rw [sumN_ind n j (fun l => if i = l then 1 else 0) hj]; simp

/-! ## Direct sum -/

def dsum (a : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int := fun i j =>
  if i < a then (if j < a then A i j else 0) else (if j < a then 0 else B (i - a) (j - a))

/-- `W(a, k) ⊕ W(b, k)` is a `W(a + b, k)`. -/
theorem HasW.dsum {a b k : Nat} (hA : HasW a k) (hB : HasW b k) : HasW (a + b) k := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  refine ⟨WM.dsum a A B, ?_, ?_⟩
  · intro i j hi hj
    unfold WM.dsum
    by_cases h1 : i < a <;> by_cases h2 : j < a <;> simp only [h1, h2, ite_true, ite_false]
    · exact hA.tern i j h1 h2
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hB.tern _ _ (by omega) (by omega)
  · intro i j hi hj
    rw [sumN_split]
    have na : ∀ t, ¬ (a + t < a) := fun t => by omega
    by_cases h1 : i < a <;> by_cases h2 : j < a
    · have e1 : sumN a (fun l => WM.dsum a A B i l * WM.dsum a A B j l) =
          sumN a (fun l => A i l * A j l) :=
        sumN_congr (fun l hl => by simp [WM.dsum, h1, h2, hl])
      have e2 : sumN b (fun t => WM.dsum a A B i (a + t) * WM.dsum a A B j (a + t)) = 0 := by
        rw [← sumN_const_zero b]; exact sumN_congr (fun t _ => by simp [WM.dsum, h1, na])
      rw [e1, e2, hA.gram i j h1 h2]; simp
    · have e1 : sumN a (fun l => WM.dsum a A B i l * WM.dsum a A B j l) = 0 := by
        rw [← sumN_const_zero a]; exact sumN_congr (fun l hl => by simp [WM.dsum, h2, hl])
      have e2 : sumN b (fun t => WM.dsum a A B i (a + t) * WM.dsum a A B j (a + t)) = 0 := by
        rw [← sumN_const_zero b]; exact sumN_congr (fun t _ => by simp [WM.dsum, h1, na])
      rw [e1, e2, ite_neg' (by omega)]; rfl
    · have e1 : sumN a (fun l => WM.dsum a A B i l * WM.dsum a A B j l) = 0 := by
        rw [← sumN_const_zero a]; exact sumN_congr (fun l hl => by simp [WM.dsum, h1, hl])
      have e2 : sumN b (fun t => WM.dsum a A B i (a + t) * WM.dsum a A B j (a + t)) = 0 := by
        rw [← sumN_const_zero b]; exact sumN_congr (fun t _ => by simp [WM.dsum, h2, na])
      rw [e1, e2, ite_neg' (by omega)]; rfl
    · have e1 : sumN a (fun l => WM.dsum a A B i l * WM.dsum a A B j l) = 0 := by
        rw [← sumN_const_zero a]; exact sumN_congr (fun l hl => by simp [WM.dsum, h1, hl])
      have e2 : sumN b (fun t => WM.dsum a A B i (a + t) * WM.dsum a A B j (a + t)) =
          sumN b (fun t => B (i - a) t * B (j - a) t) :=
        sumN_congr (fun t _ => by simp [WM.dsum, h1, h2, na])
      rw [e1, e2, hB.gram _ _ (by omega) (by omega)]
      by_cases h : i = j
      · subst h; simp
      · rw [ite_neg' (by omega), ite_neg' h]; rfl

/-! ## Kronecker product -/

def kron (b : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => A (i / b) (j / b) * B (i % b) (j % b)

theorem div_mod_flat {b x y : Nat} (hy : y < b) : (x * b + y) / b = x ∧ (x * b + y) % b = y := by
  have hb : 0 < b := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]
  simp

/-- `W(a, k₁) ⊗ W(b, k₂)` is a `W(a b, k₁ k₂)`. -/
theorem HasW.kron {a b k₁ k₂ : Nat} (hA : HasW a k₁) (hB : HasW b k₂) :
    HasW (a * b) (k₁ * k₂) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have bnd : ∀ i, i < a * b → i / b < a ∧ i % b < b := by
    intro i hi
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    exact ⟨(Nat.div_lt_iff_lt_mul hb).2 hi, Nat.mod_lt _ hb⟩
  refine ⟨WM.kron b A B, ?_, ?_⟩
  · intro i j hi hj
    exact (hA.tern _ _ (bnd i hi).1 (bnd j hj).1).mul (hB.tern _ _ (bnd i hi).2 (bnd j hj).2)
  · intro i j hi hj
    rw [sumN_flat]
    have e : sumN a (fun x => sumN b (fun y =>
          WM.kron b A B i (x * b + y) * WM.kron b A B j (x * b + y))) =
        sumN a (fun x => sumN b (fun y =>
          (A (i / b) x * A (j / b) x) * (B (i % b) y * B (j % b) y))) := by
      refine sumN_congr (fun x _ => sumN_congr (fun y hy => ?_))
      simp only [WM.kron, (div_mod_flat hy).1, (div_mod_flat hy).2]
      grind
    rw [e, ← sumN_mul_sumN, hA.gram _ _ (bnd i hi).1 (bnd j hj).1,
      hB.gram _ _ (bnd i hi).2 (bnd j hj).2]
    have hi' := Nat.div_add_mod i b
    have hj' := Nat.div_add_mod j b
    by_cases hij : i = j
    · subst hij; simp
    · have hn : ¬ (i / b = j / b ∧ i % b = j % b) := fun ⟨h1, h2⟩ =>
        hij (by rw [← hi', ← hj', h1, h2])
      rw [ite_neg' hij]
      by_cases h1 : i / b = j / b
      · rw [ite_neg' (fun h2 => hn ⟨h1, h2⟩)]; simp
      · rw [ite_neg' h1]; simp

/-- The Hadamard matrix of order 2. -/
def had2 : Nat → Nat → Int := fun i j => if i = 1 ∧ j = 1 then -1 else 1

theorem HasW.two : HasW 2 2 := by
  refine ⟨had2, ?_, ?_⟩
  · intro i j hi hj; unfold had2 Tern; split <;> simp
  · intro i j hi hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide

/-- Doubling: `W(n, k)` gives `W(2n, 2k)`. -/
theorem HasW.double {n k : Nat} (h : HasW n k) : HasW (2 * n) (2 * k) := HasW.two.kron h

/-! ## Skew doubling -/

def IsSkew (n : Nat) (S : Nat → Nat → Int) : Prop :=
  ∀ i j, i < n → j < n → S j i = - S i j

/-- The 2 × 2 block matrix `[[S, S + I], [S - I, -S]]`. -/
def sdbl (n : Nat) (S : Nat → Nat → Int) : Nat → Nat → Int := fun i j =>
  if i < n then (if j < n then S i j else S i (j - n) + (if i = j - n then 1 else 0))
  else (if j < n then S (i - n) j - (if i - n = j then 1 else 0) else - S (i - n) (j - n))

/-- If `S` is a skew `W(n, c)` then `[[S, S + I], [S - I, -S]]` is a skew
`W(2n, 2c + 1)`. -/
theorem skewDouble {n c : Nat} {S : Nat → Nat → Int} (hW : IsW n c S) (hS : IsSkew n S) :
    IsW (n + n) (2 * c + 1) (sdbl n S) ∧ IsSkew (n + n) (sdbl n S) := by
  have diag : ∀ i, i < n → S i i = 0 := fun i hi => by have := hS i i hi hi; omega
  have na : ∀ t, ¬ (n + t < n) := fun t => by omega
  have G := hW.gram
  -- the four kinds of sums, with `δ i t = if i = t then 1 else 0`
  have sPP : ∀ i j, i < n → j < n → sumN n (fun t =>
      (S i t + (if i = t then 1 else 0)) * (S j t + (if j = t then 1 else 0))) =
      (if i = j then (c : Int) else 0) + S i j + S j i + (if i = j then 1 else 0) := by
    intro i j hi hj
    have e : sumN n (fun t => (S i t + (if i = t then 1 else 0)) * (S j t + (if j = t then 1 else 0)))
        = sumN n (fun t => (S i t * S j t + S i t * (if j = t then 1 else 0)) +
            (S j t * (if i = t then 1 else 0) +
              (if i = t then (1 : Int) else 0) * (if j = t then 1 else 0))) :=
      sumN_congr (fun t _ => by grind)
    rw [e, sumN_add, sumN_add, sumN_add, G i j hi hj, sumN_ind n j _ hj, sumN_ind n i _ hi,
      sumN_ind n j (fun t => if i = t then (1 : Int) else 0) hj]
    omega
  have sMM : ∀ i j, i < n → j < n → sumN n (fun t =>
      (S i t - (if i = t then 1 else 0)) * (S j t - (if j = t then 1 else 0))) =
      (if i = j then (c : Int) else 0) - S i j - S j i + (if i = j then 1 else 0) := by
    intro i j hi hj
    have e : sumN n (fun t => (S i t - (if i = t then 1 else 0)) * (S j t - (if j = t then 1 else 0)))
        = sumN n (fun t => (S i t * S j t - S i t * (if j = t then 1 else 0)) -
            (S j t * (if i = t then 1 else 0) -
              (if i = t then (1 : Int) else 0) * (if j = t then 1 else 0))) :=
      sumN_congr (fun t _ => by grind)
    rw [e, sumN_sub, sumN_sub, sumN_sub, G i j hi hj, sumN_ind n j _ hj, sumN_ind n i _ hi,
      sumN_ind n j (fun t => if i = t then (1 : Int) else 0) hj]
    omega
  have sXM : ∀ i j, i < n → j < n → sumN n (fun t =>
      S i t * (S j t - (if j = t then 1 else 0))) = (if i = j then (c : Int) else 0) - S i j := by
    intro i j hi hj
    have e : sumN n (fun t => S i t * (S j t - (if j = t then 1 else 0)))
        = sumN n (fun t => S i t * S j t - S i t * (if j = t then 1 else 0)) :=
      sumN_congr (fun t _ => by grind)
    rw [e, sumN_sub, G i j hi hj, sumN_ind n j _ hj]
  have sPX : ∀ i j, i < n → j < n → sumN n (fun t =>
      (S i t + (if i = t then 1 else 0)) * (- S j t)) = -(if i = j then (c : Int) else 0) - S j i := by
    intro i j hi hj
    have e : sumN n (fun t => (S i t + (if i = t then 1 else 0)) * (- S j t))
        = sumN n (fun t => -(S i t * S j t) - S j t * (if i = t then 1 else 0)) :=
      sumN_congr (fun t _ => by grind)
    rw [e, sumN_sub, sumN_neg, G i j hi hj, sumN_ind n i _ hi]
  have sMX : ∀ i j, i < n → j < n → sumN n (fun t =>
      (S i t - (if i = t then 1 else 0)) * S j t) = (if i = j then (c : Int) else 0) - S j i := by
    intro i j hi hj
    have e : sumN n (fun t => (S i t - (if i = t then 1 else 0)) * S j t)
        = sumN n (fun t => S i t * S j t - S j t * (if i = t then 1 else 0)) :=
      sumN_congr (fun t _ => by grind)
    rw [e, sumN_sub, G i j hi hj, sumN_ind n i _ hi]
  have sNP : ∀ i j, i < n → j < n → sumN n (fun t =>
      (- S i t) * (S j t + (if j = t then 1 else 0))) = -(if i = j then (c : Int) else 0) - S i j := by
    intro i j hi hj
    have e : sumN n (fun t => (- S i t) * (S j t + (if j = t then 1 else 0)))
        = sumN n (fun t => -(S i t * S j t) - S i t * (if j = t then 1 else 0)) :=
      sumN_congr (fun t _ => by grind)
    rw [e, sumN_sub, sumN_neg, G i j hi hj, sumN_ind n j _ hj]
  have sNN : ∀ i j, i < n → j < n → sumN n (fun t => (- S i t) * (- S j t)) =
      (if i = j then (c : Int) else 0) := by
    intro i j hi hj
    have e : sumN n (fun t => (- S i t) * (- S j t)) = sumN n (fun t => S i t * S j t) :=
      sumN_congr (fun t _ => by grind)
    rw [e, G i j hi hj]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hi hj
    unfold sdbl
    have T := hW.tern
    by_cases h1 : i < n <;> by_cases h2 : j < n <;> simp only [h1, h2, ite_true, ite_false]
    · exact T i j h1 h2
    · by_cases h : i = j - n
      · subst h; rw [diag _ (by omega), ite_pos' rfl]; right; left; rfl
      · rw [ite_neg' h, Int.add_zero]; exact T _ _ h1 (by omega)
    · by_cases h : i - n = j
      · subst h; rw [diag _ (by omega), ite_pos' rfl]; right; right; rfl
      · rw [ite_neg' h, Int.sub_zero]; exact T _ _ (by omega) h2
    · exact (T _ _ (by omega) (by omega)).neg
  · intro i j hi hj
    rw [sumN_split]
    by_cases h1 : i < n <;> by_cases h2 : j < n
    · have e1 : sumN n (fun l => sdbl n S i l * sdbl n S j l) = sumN n (fun l => S i l * S j l) :=
        sumN_congr (fun l hl => by simp [sdbl, h1, h2, hl])
      have e2 : sumN n (fun t => sdbl n S i (n + t) * sdbl n S j (n + t)) = sumN n (fun t =>
          (S i t + (if i = t then 1 else 0)) * (S j t + (if j = t then 1 else 0))) :=
        sumN_congr (fun t _ => by simp [sdbl, h1, h2, na])
      rw [e1, e2, G i j h1 h2, sPP i j h1 h2, hS i j h1 h2]
      by_cases h : i = j <;> simp [h] <;> omega
    · have e1 : sumN n (fun l => sdbl n S i l * sdbl n S j l) = sumN n (fun l =>
          S i l * (S (j - n) l - (if j - n = l then 1 else 0))) :=
        sumN_congr (fun l hl => by simp [sdbl, h1, h2, hl])
      have e2 : sumN n (fun t => sdbl n S i (n + t) * sdbl n S j (n + t)) = sumN n (fun t =>
          (S i t + (if i = t then 1 else 0)) * (- S (j - n) t)) :=
        sumN_congr (fun t _ => by simp [sdbl, h1, h2, na])
      rw [e1, e2, sXM i (j - n) h1 (by omega), sPX i (j - n) h1 (by omega),
        hS i (j - n) h1 (by omega), ite_neg' (show ¬ i = j by omega)]
      omega
    · have e1 : sumN n (fun l => sdbl n S i l * sdbl n S j l) = sumN n (fun l =>
          (S (i - n) l - (if i - n = l then 1 else 0)) * S j l) :=
        sumN_congr (fun l hl => by simp [sdbl, h1, h2, hl])
      have e2 : sumN n (fun t => sdbl n S i (n + t) * sdbl n S j (n + t)) = sumN n (fun t =>
          (- S (i - n) t) * (S j t + (if j = t then 1 else 0))) :=
        sumN_congr (fun t _ => by simp [sdbl, h1, h2, na])
      rw [e1, e2, sMX (i - n) j (by omega) h2, sNP (i - n) j (by omega) h2,
        hS (i - n) j (by omega) h2, ite_neg' (show ¬ i = j by omega)]
      omega
    · have e1 : sumN n (fun l => sdbl n S i l * sdbl n S j l) = sumN n (fun l =>
          (S (i - n) l - (if i - n = l then 1 else 0)) * (S (j - n) l - (if j - n = l then 1 else 0))) :=
        sumN_congr (fun l hl => by simp [sdbl, h1, h2, hl])
      have e2 : sumN n (fun t => sdbl n S i (n + t) * sdbl n S j (n + t)) = sumN n (fun t =>
          (- S (i - n) t) * (- S (j - n) t)) :=
        sumN_congr (fun t _ => by simp [sdbl, h1, h2, na])
      rw [e1, e2, sMM _ _ (by omega) (by omega), sNN _ _ (by omega) (by omega),
        hS (i - n) (j - n) (by omega) (by omega)]
      by_cases h : i = j
      · subst h; simp; omega
      · rw [ite_neg' (by omega), ite_neg' h, ite_neg' (by omega)]; simp
  · intro i j hi hj
    unfold sdbl
    by_cases h1 : i < n <;> by_cases h2 : j < n <;> simp only [h1, h2, ite_true, ite_false]
    · exact hS i j h1 h2
    · rw [hS _ _ h1 (by omega)]
      by_cases h : i = j - n
      · rw [ite_pos' h.symm, ite_pos' h]; omega
      · rw [ite_neg' (Ne.symm h), ite_neg' h]; omega
    · rw [hS _ _ (by omega) h2]
      by_cases h : i - n = j
      · rw [ite_pos' h.symm, ite_pos' h]; omega
      · rw [ite_neg' (Ne.symm h), ite_neg' h]; omega
    · rw [hS _ _ (by omega) (by omega)]

end WM
