import WM.GS

/-!
# Bordered circulant conference matrices (Paley type)

Let `x` be a `q`-periodic ternary sequence with zero sum whose periodic
autocorrelation is `q - 1` at shift `0` and `-1` at every other shift (the
Legendre symbol modulo an odd prime `q` is the standard example). Then the
bordered matrix with first row `(0, 1, ..., 1)`, first column `(0, ε, ..., ε)`
and entry `x (j - i)` at `(i, j)`, `i, j ≥ 1`, is a `W(q + 1, q)`. If `ε = -1`
and `x (-t) = -x t` it is skew-symmetric.
-/

namespace WM

def bord (ε : Int) (x : Int → Int) (i j : Nat) : Int :=
  if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then ε else x ((j : Int) - i))

section
variable {q : Nat} {x : Int → Int}

theorem bord_row (hx : Per q x) (hsum : S q x = 0) (j : Nat) :
    sumN q (fun l => x (((l + 1 : Nat) : Int) - ((j + 1 : Nat) : Int))) = 0 := by
  have := S_shift hx (-(j : Int))
  rw [hsum] at this
  rw [← this]; unfold S
  exact sumN_congr (fun t _ => by congr 1; omega)

theorem bord_isW (hx : Per q x) (tx : ∀ t, Tern (x t)) (ε : Int) (hε : ε = 1 ∨ ε = -1)
    (hsum : S q x = 0)
    (hcorr : ∀ s : Int, Corr q x x s = if s % q = 0 then (q : Int) - 1 else -1) :
    IsW (q + 1) q (bord ε x) where
  tern i j _ _ := by
    unfold bord
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ite_true, ite_false]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases hε with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact tx _
  gram i j hi hj := by
    rw [sumN_succ']
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [bord, ite_true, Int.mul_zero, Int.zero_add, Nat.succ_ne_zero, ite_false,
          Int.mul_one]
        rw [sumN_one]
      | succ j' =>
        simp only [bord, ite_true, Nat.succ_ne_zero, ite_false, Int.one_mul, Int.zero_mul,
          Int.zero_add]
        rw [ite_neg' (show ¬ (0 = j' + 1) by omega)]
        exact bord_row hx hsum j'
    | succ i' =>
      cases j with
      | zero =>
        simp only [bord, ite_true, Nat.succ_ne_zero, ite_false, Int.mul_one, Int.mul_zero,
          Int.zero_add]
        exact bord_row hx hsum i'
      | succ j' =>
        simp only [bord, Nat.succ_ne_zero, ite_true, ite_false]
        have e : sumN q (fun t => x (((t + 1 : Nat) : Int) - ((i' + 1 : Nat) : Int)) *
            x (((t + 1 : Nat) : Int) - ((j' + 1 : Nat) : Int))) =
            Corr q x x ((i' : Int) - j') := by
          have := PP hx hx (-(i' : Int)) (-(j' : Int))
          rw [show (-(j' : Int)) - (-(i' : Int)) = i' - j' by omega] at this
          rw [← this]
          exact sumN_congr (fun t _ => by unfold fP; congr 2 <;> omega)
        rw [e, hcorr, show ε * ε = 1 by rcases hε with rfl | rfl <;> rfl]
        by_cases h : i' = j'
        · subst h
          rw [Int.sub_self, Int.zero_emod, ite_pos' rfl, ite_pos' rfl]
          omega
        · rw [ite_neg' (fun h' => h ((sub_emod_eq_zero (by omega) (by omega)).1 h')),
            ite_neg' (show ¬ (i' + 1 = j' + 1) by omega)]
          omega

theorem bord_skew (hodd : ∀ t, x (-t) = -x t) : IsSkew (q + 1) (bord (-1) x) := by
  intro i j _ _
  unfold bord
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ite_true, ite_false]
  all_goals first | rfl | decide | (rw [← hodd]; congr 1; omega)

end

/-- Checks that `L` is the period of a ternary sequence with zero sum and
autocorrelation `q - 1` at `0` and `-1` at shifts `1, ..., q - 1`. -/
def palOK (q : Nat) (L : List Int) : Bool :=
  0 < q && L.all ternB && sumN q (fun t => seqv q L t) == 0 &&
  (List.range q).all (fun s =>
    Corr q (seqv q L) (seqv q L) s == if s = 0 then (q : Int) - 1 else -1)

/-- Checks that the sequence of `L` is odd at `0, ..., q - 1`. -/
def oddOK (q : Nat) (L : List Int) : Bool :=
  (List.range q).all (fun t => seqv q L (-(t : Int)) == - seqv q L t)

theorem palOK_isW {q : Nat} {L : List Int} (h : palOK q L = true) (ε : Int)
    (hε : ε = 1 ∨ ε = -1) : IsW (q + 1) q (bord ε (seqv q L)) := by
  simp only [palOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hq, tL⟩, hs⟩, hc⟩ := h
  have hc := List.all_eq_true.1 hc
  refine bord_isW (seqv_per q L) (fun t => getD_tern tL _) ε hε hs (fun s => ?_)
  have hnn := Int.emod_nonneg s (show (q : Int) ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos s (show (0 : Int) < q by omega)
  have e := hc (s % q).toNat (List.mem_range.2 (by omega))
  simp only [beq_iff_eq, Int.toNat_of_nonneg hnn] at e
  rw [← (Corr_per (seqv_per q L)).emod s, e]
  have : (s % q).toNat = 0 ↔ s % q = 0 := by omega
  by_cases h0 : s % q = 0
  · rw [ite_pos' (this.2 h0), ite_pos' h0]
  · rw [ite_neg' (fun h' => h0 (this.1 h')), ite_neg' h0]

theorem palOK_hasW {q : Nat} {L : List Int} (h : palOK q L = true) : HasW (q + 1) q :=
  ⟨_, palOK_isW h 1 (Or.inl rfl)⟩

theorem oddOK_odd {q : Nat} {L : List Int} (hq : 0 < q) (h : oddOK q L = true) (t : Int) :
    seqv q L (-t) = - seqv q L t := by
  have h := List.all_eq_true.1 h
  have hnn := Int.emod_nonneg t (show (q : Int) ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos t (show (0 : Int) < q by omega)
  have e := h (t % q).toNat (List.mem_range.2 (by omega))
  simp only [beq_iff_eq, Int.toNat_of_nonneg hnn] at e
  have p := seqv_per q L
  have k1 : seqv q L (-t) = seqv q L (-(t % q)) := by
    have := p.add_mul (-(t % q)) (-(t / q))
    rw [← this]; congr 1
    have := Int.emod_add_mul_ediv t q
    rw [Int.mul_neg]; omega
  rw [k1, e, p.emod]

/-- A skew `W(q + 1, q)` from a checked odd sequence. -/
theorem palOK_skew {q : Nat} {L : List Int} (h : palOK q L = true) (ho : oddOK q L = true) :
    ∃ S, IsW (q + 1) q S ∧ IsSkew (q + 1) S := by
  have hq : 0 < q := by
    simp only [palOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
  exact ⟨_, palOK_isW h (-1) (Or.inr rfl), bord_skew (oddOK_odd hq ho)⟩

end WM
