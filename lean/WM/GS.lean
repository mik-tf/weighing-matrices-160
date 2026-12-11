import WM.Weighing
import WM.Corr
/-!
# The Goethals-Seidel array

Four `m`-periodic ternary sequences `a b c d` whose periodic autocorrelations
sum to `k` at shift `0` and to `0` at every other shift give a `W(4m, k)`.
Writing `c x = x(t - i)`, `R x = x(-1 - i - t)`, `T x = x(t + i + 1)`, the
block layout (row block `r`, column block `s`) is

```
  a c   b R   c R   d R
 -b R   a c   d T  -c T
 -c R  -d T   a c   b T
 -d R   c T  -b T   a c
```
-/

namespace WM

/-- Entry `(i, t)` of block `(r, s)` of the Goethals-Seidel array. -/
def gsE (a b c d : Int → Int) (r s i t : Nat) : Int :=
  match r, s with
  | 0, 0 => fP a (-(i : Int)) t
  | 0, 1 => fM b (-1 - (i : Int)) t
  | 0, 2 => fM c (-1 - (i : Int)) t
  | 0, 3 => fM d (-1 - (i : Int)) t
  | 1, 0 => - fM b (-1 - (i : Int)) t
  | 1, 1 => fP a (-(i : Int)) t
  | 1, 2 => fP d ((i : Int) + 1) t
  | 1, 3 => - fP c ((i : Int) + 1) t
  | 2, 0 => - fM c (-1 - (i : Int)) t
  | 2, 1 => - fP d ((i : Int) + 1) t
  | 2, 2 => fP a (-(i : Int)) t
  | 2, 3 => fP b ((i : Int) + 1) t
  | 3, 0 => - fM d (-1 - (i : Int)) t
  | 3, 1 => fP c ((i : Int) + 1) t
  | 3, 2 => - fP b ((i : Int) + 1) t
  | 3, 3 => fP a (-(i : Int)) t
  | _, _ => 0

theorem sumN_four (f : Nat → Int) : sumN 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp [sumN_succ]

section
variable {m k : Nat} {a b c d : Int → Int}

set_option linter.unusedSimpArgs false in
theorem gs_block (ha : Per m a) (hb : Per m b) (hc : Per m c) (hd : Per m d)
    (hpaf : ∀ s : Int, Corr m a a s + Corr m b b s + Corr m c c s + Corr m d d s =
      if s % m = 0 then (k : Int) else 0)
    {r r' i i' : Nat} (hr : r < 4) (hr' : r' < 4) (hi : i < m) (hi' : i' < m) :
    sumN 4 (fun s => sumN m (fun t => gsE a b c d r s i t * gsE a b c d r' s i' t)) =
      if r = r' ∧ i = i' then (k : Int) else 0 := by
  have sa : ∀ u, Corr m a a (-u) = Corr m a a u := fun u => (Corr_swap ha ha u).symm
  have sb : ∀ u, Corr m b b (-u) = Corr m b b u := fun u => (Corr_swap hb hb u).symm
  have sc : ∀ u, Corr m c c (-u) = Corr m c c u := fun u => (Corr_swap hc hc u).symm
  have sd : ∀ u, Corr m d d (-u) = Corr m d d u := fun u => (Corr_swap hd hd u).symm
  have vab : ∀ u, Conv m b a u = Conv m a b u := fun u => Conv_comm hb ha u
  have wab : ∀ u, Corr m b a u = Corr m a b (-u) := fun u => Corr_swap ha hb u
  have vac : ∀ u, Conv m c a u = Conv m a c u := fun u => Conv_comm hc ha u
  have wac : ∀ u, Corr m c a u = Corr m a c (-u) := fun u => Corr_swap ha hc u
  have vad : ∀ u, Conv m d a u = Conv m a d u := fun u => Conv_comm hd ha u
  have wad : ∀ u, Corr m d a u = Corr m a d (-u) := fun u => Corr_swap ha hd u
  have vbc : ∀ u, Conv m c b u = Conv m b c u := fun u => Conv_comm hc hb u
  have wbc : ∀ u, Corr m c b u = Corr m b c (-u) := fun u => Corr_swap hb hc u
  have vbd : ∀ u, Conv m d b u = Conv m b d u := fun u => Conv_comm hd hb u
  have wbd : ∀ u, Corr m d b u = Corr m b d (-u) := fun u => Corr_swap hb hd u
  have vcd : ∀ u, Conv m d c u = Conv m c d u := fun u => Conv_comm hd hc u
  have wcd : ∀ u, Corr m d c u = Corr m c d (-u) := fun u => Corr_swap hc hd u
  have e := hpaf ((i : Int) - i')
  simp only [sub_emod_eq_zero hi hi'] at e
  rw [sumN_four]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl|rfl|rfl|rfl <;>
  rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3) with rfl|rfl|rfl|rfl <;>
  simp only [gsE, Int.neg_mul, Int.mul_neg, Int.neg_neg, sumN_neg,
    PP ha ha, PP ha hb, PP ha hc, PP ha hd, PP hb ha, PP hb hb, PP hb hc, PP hb hd,
    PP hc ha, PP hc hb, PP hc hc, PP hc hd, PP hd ha, PP hd hb, PP hd hc, PP hd hd,
    MM ha ha, MM ha hb, MM ha hc, MM ha hd, MM hb ha, MM hb hb, MM hb hc, MM hb hd,
    MM hc ha, MM hc hb, MM hc hc, MM hc hd, MM hd ha, MM hd hb, MM hd hc, MM hd hd,
    PM ha ha, PM ha hb, PM ha hc, PM ha hd, PM hb ha, PM hb hb, PM hb hc, PM hb hd,
    PM hc ha, PM hc hb, PM hc hc, PM hc hd, PM hd ha, PM hd hb, PM hd hc, PM hd hd,
    MP ha ha, MP ha hb, MP ha hc, MP ha hd, MP hb ha, MP hb hb, MP hb hc, MP hb hd,
    MP hc ha, MP hc hb, MP hc hc, MP hc hd, MP hd ha, MP hd hb, MP hd hc, MP hd hd]
  all_goals grind


/-- The Goethals-Seidel matrix of order `4m`, row `p`, column `q`. -/
def gsMat (m : Nat) (a b c d : Int → Int) (p q : Nat) : Int :=
  gsE a b c d (p / m) (q / m) (p % m) (q % m)

theorem gsE_tern (ha : ∀ t, Tern (a t)) (hb : ∀ t, Tern (b t)) (hc : ∀ t, Tern (c t))
    (hd : ∀ t, Tern (d t)) (r s i t : Nat) : Tern (gsE a b c d r s i t) := by
  unfold gsE
  split <;> first
    | exact Tern.neg (ha _) | exact Tern.neg (hb _) | exact Tern.neg (hc _) | exact Tern.neg (hd _)
    | exact ha _ | exact hb _ | exact hc _ | exact hd _ | exact Or.inl rfl

theorem gs_isW (ha : Per m a) (hb : Per m b) (hc : Per m c) (hd : Per m d)
    (ta : ∀ t, Tern (a t)) (tb : ∀ t, Tern (b t)) (tc : ∀ t, Tern (c t)) (td : ∀ t, Tern (d t))
    (hpaf : ∀ s : Int, Corr m a a s + Corr m b b s + Corr m c c s + Corr m d d s =
      if s % m = 0 then (k : Int) else 0) :
    IsW (4 * m) k (gsMat m a b c d) where
  tern i j _ _ := gsE_tern ta tb tc td _ _ _ _
  gram p q hp hq := by
    have hm : 0 < m := by omega
    rw [sumN_flat]
    have inner : ∀ s, s < 4 → sumN m (fun t => gsMat m a b c d p (s * m + t) *
        gsMat m a b c d q (s * m + t)) =
        sumN m (fun t => gsE a b c d (p / m) s (p % m) t * gsE a b c d (q / m) s (q % m) t) := by
      intro s _
      refine sumN_congr (fun t ht => ?_)
      unfold gsMat
      rw [(div_mod_flat ht).1, (div_mod_flat ht).2]
    rw [sumN_congr inner, gs_block ha hb hc hd hpaf (Nat.div_lt_of_lt_mul (by omega))
      (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)]
    have iff : (p / m = q / m ∧ p % m = q % m) ↔ p = q := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [← Nat.div_add_mod p m, ← Nat.div_add_mod q m, h1, h2]
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases h : p = q
    · rw [ite_pos' h, ite_pos' (iff.2 h)]
    · rw [ite_neg' h, ite_neg' (fun h' => h (iff.1 h'))]

theorem gs_hasW (ha : Per m a) (hb : Per m b) (hc : Per m c) (hd : Per m d)
    (ta : ∀ t, Tern (a t)) (tb : ∀ t, Tern (b t)) (tc : ∀ t, Tern (c t)) (td : ∀ t, Tern (d t))
    (hpaf : ∀ s : Int, Corr m a a s + Corr m b b s + Corr m c c s + Corr m d d s =
      if s % m = 0 then (k : Int) else 0) :
    HasW (4 * m) k :=
  ⟨_, gs_isW ha hb hc hd ta tb tc td hpaf⟩

end

/-! ## A decidable checker for Goethals-Seidel witnesses -/

/-- The `m`-periodic sequence whose period is the list `L`. -/
def seqv (m : Nat) (L : List Int) (t : Int) : Int := L.getD (t % m).toNat 0

def ternB (x : Int) : Bool := x == 0 || x == 1 || x == -1

/-- Checks that `A B C D` have length `m`, are ternary, and that their periodic
autocorrelations sum to `k` at shift `0` and to `0` at shifts `1, ..., m-1`. -/
def gsOK (m k : Nat) (A B C D : List Int) : Bool :=
  0 < m && A.all ternB && B.all ternB && C.all ternB && D.all ternB &&
  (List.range m).all (fun s =>
    Corr m (seqv m A) (seqv m A) s + Corr m (seqv m B) (seqv m B) s +
    Corr m (seqv m C) (seqv m C) s + Corr m (seqv m D) (seqv m D) s ==
      if s = 0 then (k : Int) else 0)

theorem seqv_per (m : Nat) (L : List Int) : Per m (seqv m L) := fun t => by
  unfold seqv; rw [← Int.emod_eq_add_self_emod]

theorem ternB_tern {x : Int} (h : ternB x = true) : Tern x := by
  unfold ternB at h; unfold Tern
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

theorem getD_tern {L : List Int} (h : L.all ternB = true) (n : Nat) : Tern (L.getD n 0) := by
  induction L generalizing n with
  | nil => exact Or.inl rfl
  | cons x L ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases n with
    | zero => exact ternB_tern h.1
    | succ n => simpa using ih h.2 n

theorem gsOK_sound {m k : Nat} {A B C D : List Int} (h : gsOK m k A B C D = true) :
    HasW (4 * m) k := by
  simp only [gsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, tA⟩, tB⟩, tC⟩, tD⟩, hs⟩ := h
  refine gs_hasW (seqv_per m A) (seqv_per m B) (seqv_per m C) (seqv_per m D)
    (fun t => getD_tern (List.all_eq_true.2 tA) _) (fun t => getD_tern (List.all_eq_true.2 tB) _) (fun t => getD_tern (List.all_eq_true.2 tC) _)
    (fun t => getD_tern (List.all_eq_true.2 tD) _) (fun s => ?_)
  have e : ∀ L : List Int, Corr m (seqv m L) (seqv m L) s =
      Corr m (seqv m L) (seqv m L) ((s % m).toNat : Nat) := fun L => by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact ((Corr_per (seqv_per m L)).emod s).symm
  rw [e A, e B, e C, e D, hs _ (by
    have := Int.emod_lt_of_pos s (show (0 : Int) < m by omega)
    have := Int.emod_nonneg s (show (m : Int) ≠ 0 by omega)
    omega)]
  have : (s % m).toNat = 0 ↔ s % m = 0 := by
    have := Int.emod_nonneg s (show (m : Int) ≠ 0 by omega)
    omega
  by_cases h0 : s % m = 0
  · rw [ite_pos' (this.2 h0), ite_pos' h0]
  · rw [ite_neg' (fun h' => h0 (this.1 h')), ite_neg' h0]

end WM
