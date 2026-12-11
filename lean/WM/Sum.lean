/-!
# Finite sums over `0, 1, ..., n - 1`

A self-contained replacement for the small part of a finite-sum library that
the weighing-matrix proofs need. `sumN n f = f 0 + f 1 + ... + f (n - 1)`.
`S m f` sums an integer-indexed function over one period `0, ..., m - 1`;
the key facts are that a period sum of an `m`-periodic function is invariant
under shifts `t ↦ t + c` and reflections `t ↦ c - t`.
-/

namespace WM

/-- `sumN n f = f 0 + ... + f (n - 1)`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

@[simp] theorem sumN_zero (f : Nat → Int) : sumN 0 f = 0 := rfl

theorem sumN_succ (n : Nat) (f : Nat → Int) : sumN (n + 1) f = sumN n f + f n := rfl

theorem sumN_congr {n : Nat} {f g : Nat → Int} (h : ∀ t, t < n → f t = g t) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, sumN_succ, ih (fun t ht => h t (by omega)), h n (by omega)]

@[simp] theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun t => f t + g t) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; omega

@[simp] theorem sumN_neg (n : Nat) (f : Nat → Int) :
    sumN n (fun t => -f t) = -sumN n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; omega

@[simp] theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun t => f t - g t) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; omega

@[simp] theorem sumN_const_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; rfl

theorem sumN_one (n : Nat) : sumN n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; omega

theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun t => c * f t) = c * sumN n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumN_succ, ih, Int.mul_add]

theorem sumN_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun t => f t * c) = sumN n f * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumN_succ, ih, Int.add_mul]

/-- Peel off the first term. -/
theorem sumN_succ' (n : Nat) (f : Nat → Int) :
    sumN (n + 1) f = f 0 + sumN n (fun t => f (t + 1)) := by
  induction n with
  | zero => simp [sumN_succ]
  | succ n ih => rw [sumN_succ, ih, sumN_succ]; omega

/-- Split `0, ..., a + b - 1` into `0, ..., a - 1` and `a, ..., a + b - 1`. -/
theorem sumN_split (a b : Nat) (f : Nat → Int) :
    sumN (a + b) f = sumN a f + sumN b (fun t => f (a + t)) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, sumN_succ, ih, sumN_succ]; omega

/-- A sum over `0, ..., a * b - 1` as a double sum. -/
theorem sumN_flat (a b : Nat) (f : Nat → Int) :
    sumN (a * b) f = sumN a (fun x => sumN b (fun y => f (x * b + y))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sumN_split, ih, sumN_succ]

theorem sumN_mul_sumN (a b : Nat) (f g : Nat → Int) :
    sumN a f * sumN b g = sumN a (fun x => sumN b (fun y => f x * g y)) := by
  rw [← sumN_mul_right]
  exact sumN_congr (fun x _ => (sumN_mul_left b (f x) g).symm)

/-- Reversing the order of summation. -/
theorem sumN_rev (n : Nat) (f : Nat → Int) :
    sumN n f = sumN n (fun t => f (n - 1 - t)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, sumN_succ', ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have : sumN n (fun t => f (n - 1 - t)) = sumN n (fun t => f (n - (t + 1))) :=
      sumN_congr (fun t _ => by congr 1; omega)
    rw [this]; omega

/-- Picking out one term with an indicator. -/
theorem sumN_ind (n q : Nat) (f : Nat → Int) (hq : q < n) :
    sumN n (fun t => f t * (if q = t then 1 else 0)) = f q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN_succ]
    by_cases h : q = n
    · subst h
      have : sumN q (fun t => f t * (if q = t then 1 else 0)) = 0 := by
        rw [← sumN_const_zero q]
        exact sumN_congr (fun t ht => by simp [show q ≠ t by omega])
      simp [this]
    · rw [ih (by omega)]; simp [h]

/-! ## Period sums of integer-indexed functions -/

/-- `x` has period `m`. -/
def Per (m : Nat) (x : Int → Int) : Prop := ∀ t, x (t + m) = x t

/-- Sum over one period. -/
def S (m : Nat) (f : Int → Int) : Int := sumN m (fun t => f (t : Int))

theorem S_neg (m : Nat) (f : Int → Int) : S m (fun t => -f t) = -S m f :=
  sumN_neg m _

theorem S_congr {m : Nat} {f g : Int → Int} (h : ∀ t, f t = g t) : S m f = S m g :=
  sumN_congr (fun t _ => h t)

theorem Per.mul {m : Nat} {x y : Int → Int} (hx : Per m x) (hy : Per m y) :
    Per m (fun t => x t * y t) := fun t => by simp only [hx t, hy t]

theorem Per.comp_add {m : Nat} {x : Int → Int} (hx : Per m x) (c : Int) :
    Per m (fun t => x (t + c)) := fun t => by
  have := hx (t + c); simp only [Int.add_right_comm t] at this ⊢; exact this

theorem Per.comp_neg {m : Nat} {x : Int → Int} (hx : Per m x) (c : Int) :
    Per m (fun t => x (c - t)) := fun t => by
  have := hx (c - (t + m))
  show x _ = x _
  rw [← this]; congr 1; omega

/-- Shift invariance of a period sum. -/
theorem S_shift {m : Nat} {f : Int → Int} (hf : Per m f) (c : Int) :
    S m (fun t => f (t + c)) = S m f := by
  cases m with
  | zero => rfl
  | succ m =>
    -- `g a` is the sum over the window `a, ..., a + m`.
    let g : Int → Int := fun a => sumN (m + 1) (fun t => f (a + t))
    have step : ∀ a, g (a + 1) = g a := by
      intro a
      simp only [g]
      rw [sumN_succ, sumN_succ']
      have h1 : f (a + 1 + (m : Nat)) = f a := by
        have := hf a; rw [← this]; congr 1; omega
      have h2 : sumN m (fun t => f (a + 1 + t)) = sumN m (fun t => f (a + ((t + 1 : Nat) : Int))) :=
        sumN_congr (fun t _ => by congr 1; omega)
      rw [h1, h2]; simp only [Int.cast_ofNat_Int, Int.add_zero]; omega
    have up : ∀ a (n : Nat), g (a + n) = g a := by
      intro a n
      induction n with
      | zero => simp
      | succ n ih => rw [show a + ((n + 1 : Nat) : Int) = a + n + 1 by omega, step, ih]
    have hc : g c = g 0 := by
      have e1 : c = -(c.natAbs : Int) + (c.natAbs + c).toNat := by omega
      have e2 : (0 : Int) = -(c.natAbs : Int) + c.natAbs := by omega
      rw [e1, up, e2, up]
    have : S (m + 1) (fun t => f (t + c)) = g c :=
      sumN_congr (fun t _ => by show f _ = f _; congr 1; omega)
    rw [this, hc]
    exact sumN_congr (fun t _ => by show f _ = f _; congr 1; omega)

/-- Reflection invariance of a period sum. -/
theorem S_reflect {m : Nat} {f : Int → Int} (hf : Per m f) (c : Int) :
    S m (fun t => f (c - t)) = S m f := by
  have h1 : S m (fun t => f (c - t)) = S m (fun t => f (t + (c - (m - 1)))) := by
    unfold S
    rw [sumN_rev]
    exact sumN_congr (fun t ht => by show f _ = f _; congr 1; omega)
  rw [h1, S_shift hf]

end WM
