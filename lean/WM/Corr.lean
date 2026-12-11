import WM.Sum
/-!
# Periodic correlation and convolution

For `m`-periodic sequences `x y : Int → Int` we use the periodic
correlation `Corr m x y c = Σ_t x t · y (t + c)` and the periodic convolution
`Conv m x y c = Σ_t x t · y (c - t)`, each summed over one period.
-/

namespace WM

def Corr (m : Nat) (x y : Int → Int) (c : Int) : Int := S m (fun t => x t * y (t + c))
def Conv (m : Nat) (x y : Int → Int) (c : Int) : Int := S m (fun t => x t * y (c - t))

/-- `t ↦ x (t + α)`, a forward-shifted copy of `x`. -/
def fP (x : Int → Int) (α : Int) (t : Nat) : Int := x ((t : Int) + α)
/-- `t ↦ x (α - t)`, a reflected copy of `x`. -/
def fM (x : Int → Int) (α : Int) (t : Nat) : Int := x (α - (t : Int))

section
variable {m : Nat} {x y : Int → Int}

theorem PP (hx : Per m x) (hy : Per m y) (α β : Int) :
    sumN m (fun t => fP x α t * fP y β t) = Corr m x y (β - α) := by
  have hg : Per m (fun u => x u * y (u + (β - α))) := hx.mul (hy.comp_add _)
  have := S_shift hg α
  unfold Corr; rw [← this]; unfold S
  exact sumN_congr (fun t _ => by
    show x _ * y _ = x _ * y _
    congr 1; congr 1; omega)

theorem MM (hx : Per m x) (hy : Per m y) (α β : Int) :
    sumN m (fun t => fM x α t * fM y β t) = Corr m x y (β - α) := by
  have hg : Per m (fun u => x u * y (u + (β - α))) := hx.mul (hy.comp_add _)
  have := S_reflect hg α
  unfold Corr; rw [← this]; unfold S
  exact sumN_congr (fun t _ => by
    show x _ * y _ = x _ * y _
    congr 1; congr 1; omega)

theorem PM (hx : Per m x) (hy : Per m y) (α β : Int) :
    sumN m (fun t => fP x α t * fM y β t) = Conv m x y (α + β) := by
  have hg : Per m (fun u => x u * y ((α + β) - u)) := hx.mul (hy.comp_neg _)
  have := S_shift hg α
  unfold Conv; rw [← this]; unfold S
  exact sumN_congr (fun t _ => by
    show x _ * y _ = x _ * y _
    congr 1; congr 1; omega)

theorem MP (hx : Per m x) (hy : Per m y) (α β : Int) :
    sumN m (fun t => fM x α t * fP y β t) = Conv m x y (α + β) := by
  have hg : Per m (fun u => x u * y ((α + β) - u)) := hx.mul (hy.comp_neg _)
  have := S_reflect hg α
  unfold Conv; rw [← this]; unfold S
  exact sumN_congr (fun t _ => by
    show x _ * y _ = x _ * y _
    congr 1; congr 1; omega)

theorem Corr_swap (hx : Per m x) (hy : Per m y) (c : Int) :
    Corr m y x c = Corr m x y (-c) := by
  have hf : Per m (fun t => y t * x (t + c)) := hy.mul (hx.comp_add _)
  unfold Corr
  rw [← S_shift hf (-c)]
  refine S_congr (fun t => ?_)
  show y _ * x _ = x _ * y _
  rw [Int.mul_comm]; congr 1; congr 1; omega

theorem Conv_comm (hx : Per m x) (hy : Per m y) (c : Int) :
    Conv m x y c = Conv m y x c := by
  have hf : Per m (fun t => y t * x (c - t)) := hy.mul (hx.comp_neg _)
  unfold Conv
  rw [← S_reflect hf c]
  refine S_congr (fun t => ?_)
  show x _ * y _ = y _ * x _
  rw [Int.mul_comm]; congr 1; congr 1; omega

theorem Corr_per (hy : Per m y) : Per m (Corr m x y) := fun c => by
  unfold Corr
  refine S_congr (fun t => ?_)
  show x _ * y _ = x _ * y _
  rw [← hy (t + c)]; congr 2; omega

end

theorem Per.add_mul_nat {m : Nat} {f : Int → Int} (hf : Per m f) (c : Int) (n : Nat) :
    f (c + m * n) = f c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← hf (c + m * n)]; congr 1
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_assoc]

theorem Per.add_mul {m : Nat} {f : Int → Int} (hf : Per m f) (c q : Int) :
    f (c + m * q) = f c := by
  cases q with
  | ofNat n => exact hf.add_mul_nat c n
  | negSucc n =>
    have := hf.add_mul_nat (c + m * Int.negSucc n) (n + 1)
    rw [← this]; congr 1
    rw [Int.add_assoc, ← Int.mul_add, Int.negSucc_eq]
    rw [show (-((n:Int) + 1) + ((n + 1 : Nat) : Int)) = 0 by omega, Int.mul_zero, Int.add_zero]

theorem Per.emod {m : Nat} {f : Int → Int} (hf : Per m f) (c : Int) :
    f (c % m) = f c := by
  have := hf.add_mul (c % m) (c / m)
  rw [Int.emod_add_mul_ediv] at this
  exact this.symm

/-- For `i, j < m`, the difference `i - j` is divisible by `m` only if `i = j`. -/
theorem sub_emod_eq_zero {m i j : Nat} (hi : i < m) (hj : j < m) :
    ((i : Int) - j) % m = 0 ↔ i = j := by
  constructor
  · intro h
    by_cases hij : j ≤ i
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; omega
    · have e : ((i : Int) - j) % m = ((i : Int) - j + m) % m := Int.emod_eq_add_self_emod
      rw [e, Int.emod_eq_of_lt (by omega) (by omega)] at h; omega
  · intro h; subst h; simp

end WM
