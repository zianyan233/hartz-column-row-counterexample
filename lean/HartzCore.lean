module
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The all-degree local transition bound, for the four-variable
coefficient realization at a = 231/100. No finite cutoff is fixed. -/
@[expose] public section
noncomputable section
namespace Hartz
open Finset

def den (n : ℕ) : ℝ := (231/100 + n) * (331/100 + n)
def u (s : ℕ) : ℝ := 4 * (s+1:ℝ) * (s+2:ℝ) / den (2*s)
def level (n : ℕ) : ℝ := u (n/2)
def C : ℝ := 12502960000 / 5832980307

theorem den_pos (n : ℕ) : 0 < den n := by unfold den; positivity
theorem u_pos (s : ℕ) : 0 < u s := by unfold u den; positivity
theorem level_pos (n : ℕ) : 0 < level n := u_pos _

theorem tail (s : ℕ) : u (s+2) ≤ u 0 := by
  unfold u
  rw [div_le_div_iff₀ (den_pos _) (den_pos _), ← sub_nonneg]
  unfold den
  push_cast
  ring_nf
  positivity

theorem peak (s : ℕ) : u s ≤ u 1 := by
  match s with
  | 0 => norm_num [u,den]
  | 1 => exact le_rfl
  | k+2 => exact (tail k).trans (by norm_num [u,den])

theorem cap (n : ℕ) : level n * (1 + level (n+2)) ≤ C := by
  unfold level
  rw [Nat.add_div_right n (by decide : 0 < 2)]
  generalize n / 2 = s
  match s with
  | 0 => norm_num [u,den,C]
  | 1 => norm_num [u,den,C]
  | k+2 =>
    apply (mul_le_mul (tail k) (add_le_add (le_refl (1 : ℝ)) (peak (k+2+1)))
      (add_nonneg zero_le_one (u_pos _).le) (u_pos _).le).trans
    norm_num [u,den,C]

theorem gap : C < u 1 * (1 + u 0) := by norm_num [C,u,den]

theorem split_local (k : ℕ) :
    ((k:ℝ)+1)*(k+2) / ((↑(k/2:ℕ) : ℝ)+1)
      = 2 * (2*(k:ℝ)+1-2*↑(k/2:ℕ)) := by
  have p : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  generalize k/2 = m at *
  rcases p with h|h <;> rw [h] <;> push_cast <;> field_simp <;> ring

theorem local_bound (n t : ℕ) (h : 2*t ≤ n) :
    4*((t:ℝ)+1)*((n:ℝ)+2-t) / den n ≤ level n := by
  unfold level
  have p : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  generalize n/2 = s at *
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s by omega)
  rcases p with h|h
  · rw [h]
    unfold u
    apply div_le_div_of_nonneg_right _ (den_pos _).le
    rw [← sub_nonneg]
    push_cast
    ring_nf
    positivity
  · rw [h]
    unfold u
    rw [div_le_div_iff₀ (den_pos _) (den_pos _), ← sub_nonneg]
    unfold den
    push_cast
    ring_nf
    positivity

abbrev I := Fin 4
abbrev Index := I → ℕ

def up (x : Index) (i : I) : Index := fun j => x j + if j = i then 2 else 0
def down (x : Index) (i : I) : Index := fun j => x j - if j = i then 2 else 0
def deg (x : Index) : ℕ := ∑ i, x i
def pairs (x : Index) : ℕ := ∑ i, x i / 2
def fact (x : Index) : ℝ := ∏ i, (Nat.factorial (x i) : ℝ)
def poch : ℕ → ℝ
  | 0 => 1
  | k+1 => (231/100 + k) * poch k
def wt (x : Index) : ℝ := fact x / poch (deg x)

theorem poch_pos (k : ℕ) : 0 < poch k := by
  induction k with
  | zero => simp [poch]
  | succ k ih => rw [poch]; positivity

theorem wt_pos (x : Index) : 0 < wt x :=
  div_pos (prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (x i)))) (poch_pos _)

@[simp] theorem down_up (x : Index) (i : I) : down (up x i) i = x := by
  funext j
  simp [down,up]

theorem up_down (x : Index) (i : I) (h : 2 ≤ x i) : up (down x i) i = x := by
  funext j
  by_cases e : j=i
  · simp [up,down,e,h]
  · simp [up,down,e]

@[simp] theorem deg_up (x : Index) (i : I) : deg (up x i) = deg x + 2 := by
  simp [deg,up,sum_add_distrib]

@[simp] theorem pairs_up (x : Index) (i : I) : pairs (up x i) = pairs x + 1 := by
  have h (j : I) : up x i j / 2 = x j / 2 + if j = i then 1 else 0 := by
    by_cases e : j=i <;> simp [up,e]
  simp [pairs,h,sum_add_distrib]

theorem pairs_le (x : Index) : 2 * pairs x ≤ deg x := by
  unfold pairs deg
  rw [mul_sum]
  exact sum_le_sum (fun i _ => by omega)

theorem fact_up (x : Index) (i : I) :
    fact (up x i) = ((x i:ℝ)+1) * (x i+2:ℝ) * fact x := by
  have h (j : I) : (Nat.factorial (up x i j):ℝ) =
      (if j=i then ((x i:ℝ)+1)*(x i+2:ℝ) else 1) * Nat.factorial (x j) := by
    by_cases e : j=i
    · subst j
      simp only [up, if_true, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    · simp [up,e]
  simp only [fact,h]
  rw [prod_mul_distrib]
  simp

theorem wt_up (x : Index) (i : I) :
    wt (up x i) = wt x * (((x i:ℝ)+1)*(x i+2:ℝ)) / den (deg x) := by
  have h : poch (deg x+2) = den (deg x) * poch (deg x) := by
    rw [poch,poch]
    unfold den
    push_cast
    ring
  unfold wt
  rw [fact_up,deg_up,h]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Transported cost of the edge from x to x+2e_i. -/
def edge (x : Index) (i : I) : ℝ :=
  wt (up x i) * ((pairs x:ℝ)+1) / ((↑(x i / 2 : ℕ) : ℝ)+1)

theorem edge_nonneg (x : Index) (i : I) : 0 ≤ edge x i := by
  have := wt_pos (up x i)
  unfold edge
  positivity

theorem edge_sum (x : Index) : ∑ i, edge x i ≤ wt x * level (deg x) := by
  have h (i : I) : edge x i =
      wt x * ((pairs x:ℝ)+1) / den (deg x) *
      (2*(2*(x i:ℝ)+1-2*↑(x i/2:ℕ))) := by
    unfold edge
    rw [wt_up, ← split_local (x i)]
    simp only [div_eq_mul_inv]
    ring
  have hh : (∑ i : I, (2*(2*(x i:ℝ)+1-2*↑(x i/2:ℕ)))) =
      4*((deg x:ℝ)+2-pairs x) := by
    simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
      I,Fintype.card_fin,nsmul_eq_mul,deg,pairs,Nat.cast_sum]
    norm_num
    ring
  simp only [h]
  rw [← mul_sum,hh]
  calc
    _ = wt x * (4*((pairs x:ℝ)+1)*((deg x:ℝ)+2-pairs x) / den (deg x)) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (local_bound _ _ (pairs_le x)) (wt_pos _).le

#print axioms Hartz.cap
#print axioms Hartz.gap
#print axioms Hartz.local_bound
#print axioms Hartz.wt_up
#print axioms Hartz.edge_sum
end Hartz
