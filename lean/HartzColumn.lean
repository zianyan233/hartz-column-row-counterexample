module
public import HartzCore
public import Mathlib.Data.Finset.Union

/-! Finite-subset energy inequalities for arbitrary coefficient sequences.
The two real components give the complex norm without any truncation hypothesis. -/
@[expose] public section
noncomputable section
namespace Hartz
open Finset
open scoped Classical

abbrev Seq := Index → ℝ
abbrev Cut := Finset Index

def component (f : Seq) (y : Index) (i : I) : ℝ :=
  if 2 ≤ y i then f (down y i) else 0

/-- Convolution with p = z₁² + z₂² + z₃² + z₄². -/
def T (f : Seq) : Seq := fun y => ∑ i, component f y i

def q (f : Seq) (x : Index) : ℝ := wt x * f x ^ 2
def mass (f : Seq) (S : Cut) : ℝ := ∑ x ∈ S, q f x
def cost (W : ℕ → ℝ) (f : Seq) (S : Cut) : ℝ := ∑ x ∈ S, W (deg x) * q f x
def flow (W : ℕ → ℝ) (f : Seq) (i : I) (x : Index) : ℝ :=
  W (deg x + 2) * (edge x i * f x ^ 2)

theorem q_nonneg (f : Seq) (x : Index) : 0 ≤ q f x :=
  mul_nonneg (wt_pos x).le (sq_nonneg _)

theorem flow_nonneg (W : ℕ → ℝ) (hp : ∀ n, 0 ≤ W n) (f : Seq) (i : I) (x : Index) :
    0 ≤ flow W f i x :=
  mul_nonneg (hp _) (mul_nonneg (edge_nonneg _ _) (sq_nonneg _))

theorem cauchy_at (f : Seq) (y : Index) :
    (T f y)^2 ≤ (pairs y : ℝ) *
      ∑ i, (component f y i)^2 / (↑(y i / 2 : ℕ) : ℝ) := by
  unfold T pairs
  rw [Nat.cast_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    positivity
  · intro i _
    positivity
  · intro i _
    by_cases e : 2 ≤ y i
    · have h : (0:ℝ) < ↑(y i / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [mul_div_cancel₀ _ h.ne']
    · simp [component,e]

theorem local_flow (W : ℕ → ℝ) (hp : ∀ n, 0 ≤ W n) (f : Seq) (y : Index) :
    W (deg y) * q (T f) y ≤
    ∑ i, if 2 ≤ y i then flow W f i (down y i) else 0 := by
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cauchy_at f y) (wt_pos _).le) (hp _)).trans_eq ?_
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : 2 ≤ y i
  · simp only [if_pos e, component, flow, edge, up_down _ _ e]
    have h := congrArg deg (up_down y i e)
    have k := congrArg pairs (up_down y i e)
    rw [deg_up] at h
    rw [pairs_up] at k
    have l : down y i i / 2 + 1 = y i / 2 := by simp [down]; omega
    rw [h, ← Nat.cast_add_one, k, ← Nat.cast_add_one, l]
    simp only [div_eq_mul_inv]
    ring
  · simp [e,component]

def parents (S : Cut) : Cut := univ.biUnion (fun i : I => S.image (fun y => down y i))

theorem collect (S D : Cut) (c : parents S ⊆ D) (i : I) (g : Seq) (hp : ∀ x, 0 ≤ g x) :
    (∑ y ∈ S, if 2 ≤ y i then g (down y i) else 0) ≤ ∑ x ∈ D, g x := by
  let F := S.filter (fun y => 2 ≤ y i)
  have hin : F.image (fun y => down y i) ⊆ D := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact c (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩⟩)
  have inj : Set.InjOn (fun y => down y i) (↑F : Set Index) := by
    intro x hx y hy he
    have h := congrArg (fun z => up z i) he
    exact (up_down x i (mem_filter.mp hx).2).symm.trans
      (h.trans (up_down y i (mem_filter.mp hy).2))
  rw [← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hin (fun x _ _ => hp x))
  rw [sum_image inj]

theorem step (S D : Cut) (c : parents S ⊆ D)
    (W : ℕ → ℝ) (hp : ∀ n, 0 ≤ W n) (f : Seq) :
    cost W (T f) S ≤ cost (fun n => W (n+2) * level n) f D := by
  unfold cost
  refine (sum_le_sum (s := S) (fun y _ => local_flow W hp f y)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ =>
    collect S D c i (flow W f i) (flow_nonneg W hp f i))).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  unfold flow q
  rw [← mul_sum, ← sum_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (edge_sum x) (sq_nonneg (f x))) (hp _)).trans_eq ?_
  ring

theorem one_step (S D : Cut) (c : parents S ⊆ D) (f : Seq) :
    mass (T f) S ≤ cost level f D := by
  simpa [mass,cost] using step S D c (fun _ => 1) (fun _ => zero_le_one) f

def ancestors (U V : Cut) : Cut := parents U ∪ parents (parents V)

theorem column (U V : Cut) (f : Seq) :
    mass (T f) U + mass (T (T f)) V ≤ C * mass f (ancestors U V) := by
  have h := one_step U (ancestors U V) subset_union_left f
  have k := (one_step V (parents V) (by exact fun _ h => h) (T f)).trans
    (step (parents V) (ancestors U V) subset_union_right level (fun n => (level_pos n).le) f)
  refine (add_le_add h k).trans ?_
  unfold cost mass
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap (deg x)) (q_nonneg f x))
  exact le_of_eq (by ring)

/-- Squared mass of complex coefficients (f,g) in an arbitrary finite set. -/
def cmass (f g : Seq) (S : Cut) : ℝ := mass f S + mass g S

/-- The estimate is uniform for EVERY pair of finite output sets, for every
complex input with squared partial norms bounded by B. -/
theorem complex_column (f g : Seq) (B : ℝ) (h : ∀ S, cmass f g S ≤ B) (U V : Cut) :
    cmass (T f) (T g) U + cmass (T (T f)) (T (T g)) V ≤ C * B := by
  unfold cmass
  rw [add_add_add_comm]
  refine (add_le_add (column U V f) (column U V g)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (by norm_num [C])

#print axioms Hartz.cauchy_at
#print axioms Hartz.collect
#print axioms Hartz.step
#print axioms Hartz.complex_column
end Hartz
