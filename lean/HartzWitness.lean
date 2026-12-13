module
public import HartzColumn

/-! Exact row witness for the same convolution, and a rationally normalized
violation of the column-to-row implication in the complex coefficient model. -/
@[expose] public section
noncomputable section
namespace Hartz
open Finset
open scoped Classical

def zeroIndex : Index := fun _ => 0
def atom (z : Index) : Seq := fun x => if x = z then 1 else 0
def e : Seq := atom zeroIndex
def mulC (c : ℝ) (f : Seq) : Seq := fun x => c * f x
def pp (i j : I) : Index := up (up zeroIndex j) i
def out : Cut := univ.biUnion (fun i : I => univ.image (pp i))

@[simp] theorem zeroDegree : deg zeroIndex = 0 := by simp [deg,zeroIndex]
@[simp] theorem zeroWeight : wt zeroIndex = 1 := by
  rw [wt,zeroDegree]
  simp [fact,zeroIndex,poch]

theorem atom_cost (S : Cut) (W : ℕ → ℝ) (h : 0 ≤ W 0) : cost W e S ≤ W 0 := by
  unfold cost
  have he : ∀ x, W (deg x) * q e x = if x=zeroIndex then W (deg x)*wt x else 0 := by
    intro x
    by_cases hv : x=zeroIndex <;> simp [q,e,atom,hv]
  simp only [he, sum_ite_eq',zeroDegree,zeroWeight,mul_one]
  split
  · exact le_rfl
  · exact h

theorem e_bound (S : Cut) : mass e S ≤ 1 := by
  simpa [cost,mass] using atom_cost S (fun _ => 1) zero_le_one

theorem p_bound (S : Cut) : mass (T e) S ≤ u 0 :=
  (one_step S (parents S) (fun _ h => h) e).trans
    (atom_cost (parents S) level (level_pos 0).le)

theorem component_atom (x y : Index) (i : I) :
    component (atom x) y i = atom (up x i) y := by
  unfold component atom
  by_cases e : 2 ≤ y i
  · have h : down y i = x ↔ y = up x i := by
      constructor
      · rintro rfl
        exact (up_down y i e).symm
      · rintro rfl
        exact down_up x i
    simp only [if_pos e,h]
  · have h : y ≠ up x i := by
      intro h
      subst y
      simp [up] at e
    rw [if_neg e,if_neg h]

theorem expansion (y : Index) : T (T e) y = ∑ i, ∑ j, atom (pp i j) y := by
  unfold T
  apply sum_congr rfl
  intro i _
  have h (j : I) : atom (pp i j) y = component (atom (up zeroIndex j)) y i :=
    (component_atom _ _ _).symm
  simp only [h,e,component_atom zeroIndex]
  by_cases hi : 2 ≤ y i <;> simp [component,hi]

theorem atom_nonneg (x y : Index) : 0 ≤ atom x y := by
  unfold atom
  split <;> norm_num

theorem pp_comm (i j : I) : pp i j = pp j i := by
  funext k
  simp only [pp,up,zeroIndex,zero_add]
  exact add_comm _ _

def mult (i j : I) : ℝ := if i=j then 1 else 2

theorem at_pair (i j : I) : mult i j ≤ T (T e) (pp i j) := by
  rw [expansion]
  let r := fun k => ∑ l, atom (pp k l) (pp i j)
  have nn (k) : 0 ≤ r k := sum_nonneg (fun _ _ => atom_nonneg _ _)
  have ri : 1 ≤ r i := by
    simpa only [r,atom,if_true] using
      (single_le_sum (s := univ) (f := fun l => atom (pp i l) (pp i j))
        (fun _ _ => atom_nonneg _ _) (mem_univ j))
  by_cases h : i=j
  · rw [mult,if_pos h]
    exact ri.trans (single_le_sum (f := r) (fun k _ => nn k) (mem_univ i))
  · have rj : 1 ≤ r j := by
      have h' := single_le_sum (s := univ) (f := fun l => atom (pp j l) (pp i j))
        (fun _ _ => atom_nonneg _ _) (mem_univ i)
      have h'' : atom (pp j i) (pp i j) = 1 := by simp [atom,pp_comm i j]
      exact h'' ▸ h'
    rw [mult,if_neg h]
    calc
      (2:ℝ) = 1+1 := by norm_num
      _ ≤ r i+r j := add_le_add ri rj
      _ = ∑ k ∈ ({i,j}:Finset I), r k := by simp [h]
      _ ≤ ∑ k, r k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => nn k)

theorem pair_cost (i j : I) :
    wt (pp i j) * mult i j =
    8/(den 0 * den 2) + (if j=i then 16/(den 0 * den 2) else 0) := by
  unfold pp mult
  rw [wt_up, wt_up, deg_up,zeroDegree,zeroWeight]
  by_cases h : i=j
  · subst j
    norm_num [up,zeroIndex,den]
  · norm_num [up,zeroIndex,den,h,Ne.symm h]

theorem pair_cost_sum :
    ∑ i, ∑ j, wt (pp i j) * mult i j = u 0 * u 1 := by
  simp only [pair_cost,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,
    card_univ,I,Fintype.card_fin,nsmul_eq_mul]
  norm_num [u,den]

theorem pp_mem (i j : I) : pp i j ∈ out :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

theorem two_power : u 0 * u 1 ≤ mass (T (T e)) out := by
  let f := T (T e)
  have h (x : Index) : q f x = ∑ i, ∑ j,
      if x = pp i j then wt x * f x else 0 := by
    calc
      q f x = wt x * f x * (∑ i, ∑ j, atom (pp i j) x) := by
        rw [← expansion]
        simp only [q,f,sq,mul_assoc]
      _ = _ := by simp only [mul_sum,atom,mul_ite,mul_one,mul_zero]
  rw [← pair_cost_sum]
  have hs : mass f out = ∑ i, ∑ j, wt (pp i j) * f (pp i j) := by
    unfold mass
    simp only [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_ite_eq',if_pos (pp_mem i j)]
  rw [show mass (T (T e)) out = _ from hs]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (at_pair i j) (wt_pos _).le))

theorem scale_mass (f : Seq) (b : ℝ) (S : Cut) :
    mass (mulC b f) S = b^2 * mass f S := by
  unfold mass q mulC
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem T_scale (f : Seq) (b : ℝ) : T (mulC b f) = mulC b (T f) := by
  funext y
  simp only [T,mulC,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : 2 ≤ y i <;> simp [component,hi,mulC]

@[simp] theorem Tzero : T (fun _ => 0) = fun _ => 0 := by
  funext y
  simp [T,component]

@[simp] theorem mzero (S : Cut) : mass (fun _ => 0) S = 0 := by
  simp [mass,q]

abbrev ComplexSeq := Seq × Seq
def scale : ℝ := 28 / 41
def first (f : ComplexSeq) : ComplexSeq := (mulC scale (T f.1), mulC scale (T f.2))
def second (f : ComplexSeq) : ComplexSeq :=
  (mulC scale (T (T f.1)), mulC scale (T (T f.2)))
def row (f g : ComplexSeq) : ComplexSeq :=
  (fun x => (first f).1 x + (second g).1 x,fun x => (first f).2 x + (second g).2 x)
def E (f : ComplexSeq) (S : Cut) := cmass f.1 f.2 S

def column_contracts : Prop := ∀ f B, (∀ S, E f S ≤ B) →
    ∀ U V, E (first f) U + E (second f) V ≤ B

def row_contracts : Prop := ∀ f g B, (∀ U V, E f U + E g V ≤ B) →
    ∀ S, E (row f g) S ≤ B

theorem column_pass : column_contracts := by
  intro f B h U V
  have hB : 0 ≤ B := by simpa [E,cmass,mass] using h ∅
  have hc : scale^2 * C ≤ 1 := by norm_num [scale,C]
  have h' := complex_column f.1 f.2 B h U V
  simp only [E,first,second,cmass,scale_mass,← mul_add]
  refine (mul_le_mul_of_nonneg_left h' (sq_nonneg scale)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc hB).trans_eq (one_mul B)

def x₀ : ComplexSeq := (T e, fun _ => 0)
def y₀ : ComplexSeq := (mulC (u 0) e, fun _ => 0)
def budget : ℝ := u 0 + (u 0)^2

theorem inputs (U V : Cut) : E x₀ U + E y₀ V ≤ budget := by
  simp only [E,cmass,x₀,y₀,mzero,add_zero,scale_mass]
  exact add_le_add (p_bound U)
    ((mul_le_mul_of_nonneg_left (e_bound V) (sq_nonneg (u 0))).trans_eq (mul_one _))

theorem row_failure : budget < E (row x₀ y₀) out := by
  have hi : row x₀ y₀ = (mulC (scale*(1+u 0)) (T (T e)), fun _ => 0) := by
    apply Prod.ext
    · funext z
      simp only [row, first, second, x₀, y₀, T_scale]
      simp only [mulC]
      ring
    · funext z
      simp [row, first, second, x₀, y₀, mulC]
  rw [hi]
  simp only [E,cmass,scale_mass,mzero,add_zero]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left two_power (sq_nonneg _))
  norm_num [budget,scale,u,den]

theorem counterexample : column_contracts ∧ ¬row_contracts :=
  ⟨column_pass, fun h => (not_lt_of_ge (h x₀ y₀ budget inputs out)) row_failure⟩

#print axioms Hartz.expansion
#print axioms Hartz.two_power
#print axioms Hartz.column_pass
#print axioms Hartz.inputs
#print axioms Hartz.row_failure
#print axioms Hartz.counterexample
end Hartz
