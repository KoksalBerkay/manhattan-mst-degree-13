import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Manhattan metric on three-dimensional real vectors -/
namespace ManhattanMST

open Finset
open scoped BigOperators
noncomputable section

abbrev Coord := Fin 3
abbrev Vec := Coord → ℝ
abbrev Vertex := Fin 8
abbrev EId := Fin 12

def norm (v : Vec) : ℝ := ∑ i, |v i|
def sub (x y : Vec) : Vec := fun i => x i-y i
def scale (t : ℝ) (x : Vec) : Vec := fun i => t*x i
def dist (x y : Vec) : ℝ := norm (sub x y)

lemma norm_nonneg (v : Vec) : 0 ≤ norm v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma dist_nonneg (x y : Vec) : 0 ≤ dist x y := norm_nonneg _

lemma norm_scale (t : ℝ) (x : Vec) : norm (scale t x) = |t| * norm x := by
  simp [norm,scale,abs_mul,Finset.mul_sum]

lemma dist_symm (x y : Vec) : dist x y = dist y x := by
  unfold dist norm sub
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

lemma dist_tri (x y z : Vec) : dist x z ≤ dist x y + dist y z := by
  unfold dist norm sub
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact abs_sub_le (x i) (y i) (z i)

lemma dist_positive {x y : Vec} (h : x ≠ y) : 0 < dist x y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! hno
    exact h (funext hno)
  unfold dist norm sub
  have ht : 0 < |x i-y i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  exact lt_of_lt_of_le ht
    (Finset.single_le_sum (f:=fun j => |x j-y j|) (fun _ _ => abs_nonneg _) (mem_univ i))

lemma dist_self (x : Vec) : dist x x = 0 := by simp [dist,norm,sub]


end
end ManhattanMST
