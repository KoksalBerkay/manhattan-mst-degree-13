import Metric
import Mathlib.Data.Sym.Sym2

namespace ManhattanMST
open Finset
open scoped BigOperators
noncomputable section

/-- A property holding for all sufficiently small positive real numbers. -/
private def Small (p : ℝ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → p t

private lemma Small.of_all {p : ℝ → Prop} (h : ∀ t, p t) : Small p :=
  ⟨1,zero_lt_one,fun t _ _ => h t⟩

private lemma Small.imp {p q : ℝ → Prop} (h : Small p) (F : ∀ t, p t → q t) :
    Small q := by
  obtain ⟨ε,hε,H⟩ := h
  exact ⟨ε,hε,fun t ht hb => F t (H t ht hb)⟩

private lemma Small.and {p q : ℝ → Prop} (h : Small p) (h' : Small q) :
    Small (fun t => p t ∧ q t) := by
  obtain ⟨ε,hε,H⟩ := h
  obtain ⟨η,hη,J⟩ := h'
  refine ⟨min ε η,lt_min hε hη,?_⟩
  intro t ht hb
  exact ⟨H t ht (lt_of_lt_of_le hb (min_le_left _ _)),
    J t ht (lt_of_lt_of_le hb (min_le_right _ _))⟩

private lemma Small.on {α : Type*} (S : Finset α) (p : α → ℝ → Prop)
    (h : ∀ a ∈ S, Small (p a)) : Small (fun t => ∀ a ∈ S, p a t) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Small.of_all (by simp)
  | @insert a S ha ih =>
    have hA := h a (mem_insert_self _ _)
    have hS := ih (fun x hx => h x (mem_insert_of_mem hx))
    apply (hA.and hS).imp
    intro t ht x hx
    rcases mem_insert.mp hx with ht' | ht'
    · subst x
      exact ht.1
    · exact ht.2 x ht'

private lemma Small.finite {α : Type*} [Fintype α] (p : α → ℝ → Prop)
    (h : ∀ a, Small (p a)) : Small (fun t => ∀ a, p a t) :=
  (Small.on univ p (fun a _ => h a)).imp (fun _ ht a => ht a (mem_univ _))

private lemma Small.lt_affine {a b : ℝ} (h : a < b) (r s : ℝ) :
    Small (fun t => a+t*r < b+t*s) := by
  let δ := b-a
  let M := 1 + |r-s|
  have hδ : 0 < δ := sub_pos.mpr h
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨δ/M,div_pos hδ hM,?_⟩
  intro t ht htb
  have h1 := (lt_div_iff₀ hM).1 htb
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (r-s)) ht.le
  dsimp [δ,M] at h1
  nlinarith only [h1,h2,ht]

private def rate {n : ℕ} (i : Fin n) : ℝ := 2^i.val

private lemma pow_two_strict : StrictMono (fun j : ℕ => (2:ℝ)^j) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 0 < (2:ℝ)^i := by positivity
  rw [pow_succ]
  linarith

private lemma pow_two_mono : Monotone (fun j : ℕ => (2:ℝ)^j) :=
  pow_two_strict.monotone

private lemma gap_grows {i j a b : ℕ} (_hij : i<j) (hab : a<b) (hjb : j<b) :
    (2:ℝ)^j-2^i < (2:ℝ)^b-2^a := by
  have hp : 0 < (2:ℝ)^i := by positivity
  have h₁ : (2:ℝ)^j*2 ≤ (2:ℝ)^b := by
    rw [← pow_succ]
    exact pow_two_mono (by omega : j+1 ≤ b)
  have h₂ : (2:ℝ)^a*2 ≤ (2:ℝ)^b := by
    rw [← pow_succ]
    exact pow_two_mono (by omega : a+1 ≤ b)
  linarith

private lemma unique_gap {i j a b : ℕ} (hij : i<j) (hab : a<b)
    (h : (2:ℝ)^j-2^i = (2:ℝ)^b-2^a) : i=a ∧ j=b := by
  have hJB : j=b := by
    rcases lt_trichotomy j b with hlt | he | hgt
    · exact ((gap_grows hij hab hlt).ne h).elim
    · exact he
    · exact ((gap_grows hab hij hgt).ne h.symm).elim
  subst b
  exact ⟨pow_two_strict.injective (by linarith),rfl⟩

def edgeLen {n : ℕ} (P : Fin n → Vec) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => dist (P i) (P j),fun i j => dist_symm (P i) (P j)⟩

@[simp] theorem edgeLen_mk {n : ℕ} (P : Fin n → Vec) (i j : Fin n) :
    edgeLen P s(i,j) = dist (P i) (P j) := rfl

private lemma rep_ord {n : ℕ} {e : Sym2 (Fin n)} (h : ¬ e.IsDiag) :
    ∃ i j : Fin n, i<j ∧ e=s(i,j) := by
  induction e using Sym2.ind with
  | _ i j =>
    have hn : i ≠ j := h
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact ⟨i,j,hl,rfl⟩
    · exact ⟨j,i,hg,Sym2.eq_swap⟩

private def move {n : ℕ} (P : Fin n → Vec) (t : ℝ) (i : Fin n) (k : Coord) : ℝ :=
  if k=0 then P i k+t*rate i else P i k

private def slope {n : ℕ} (P : Fin n → Vec) (i j : Fin n) : ℝ :=
  if 0 < P i 0-P j 0 then rate i-rate j else rate j-rate i

private lemma slope_abs {n : ℕ} {P : Fin n → Vec} {i j : Fin n} (hij : i<j) :
    |slope P i j| = rate j-rate i := by
  have hp : rate i < rate j := pow_two_strict (show i.val<j.val from hij)
  unfold slope
  split_ifs
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]

private lemma slope_separates {n : ℕ} (P : Fin n → Vec) {i j a b : Fin n}
    (hij : i<j) (hab : a<b) (hne : s(i,j) ≠ s(a,b)) :
    slope P i j ≠ slope P a b := by
  intro heq
  have h := congrArg abs heq
  rw [slope_abs hij,slope_abs hab] at h
  have H := unique_gap (show i.val<j.val from hij) (show a.val<b.val from hab) h
  exact hne (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext H.1,Fin.ext H.2⟩))

private lemma linear_edge {n : ℕ} (P : Fin n → Vec) {i j : Fin n} (hij : i<j) :
    Small (fun t => edgeLen (move P t) s(i,j) = edgeLen P s(i,j)+t*slope P i j) := by
  have hp : rate i < rate j := pow_two_strict (show i.val<j.val from hij)
  have hzero : Small (fun t =>
    |P i 0+t*rate i-(P j 0+t*rate j)| = |P i 0-P j 0|+t*slope P i j) := by
    by_cases hs : 0 < P i 0-P j 0
    · have ha := Small.lt_affine hs 0 (rate i-rate j)
      apply ha.imp
      intro t ht
      simp only [mul_zero,add_zero] at ht
      have hpos : 0 ≤ P i 0+t*rate i-(P j 0+t*rate j) := by linarith
      rw [abs_of_nonneg hpos,abs_of_nonneg hs.le,slope,ite_eq_left hs]
      ring
    · refine ⟨1,zero_lt_one,?_⟩
      intro t ht _
      have hj : P i 0+t*rate i-(P j 0+t*rate j) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left hp.le ht.le
        linarith
      rw [abs_of_nonpos hj,abs_of_nonpos (le_of_not_gt hs),slope,ite_eq_right hs]
      ring
  apply hzero.imp
  intro t ht
  simp only [edgeLen_mk,dist,norm,sub,Fin.sum_univ_three]
  change |move P t i 0-move P t j 0| + |move P t i 1-move P t j 1| +
      |move P t i 2-move P t j 2| =
    |P i 0-P j 0|+|P i 1-P j 1|+|P i 2-P j 2|+t*slope P i j
  have h1 : (1:Coord) ≠ 0 := by decide
  have h2 : (2:Coord) ≠ 0 := by decide
  simp only [move,ite_true,ite_eq_right h1,ite_eq_right h2]
  rw [ht]
  ring

/-- Make all unordered pair lengths distinct, preserving every original strict
comparison. Moving only coordinate 0 suffices. -/
theorem generic_distances {n : ℕ} (P : Fin n → Vec) (hP : Function.Injective P) :
    ∃ Q : Fin n → Vec, Function.Injective Q ∧
      (∀ (e f : Sym2 (Fin n)), ¬ e.IsDiag → ¬ f.IsDiag →
        edgeLen P e < edgeLen P f → edgeLen Q e < edgeLen Q f) ∧
      (∀ (e f : Sym2 (Fin n)), ¬ e.IsDiag → ¬ f.IsDiag →
        e ≠ f → edgeLen Q e ≠ edgeLen Q f) := by
  classical
  let pair := Fin n × Fin n
  have hL := Small.finite (α:=pair) (fun ij t => ij.1<ij.2 →
      edgeLen (move P t) s(ij.1,ij.2) = edgeLen P s(ij.1,ij.2) + t*slope P ij.1 ij.2) (by
    intro ij
    by_cases hs : ij.1<ij.2
    · exact (linear_edge P hs).imp (fun _ hx _ => hx)
    · exact Small.of_all (fun _ h => (hs h).elim))
  have hC := Small.finite (α:=pair × pair) (fun ijab t =>
      edgeLen P s(ijab.1.1,ijab.1.2) < edgeLen P s(ijab.2.1,ijab.2.2) →
      edgeLen P s(ijab.1.1,ijab.1.2) + t*slope P ijab.1.1 ijab.1.2 <
      edgeLen P s(ijab.2.1,ijab.2.2) + t*slope P ijab.2.1 ijab.2.2) (by
    intro ijab
    by_cases hs : edgeLen P s(ijab.1.1,ijab.1.2) < edgeLen P s(ijab.2.1,ijab.2.2)
    · exact (Small.lt_affine hs _ _).imp (fun _ hx _ => hx)
    · exact Small.of_all (fun _ h => (hs h).elim))
  have hNZ := Small.finite (α:=pair) (fun ij t => ij.1<ij.2 →
      0 < edgeLen P s(ij.1,ij.2) + t*slope P ij.1 ij.2) (by
    intro ij
    by_cases hs : ij.1<ij.2
    · have ha : 0 < edgeLen P s(ij.1,ij.2) :=
        dist_positive (fun h => hs.ne (hP h))
      apply (Small.lt_affine ha 0 (slope P ij.1 ij.2)).imp
      intro t ht _
      simpa only [mul_zero,add_zero] using ht
    · exact Small.of_all (fun _ h => (hs h).elim))
  obtain ⟨ε,hε,H⟩ := hL.and (hC.and hNZ)
  let t := ε/2
  have ht : 0<t := by dsimp [t]; linarith
  have hb : t<ε := by dsimp [t]; linarith
  obtain ⟨hlin,hcomp,hpos⟩ := H t ht hb
  let Q := move P t
  have hpositive (e : Sym2 (Fin n)) (he : ¬e.IsDiag) : 0 < edgeLen Q e := by
    obtain ⟨i,j,hij,rfl⟩ := rep_ord he
    rw [hlin (i,j) hij]
    exact hpos (i,j) hij
  have order (e f : Sym2 (Fin n)) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
      (hc : edgeLen P e < edgeLen P f) : edgeLen Q e < edgeLen Q f := by
    obtain ⟨i,j,hij,rfl⟩ := rep_ord he
    obtain ⟨a,b,hab,rfl⟩ := rep_ord hf
    rw [hlin (i,j) hij,hlin (a,b) hab]
    exact hcomp ((i,j),(a,b)) hc
  refine ⟨Q,?_,order,?_⟩
  · intro i j he
    by_contra hn
    have hp := hpositive s(i,j) hn
    simp [he,dist_self] at hp
  · intro e f he hf hne
    rcases lt_trichotomy (edgeLen P e) (edgeLen P f) with hlt | heq | hgt
    · exact (order e f he hf hlt).ne
    · obtain ⟨i,j,hij,rfl⟩ := rep_ord he
      obtain ⟨a,b,hab,rfl⟩ := rep_ord hf
      rw [hlin (i,j) hij,hlin (a,b) hab,heq]
      intro h
      have hdiff : t*slope P i j=t*slope P a b := by linarith
      exact slope_separates P hij hab hne (mul_left_cancel₀ (ne_of_gt ht) hdiff)
    · exact (order f e hf he hgt).ne'

end
end ManhattanMST
