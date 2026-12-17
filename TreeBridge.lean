import Perturb
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace ManhattanMST
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

def graph {n : ℕ} (E : Edges n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

def valid {n : ℕ} (E : Edges n) : Prop := ∀ e ∈ E, ¬e.IsDiag

def good {n : ℕ} (E : Edges n) : Prop := valid E ∧ (graph E).Connected

def cost {n : ℕ} (P : Fin n → Vec) (E : Edges n) : ℝ := E.sum (edgeLen P)

/-- The ordinary minimum-cost spanning tree of a complete metric graph. -/
def IsMST {n : ℕ} (P : Fin n → Vec) (G : SimpleGraph (Fin n)) : Prop :=
  G.IsTree ∧ ∀ H : SimpleGraph (Fin n), H.IsTree →
    cost P G.edgeFinset ≤ cost P H.edgeFinset

@[simp] lemma graph_adj {n : ℕ} (E : Edges n) (i j : Fin n) :
    (graph E).Adj i j ↔ s(i,j) ∈ E ∧ i ≠ j := Iff.rfl

lemma valid_graph_edges {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] : valid G.edgeFinset :=
  fun _ => G.not_isDiag_of_mem_edgeFinset

@[simp] lemma graph_edges {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    graph G.edgeFinset = G := by simp [graph]

lemma edges_graph {n : ℕ} {E : Edges n} [Fintype (graph E).edgeSet] (h : valid E) :
    (graph E).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset,graph,SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨fun t => t.1, fun t => ⟨t,h e t⟩⟩

private lemma positive_edge {n : ℕ} {P : Fin n → Vec} (hP : Function.Injective P)
    {e : Sym2 (Fin n)} (he : ¬e.IsDiag) : 0 < edgeLen P e := by
  induction e using Sym2.ind with
  | _ i j => exact dist_positive (fun h => he (hP h))

private lemma cost_lt_subset {n : ℕ} {P : Fin n → Vec} (hP : Function.Injective P)
    {E F : Edges n} (hv : valid F) (hs : E ⊂ F) : cost P E < cost P F := by
  obtain ⟨e,he,hn⟩ := Finset.exists_of_ssubset hs
  exact Finset.sum_lt_sum_of_subset hs.subset he hn (positive_edge hP (hv e he))
    (fun j hj _ => (positive_edge hP (hv j hj)).le)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma best_connected {n : ℕ} [Nonempty (Fin n)] (P Q : Fin n → Vec) :
    ∃ E : Edges n, good E ∧ (∀ F : Edges n, good F → cost P E ≤ cost P F) ∧
      (∀ F : Edges n, good F → cost P F = cost P E → cost Q E ≤ cost Q F) := by
  classical
  let S : Finset (Edges n) := (univ : Finset (Sym2 (Fin n))).powerset.filter good
  have hmem (E : Edges n) : E ∈ S ↔ good E := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  have htop : (⊤ : SimpleGraph (Fin n)).Connected := ⟨SimpleGraph.preconnected_top⟩
  have hS : S.Nonempty := ⟨(⊤ : SimpleGraph (Fin n)).edgeFinset,
    (hmem _).2 ⟨valid_graph_edges _,by simpa only [graph_edges] using htop⟩⟩
  obtain ⟨E₀,hE₀,hmin⟩ := S.exists_min_image (cost P) hS
  let T := S.filter (fun E => cost P E = cost P E₀)
  have hT : T.Nonempty := ⟨E₀,mem_filter.mpr ⟨hE₀,rfl⟩⟩
  obtain ⟨E,hE,hminQ⟩ := T.exists_min_image (cost Q) hT
  have oe := mem_filter.mp hE
  refine ⟨E,(hmem _).1 oe.1,?_,?_⟩
  · intro F hF
    rw [oe.2]
    exact hmin _ ((hmem _).2 hF)
  · intro F hF hEq
    exact hminQ _ (mem_filter.mpr ⟨(hmem _).2 hF,hEq.trans oe.2⟩)

lemma best_is_tree {n : ℕ} {P : Fin n → Vec} (hP : Function.Injective P)
    {E : Edges n} (he : good E)
    (hmin : ∀ F : Edges n, good F → cost P E ≤ cost P F) :
    (graph E).IsTree := by
  apply SimpleGraph.isTree_of_minimal_connected
  rw [minimal_iff]
  refine ⟨he.2,?_⟩
  intro H hH hle
  by_contra hne
  have hlt : H < graph E := lt_of_le_of_ne hle (Ne.symm hne)
  have hs := SimpleGraph.edgeFinset_strict_mono hlt
  rw [edges_graph he.1] at hs
  have hw := cost_lt_subset hP he.1 hs
  exact (not_le_of_gt hw) (hmin H.edgeFinset ⟨valid_graph_edges _,by simpa using hH⟩)

private lemma swap_good {n : ℕ} {E : Edges n} (he : good E) {v u w : Fin n}
    (hu : (graph E).Adj v u) (hw : (graph E).Adj v w) (hn : u ≠ w) :
    good (insert s(u,w) (E.erase s(v,u))) := by
  let F := insert s(u,w) (E.erase s(v,u))
  have hV : valid F := by
    intro e h
    rcases mem_insert.mp h with rfl | hb
    · exact hn
    · exact he.1 _ (mem_of_mem_erase hb)
  have ov := (graph_adj E v u).mp hu
  have ow := (graph_adj E v w).mp hw
  have hs : s(v,w) ≠ s(v,u) := fun h => hn.symm (Sym2.congr_right.mp h)
  have huw : (graph F).Adj u w := (graph_adj _ _ _).mpr ⟨mem_insert_self _ _,hn⟩
  have hvw : (graph F).Adj v w :=
    (graph_adj _ _ _).mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hs,ow.1⟩),ow.2⟩
  have hvu : (graph F).Reachable v u := hvw.reachable.trans huw.symm.reachable
  have map (a b : Fin n) (ha : (graph E).Adj a b) : (graph F).Reachable a b := by
    have oh := (graph_adj _ _ _).mp ha
    by_cases hh : s(a,b)=s(v,u)
    · rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hvu
      · exact hvu.symm
    · exact ((graph_adj _ _ _).mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hh,oh.1⟩),oh.2⟩).reachable
  have hpc : (graph F).Preconnected := by
    intro a b
    obtain ⟨z⟩ := he.2 a b
    induction z with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons hh _ ih => exact (map _ _ hh).trans ih
  let _ : Nonempty (Fin n) := he.2.nonempty
  exact ⟨hV,⟨hpc⟩⟩

lemma reject_swap {n : ℕ} {P Q : Fin n → Vec} (hP : Function.Injective P)
    {E : Edges n} (he : good E)
    (hmin : ∀ F : Edges n, good F → cost P E ≤ cost P F)
    (hminQ : ∀ F : Edges n, good F → cost P F = cost P E → cost Q E ≤ cost Q F)
    (order : ∀ (e f : Sym2 (Fin n)), ¬ e.IsDiag → ¬ f.IsDiag →
      edgeLen P e < edgeLen P f → edgeLen Q e < edgeLen Q f)
    {v u w : Fin n} (hu : (graph E).Adj v u) (hw : (graph E).Adj v w) (hn : u ≠ w) :
    ¬ edgeLen Q s(u,w) < edgeLen Q s(v,u) := by
  intro hbad
  let F := insert s(u,w) (E.erase s(v,u))
  have hF : good F := swap_good he hu hw hn
  have hov := (graph_adj E v u).mp hu
  have horig : edgeLen P s(u,w) ≤ edgeLen P s(v,u) := by
    by_contra! hx
    exact lt_asymm hbad (order s(v,u) s(u,w) hov.2 hn hx)
  have hPRest : edgeLen P s(v,u)+cost P (E.erase s(v,u))=cost P E :=
    E.add_sum_erase (edgeLen P) hov.1
  have hQRest : edgeLen Q s(v,u)+cost Q (E.erase s(v,u))=cost Q E :=
    E.add_sum_erase (edgeLen Q) hov.1
  by_cases hs : s(u,w) ∈ E.erase s(v,u)
  · have hf : F = E.erase s(v,u) := insert_eq_of_mem hs
    have hp : 0 < edgeLen P s(v,u) := positive_edge hP hov.2
    have hle := hmin F hF
    rw [hf] at hle
    linarith
  · have weight (R : Fin n → Vec) :
        cost R F=edgeLen R s(u,w)+cost R (E.erase s(v,u)) :=
      Finset.sum_insert hs
    have hle := hmin F hF
    have heq : cost P F=cost P E := by
      rw [weight] at hle ⊢
      linarith
    have hleQ := hminQ F hF heq
    rw [weight] at hleQ
    linarith

def normalize (x : Vec) : Vec := scale (norm x)⁻¹ x

lemma unit_normalize {x : Vec} (h : 0 < norm x) :
    norm (normalize x) = 1 := by
  rw [normalize,norm_scale,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

private lemma sub_norm {a b : ℝ} {x y : Vec} (hx : norm x = 1) (hab : b ≤ a) :
    dist (scale a x) (scale b y) ≤ (a-b) + |b| * dist x y := by
  have h := dist_tri (scale a x) (scale b x) (scale b y)
  have h₁ : sub (scale a x) (scale b x) = scale (a-b) x := by
    funext i
    simp only [scale,sub]
    ring
  have h₂ : sub (scale b x) (scale b y) = scale b (sub x y) := by
    funext i
    simp only [scale,sub]
    ring
  simpa only [dist,h₁,h₂,norm_scale,hx,mul_one,abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma delta_sub (x y z : Vec) : sub (sub x z) (sub y z) = sub x y := by
  funext i
  simp only [sub]
  ring

private lemma unnormalize {x : Vec} (h : norm x ≠ 0) :
    scale (norm x) (normalize x) = x := by
  funext i
  change norm x*((norm x)⁻¹*x i)=x i
  rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]

private lemma normalize_sep_ge {x y z : Vec} (hx : x ≠ z) (hy : y ≠ z)
    (ha : dist y z ≤ dist x z) (hb : dist x z < dist x y) :
    1 < dist (normalize (sub x z)) (normalize (sub y z)) := by
  let X := sub x z
  let Y := sub y z
  have hp : 0 < norm X := dist_positive hx
  have hq : 0 < norm Y := dist_positive hy
  have h := sub_norm (x:=normalize X) (y:=normalize Y) (unit_normalize hp)
    (show norm Y ≤ norm X from ha)
  rw [unnormalize hp.ne',unnormalize hq.ne',abs_of_pos hq] at h
  have hr : dist X Y = dist x y := by change norm (sub (sub x z) (sub y z)) = _; rw [delta_sub,dist]
  rw [hr] at h
  change norm X < dist x y at hb
  by_contra! hno
  have hbound := mul_le_mul_of_nonneg_left hno hq.le
  rw [mul_one] at hbound
  linarith

lemma normalize_sep {x y z : Vec} (hx : x ≠ z) (hy : y ≠ z)
    (h₁ : dist x z < dist x y) (h₂ : dist y z < dist x y) :
    1 < dist (normalize (sub x z)) (normalize (sub y z)) := by
  rcases le_total (dist y z) (dist x z) with h | h
  · exact normalize_sep_ge hx hy h h₁
  · rw [dist_symm (normalize (sub x z))]
    exact normalize_sep_ge hy hx h (by rwa [dist_symm y x])


end
end ManhattanMST
