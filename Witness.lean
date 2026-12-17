import MST

namespace ManhattanMST
open Finset
open scoped BigOperators Classical
noncomputable section

private def zeroVec : Vec := fun _ => 0

private lemma dist_zero (x : Vec) : dist x zeroVec = norm x := by
  simp [dist,norm,sub,zeroVec]

/-- The fourteen points of Robins and Salowe's lower-bound instance. -/
def fourteen : Fin 14 → Vec := Fin.cases zeroVec shell

@[simp] private lemma fourteen_zero : fourteen 0 = zeroVec := rfl
@[simp] private lemma fourteen_succ (i : Fin 13) : fourteen i.succ = shell i := rfl

private lemma shell_ne_zero (i : Fin 13) : shell i ≠ zeroVec := by
  intro h
  have hh := shell_unit i
  rw [h] at hh
  norm_num [norm,zeroVec] at hh

theorem fourteen_injective : Function.Injective fourteen := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro _
      rfl
    · intro h
      exact (shell_ne_zero b (by simpa using h.symm)).elim
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro h
      exact (shell_ne_zero a (by simpa using h)).elim
    · intro h
      by_contra hn
      have hab : a ≠ b := fun hh => hn (congrArg Fin.succ hh)
      have hop := shell_separated hab
      have hs : shell a = shell b := by simpa using h
      rw [hs,dist_self] at hop
      norm_num at hop

def starEdges : Edges 14 := univ.image (fun i : Fin 13 => s((0:Fin 14),i.succ))

def starGraph : SimpleGraph (Fin 14) := graph starEdges

private lemma center_ne_leaf (i : Fin 13) : (0:Fin 14) ≠ i.succ :=
  Fin.succ_ne_zero i |>.symm

lemma star_valid : valid starEdges := by
  intro e h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact center_ne_leaf i

private lemma star_edge_injective : Function.Injective
    (fun i : Fin 13 => s((0:Fin 14),i.succ)) := by
  intro i j h
  have hs : i.succ = j.succ := Sym2.congr_right.mp h
  exact Fin.succ_inj.mp hs

private lemma star_edge_card : starEdges.card = 13 := by
  rw [starEdges,Finset.card_image_of_injective _ star_edge_injective]
  simp

private lemma star_adj (i : Fin 13) : starGraph.Adj 0 i.succ :=
  ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,center_ne_leaf i⟩

private lemma star_connected : starGraph.Connected := by
  have reach (v : Fin 14) : starGraph.Reachable 0 v := by
    refine Fin.cases ?_ (fun i => ?_) v
    · exact SimpleGraph.Reachable.rfl
    · exact (star_adj i).reachable
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

private lemma star_tree : starGraph.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨star_connected,?_⟩
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,starGraph,edges_graph star_valid,
      star_edge_card,Nat.card_eq_fintype_card,Fintype.card_fin]

private lemma star_len (i : Fin 13) : edgeLen fourteen s(0,i.succ) = 1 := by
  rw [edgeLen_mk,fourteen_zero,fourteen_succ,dist_symm,dist_zero,shell_unit]

private lemma star_cost : cost fourteen starGraph.edgeFinset = 13 := by
  rw [starGraph,edges_graph star_valid]
  calc
    cost fourteen starEdges = ∑ _e ∈ starEdges, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact star_len i
    _ = _ := by simp [star_edge_card]

private lemma leaf_pair_len {i j : Fin 13} (h : i ≠ j) :
    1 < edgeLen fourteen s(i.succ,j.succ) := by
  simpa only [edgeLen_mk,fourteen_succ] using shell_separated h

private lemma any_pair_len {e : Sym2 (Fin 14)} (h : ¬e.IsDiag) :
    1 ≤ edgeLen fourteen e := by
  induction e using Sym2.ind with
  | _ u v =>
    revert h
    refine Fin.cases ?_ (fun i => ?_) u
    · refine Fin.cases ?_ (fun j => ?_) v
      · exact fun hn => (hn rfl).elim
      · intro _
        rw [star_len]
    · refine Fin.cases ?_ (fun j => ?_) v
      · intro _
        rw [Sym2.eq_swap,star_len]
      · intro hn
        exact (leaf_pair_len (fun h => hn (congrArg Fin.succ h))).le

private lemma mst_no_leaf_pair {G : SimpleGraph (Fin 14)} (hG : IsMST fourteen G)
    (i j : Fin 13) : ¬G.Adj i.succ j.succ := by
  intro ha
  let e := s(i.succ,j.succ)
  have hCard := hG.1.card_edgeFinset
  have hCount : G.edgeFinset.card = 13 := by
    rw [Fintype.card_fin] at hCard
    omega
  have he : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr ha)
  have hx : 1 < edgeLen fourteen e := leaf_pair_len (fun h => ha.ne (congrArg Fin.succ h))
  have hRestCount : (G.edgeFinset.erase e).card = 12 := by
    rw [Finset.card_erase_of_mem he, hCount]
  have hRest : (12:ℝ) ≤ cost fourteen (G.edgeFinset.erase e) := by
    calc
      _ = ∑ _f ∈ G.edgeFinset.erase e, (1:ℝ) := by simp [hRestCount]
      _ ≤ _ := sum_le_sum (fun f hf => any_pair_len
        (G.not_isDiag_of_mem_edgeFinset (mem_of_mem_erase hf)))
  have hSplit := G.edgeFinset.add_sum_erase (edgeLen fourteen) he
  change edgeLen fourteen e + cost fourteen (G.edgeFinset.erase e) = cost fourteen G.edgeFinset at hSplit
  have hOpt := hG.2 starGraph star_tree
  rw [star_cost] at hOpt
  linarith

private lemma star_deg : starGraph.degree 0 = 13 := by
  classical
  have heq : starGraph.neighborFinset 0 = univ.image (fun i : Fin 13 => i.succ) := by
    ext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp
    · exact iff_of_true ((SimpleGraph.mem_neighborFinset _ _ _).mpr (star_adj i))
        (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree,heq,Finset.card_image_of_injective _ (Fin.succ_injective 13)]
  simp

theorem mst_eq_star {G : SimpleGraph (Fin 14)} (hG : IsMST fourteen G) :
    G = starGraph := by
  have hSub : G.edgeFinset ⊆ starEdges := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      refine Fin.cases ?_ (fun i => ?_) u
      · refine Fin.cases ?_ (fun j => ?_) v
        · intro he
          exact (G.not_isDiag_of_mem_edgeFinset he rfl).elim
        · intro _
          exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · refine Fin.cases ?_ (fun j => ?_) v
        · intro _
          rw [Sym2.eq_swap]
          exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
        · intro he
          exact (mst_no_leaf_pair hG i j ((SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp he))).elim
  have hC := hG.1.card_edgeFinset
  rw [Fintype.card_fin] at hC
  have hEq : G.edgeFinset = starEdges := Finset.eq_of_subset_of_card_le hSub (by rw [star_edge_card]; omega)
  have hp := congrArg graph hEq
  rw [graph_edges] at hp
  exact hp

theorem star_is_MST : IsMST fourteen starGraph := by
  refine ⟨star_tree,?_⟩
  intro G hG
  have hC := hG.card_edgeFinset
  rw [Fintype.card_fin] at hC
  have hcc : G.edgeFinset.card = 13 := by omega
  calc
    cost fourteen starGraph.edgeFinset = 13 := star_cost
    _ = ∑ _e ∈ G.edgeFinset, (1:ℝ) := by simp [hcc]
    _ ≤ cost fourteen G.edgeFinset := by
      exact sum_le_sum (fun e he => any_pair_len (G.not_isDiag_of_mem_edgeFinset he))

theorem all_mst_degree_thirteen {G : SimpleGraph (Fin 14)} (hG : IsMST fourteen G) :
    G.degree 0 = 13 := by
  rw [mst_eq_star hG]
  exact star_deg

/-- The sharp answer to the original Robins–Salowe question, including the
  arbitrary finite set and the quantifier over all MSTs in the lower example. -/
theorem manhattan_mst_exact :
    (∀ (n : ℕ) [Nonempty (Fin n)] (P : Fin n → Vec), Function.Injective P →
      ∃ G : SimpleGraph (Fin n), IsMST P G ∧ ∀ v, G.degree v ≤ 13) ∧
    (∃ P : Fin 14 → Vec, Function.Injective P ∧
      (∃ G : SimpleGraph (Fin 14), IsMST P G) ∧
      ∀ G : SimpleGraph (Fin 14), IsMST P G → ∃ v, 13 ≤ G.degree v) := by
  exact ⟨fun _ _ P => mst_upper P,
    ⟨fourteen,fourteen_injective,⟨starGraph,star_is_MST⟩,
      fun _ h => ⟨0,le_of_eq (all_mst_degree_thirteen h).symm⟩⟩⟩

#print axioms ManhattanMST.generic_distances
#print axioms ManhattanMST.mst_upper
#print axioms ManhattanMST.manhattan_mst_exact

end
end ManhattanMST
