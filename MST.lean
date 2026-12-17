import TreeBridge
import Octahedron

namespace ManhattanMST
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Every nonempty finite set of distinct points has an ordinary Manhattan MST
with maximum degree at most 13. The number of vertices is arbitrary. -/
theorem mst_upper {n : ℕ} [Nonempty (Fin n)] (P : Fin n → Vec) (hP : Function.Injective P) :
    ∃ G : SimpleGraph (Fin n), IsMST P G ∧ ∀ v, G.degree v ≤ 13 := by
  classical
  obtain ⟨Q,hQ,horder,htie⟩ := generic_distances P hP
  obtain ⟨E,he,hmin,hminQ⟩ := best_connected P Q
  have opt : IsMST P (graph E) := by
    refine ⟨best_is_tree hP he hmin,?_⟩
    intro H ht
    rw [edges_graph he.1]
    exact hmin H.edgeFinset ⟨valid_graph_edges _,by simpa using ht.connected⟩
  refine ⟨graph E,opt,?_⟩
  intro v
  let S := (graph E).neighborFinset v
  let eqv := S.equivFin
  let a : Fin S.card → Fin n := fun i => (eqv.symm i : Fin n)
  have mem (i : Fin S.card) : (graph E).Adj v (a i) :=
    (SimpleGraph.mem_neighborFinset _ _ _).1 (eqv.symm i).2
  have inj : Function.Injective a := fun i j h => eqv.symm.injective (Subtype.ext h)
  have hsep (u w : Fin n) (hu : (graph E).Adj v u) (hw : (graph E).Adj v w) (hn : u ≠ w) :
      dist (Q u) (Q v) < dist (Q u) (Q w) := by
    have hv : v ≠ u := hu.ne
    have hh : s(v,u) ≠ s(u,w) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with h | h
      · exact hv h.1
      · exact hw.ne h.1
    have hnot := reject_swap hP he hmin hminQ horder hu hw hn
    have hneq := htie s(v,u) s(u,w) hv hn hh
    rw [edgeLen_mk,edgeLen_mk,dist_symm (Q v) (Q u)] at hnot hneq
    exact lt_of_le_of_ne (le_of_not_gt hnot) hneq
  have ans := packing_upper (fun i => normalize (sub (Q (a i)) (Q v))) (by
      intro i
      exact unit_normalize (dist_positive (fun h => (mem i).ne.symm (hQ h)))) (by
      intro i j hij
      have h := fun h => hij (inj h)
      apply normalize_sep (fun hx => (mem i).ne.symm (hQ hx))
        (fun hy => (mem j).ne.symm (hQ hy))
      · exact hsep _ _ (mem i) (mem j) h
      · rw [dist_symm (Q (a i)) (Q (a j))]
        exact hsep _ _ (mem j) (mem i) (Ne.symm h))
  exact ans

end
end ManhattanMST
