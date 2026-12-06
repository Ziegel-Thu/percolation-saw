import RepairCombingCutStarTwoConnected

open Set Schoenflies
open scoped Graph

namespace Graph
variable {α β : Type*} {G : Graph α β} {x y : α} {L : List β}
private theorem walkVertices_cons_eq {e : β} {w : α} (hl : G.IsLink e x w) :
    G.walkVertices x (e::L) = insert x (G.walkVertices w L) := by
  ext p
  exact ⟨Graph.mem_walkVertices_cons hl,fun hp =>
    hp.elim (fun eq => eq.symm ▸ Graph.mem_walkVertices_self)
      (Graph.mem_walkVertices_cons_of_mem hl)⟩

theorem IsPath.finite_walkVertices (h : G.IsPath x L y) : (G.walkVertices x L).Finite := by
  induction h with
  | nil h => simp [walkVertices,coveredVertices]
  | cons hl _ _ ih => rw [walkVertices_cons_eq hl]; exact ih.insert _

theorem IsPath.ncard_walkVertices (h : G.IsPath x L y) :
    (G.walkVertices x L).ncard = L.length + 1 := by
  induction h with
  | nil h => simp [walkVertices,coveredVertices]
  | cons hl hp fresh ih =>
    rw [walkVertices_cons_eq hl,Set.ncard_insert_of_notMem fresh hp.finite_walkVertices,ih,
      List.length_cons]

end Graph

namespace Q23.Repair
local notation "E" => Schoenflies.Plane
variable {β : Type*} {G : Graph E β} {a : β → ℝ → E} {z : E}
variable {e : β} {x y : E} {L : List β}

theorem face_vertices_eq_path_vertices (drawn : Graph.IsDrawing G a)
    (C : Graph.IsFaceCycle G a z e x y L) :
    {v : E | v ∈ V(G) ∧ v ∈ frontier (Graph.face G a z)} = G.walkVertices x L := by
  ext p
  rw [C.frontier_eq]
  constructor
  · rintro ⟨hp,hp'⟩
    obtain ⟨f,hf,ha⟩ := Graph.mem_edgesCover_iff.mp hp'
    rcases List.mem_cons.mp hf with rfl|hf
    · rcases drawn.vertex_mem_edgeArc C.isCycle.isLink hp ha with rfl|rfl
      · exact Graph.mem_walkVertices_self
      · exact C.isCycle.isPath.target_mem_walkVertices
    · obtain ⟨u,v,hl⟩ := G.exists_isLink_of_mem_edgeSet (C.isCycle.isPath.edge_mem hf)
      have inc : G.Inc f p := by
        rcases drawn.vertex_mem_edgeArc hl hp ha with rfl|rfl
        · exact hl.inc_left
        · exact hl.inc_right
      exact Graph.mem_walkVertices_of_mem_covered ⟨f,hf,inc⟩
  · intro hp
    refine ⟨Graph.walkVertices_subset_vertexSet C.isCycle.isLink.left_mem hp,?_⟩
    rcases Graph.mem_walkVertices_iff.mp hp with rfl|⟨f,hf,hi⟩
    · exact Graph.mem_edgesCover List.mem_cons_self
        (drawn.inc_mem_edgeArc C.isCycle.isLink.inc_left)
    · exact Graph.mem_edgesCover (List.mem_cons_of_mem _ hf) (drawn.inc_mem_edgeArc hi)

theorem face_incidence_card_of_cycle (drawn : Graph.IsDrawing G a)
    (C : Graph.IsFaceCycle G a z e x y L) :
    Nat.card (FaceIncidenceVertex G a z) = (e::L).length := by
  rw [show Nat.card (FaceIncidenceVertex G a z) =
    Nat.card {v : E | v ∈ V(G) ∧ v ∈ frontier (Graph.face G a z)} from rfl,
    Nat.card_coe_set_eq,face_vertices_eq_path_vertices drawn C,C.isCycle.isPath.ncard_walkVertices,
    List.length_cons]

theorem face_incidence_two_tips (drawn : Graph.IsDrawing G a)
    (C : Graph.IsFaceCycle G a z e x y L) (hne : x ≠ y) :
    ∃ i j : FaceIncidenceVertex G a z, i.val ≠ j.val := by
  have hx : x ∈ {v : E | v ∈ V(G) ∧ v ∈ frontier (Graph.face G a z)} :=
    (face_vertices_eq_path_vertices drawn C).symm ▸ Graph.mem_walkVertices_self
  have hy : y ∈ {v : E | v ∈ V(G) ∧ v ∈ frontier (Graph.face G a z)} :=
    (face_vertices_eq_path_vertices drawn C).symm ▸ C.isCycle.isPath.target_mem_walkVertices
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,hne⟩

end Q23.Repair
#print axioms Q23.Repair.face_vertices_eq_path_vertices
#print axioms Q23.Repair.face_incidence_card_of_cycle
#print axioms Q23.Repair.face_incidence_two_tips
