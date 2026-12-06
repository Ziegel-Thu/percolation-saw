import RepairCombingCutPolygonalArcRoute
import RepairCombingCutAtomicDarts

open Set Schoenflies unitInterval
open scoped Graph

namespace Graph
variable {V L : Type*} {G : Graph V L} {u v x : V} {W : List L}

/-- At the starting point of a nonempty simple path, only its first
named edge is incident among all edges of the path. -/
theorem IsPath.exists_unique_head_incidence (p : G.IsPath u W v) (hne : u ≠ v) :
    ∃ e ∈ W, G.Inc e u ∧ ∀ f ∈ W, G.Inc f u → f = e := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons a b c e T hl t fresh =>
    refine ⟨e,List.mem_cons_self,hl.inc_left,?_⟩
    intro f hf inc
    rcases List.mem_cons.mp hf with rfl|hf
    · rfl
    · exact (fresh (mem_walkVertices_of_mem_covered (mem_coveredVertices hf inc))).elim

/-- Exactly two path edges meet a strict internal vertex, with their
original labels and with no assumptions on parallel edges of the graph. -/
theorem IsPath.exists_two_internal_incidences (p : G.IsPath u W v)
    (hx : x ∈ G.walkVertices u W) (hu : x ≠ u) (hv : x ≠ v) :
    ∃ e f : L, e ≠ f ∧ ∀ g : L, (g ∈ W ∧ G.Inc g x) ↔ g = e ∨ g = f := by
  obtain ⟨P,Q,rfl,hP,hQ,_⟩ := p.split hx
  obtain ⟨e,he,ei,eU⟩ := hP.reverse.exists_unique_head_incidence hu
  obtain ⟨f,hf,fi,fU⟩ := hQ.exists_unique_head_incidence hv
  have hep : e ∈ P := List.mem_reverse.mp he
  have ne : e ≠ f := by
    intro h
    have d := (List.nodup_append.mp p.nodup).2.2
    exact d e hep f hf h
  refine ⟨e,f,ne,?_⟩
  intro g
  constructor
  · intro h
    rcases List.mem_append.mp h.1 with hp|hq
    · exact Or.inl (eU g (List.mem_reverse.mpr hp) h.2)
    · exact Or.inr (fU g hq h.2)
  · rintro (rfl|rfl)
    · exact ⟨List.mem_append_left _ hep,ei⟩
    · exact ⟨List.mem_append_right _ hf,fi⟩
end Graph

namespace Q23.Repair
local notation "E" => Schoenflies.Plane

/-- The actual sequence of named atomic segments tracing a single old
arc. Storing a simple path is stronger than storing the drawn carrier or
an unconstrained ordered list of adjacent segments. -/
structure ExactAtomicArcRoute (A : Set E) (a b : E) where
  atoms : List Piece
  cuts : List E
  W : List Piece
  path : (overlayGraph atoms cuts).IsPath a W b
  drawn : Graph.IsDrawing (overlayGraph atoms cuts) segmentDrawing
  trace : cover W = A

theorem exact_atomic_arc_route_of_polygonal {A : Set E} {a b : E}
    (harc : IsArcBetween A a b) (polyA : IsPolygonal A) (ne : a ≠ b) :
    Nonempty (ExactAtomicArcRoute A a b) := by
  classical
  obtain ⟨vs,rfl⟩ := polyA
  let atoms := segsOf vs
  have cov : cover atoms = Schoenflies.poly vs := cover_segsOf_eq harc.left_mem harc.right_mem ne
  obtain ⟨pts₀,hEnds₀,hMeets₀⟩ := exists_cut_points atoms
  let pts := a :: b :: pts₀
  have hEnds : EndsAreCut atoms pts := fun P hP z hz => by simp [pts,hEnds₀ P hP z hz]
  have hMeets : MeetsAreCut atoms pts := by
    intro P hP Q hQ hPQ hne
    obtain ⟨u,v,huv,hu,hv⟩ := hMeets₀ P hP Q hQ hPQ hne
    exact ⟨u,v,huv,by simp [pts,hu],by simp [pts,hv]⟩
  have hnd : ∀ p ∈ atoms, p.Nondeg := segsOf_nondeg _
  have hd := overlayGraph_isDrawing atoms pts hnd hEnds hMeets
  obtain ⟨W,path⟩ := (overlayGraph_reaches hnd (cov.symm ▸ harc.isArc.isConnected.isPreconnected)
    hEnds hMeets (by simp [pts]) (by simp [pts])
    (cov.symm ▸ harc.left_mem) (cov.symm ▸ harc.right_mem)).exists_isPath
  have hW : W ≠ [] := fun h => ne ((h ▸ path.isWalk).eq_of_nil)
  have hsub : Graph.edgesCover segmentDrawing W ⊆ Schoenflies.poly vs := by
    rw [← cov, ← overlayGraph_pointSet atoms pts]
    exact Graph.edgesCover_subset_pointSet (fun e he => path.edge_mem he)
  have e := harc.eq_of_subset (hd.path_isArcBetween path hW) hsub
  have Eeq : cover W = Graph.edgesCover segmentDrawing W := by
    ext x
    simp [Graph.edgesCover,cover]
  exact ⟨⟨atoms,pts,W,path,hd,Eeq.trans e⟩⟩

namespace ExactAtomicArcRoute
variable {A : Set E} {a b : E} (R : ExactAtomicArcRoute A a b)

theorem piece_in_arc {P : Piece} (hP : P ∈ R.W) : P.seg ⊆ A :=
  fun _ hx => R.trace ▸ mem_cover hP hx

theorem of_open_piece_off_vertices {P : Piece} (hP : P ∈ R.W) {x : E}
    (hx : x ∈ openSegment ℝ P.1 P.2) :
    x ∉ (overlayGraph R.atoms R.cuts).vertexSet := by
  intro hv
  obtain ⟨u,v,hlink⟩ := (overlayGraph R.atoms R.cuts).exists_isLink_of_mem_edgeSet (R.path.edge_mem hP)
  have hx' : x ∈ Graph.edgeArc segmentDrawing P := by rw [edgeArc_segmentDrawing]; exact openSegment_subset_segment _ _ _ hx
  have h := R.drawn.vertex_mem_edgeArc hlink hv hx'
  have ne := R.drawn.ne_of_isLink hlink
  rcases (overlayGraph_isLink.mp hlink).2 with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2] at h ne
    rcases h with rfl|rfl
    · exact ne (left_mem_openSegment_iff.mp hx)
    · exact ne (right_mem_openSegment_iff.mp hx)
  · rw [h1,h2] at h ne
    rcases h with rfl|rfl
    · exact ne.symm (right_mem_openSegment_iff.mp hx)
    · exact ne.symm (left_mem_openSegment_iff.mp hx)

/-- The local route itself is already a clean atomic overlay. -/
theorem clean (R : ExactAtomicArcRoute A a b) : CleanAtomicOverlay R.W := by
  refine ⟨R.path.nodup,?_,?_⟩
  · intro p hp
    obtain ⟨u,v,link⟩ := (overlayGraph R.atoms R.cuts).exists_isLink_of_mem_edgeSet (R.path.edge_mem hp)
    have ne := R.drawn.ne_of_isLink link
    rcases (overlayGraph_isLink.mp link).2 with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact fun e => ne (h1.trans (e.trans h2.symm))
    · exact fun e => ne (h1.trans (e.symm.trans h2.symm))
  · intro P hP Q hQ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have mp : x ∈ Graph.edgeArc segmentDrawing P := by rw [edgeArc_segmentDrawing]; exact openSegment_subset_segment _ _ _ hx
    have mq : x ∈ Graph.edgeArc segmentDrawing Q := by rw [edgeArc_segmentDrawing]; exact hy
    exact R.of_open_piece_off_vertices hP hx
      (R.drawn.edge_inter (R.path.edge_mem hP) (R.path.edge_mem hQ) ne mp mq).1

end ExactAtomicArcRoute
end Q23.Repair
#print axioms Graph.IsPath.exists_two_internal_incidences
#print axioms Q23.Repair.exact_atomic_arc_route_of_polygonal
#print axioms Q23.Repair.ExactAtomicArcRoute.clean

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

theorem overlay_walk_atoms_chain {pieces : List Piece} {points : List E}
    {a b : E} {W : List Piece} (P : (overlayGraph pieces points).IsWalk a W b) :
    IsChainFrom W a b := by
  induction P with
  | nil h => exact isChainFrom_nil _
  | @cons u w v e W hl P ih =>
    have single : IsChainFrom [e] u w := by
      intro f
      rcases (overlayGraph_isLink.mp hl).2 with ⟨h1,h2⟩|⟨h1,h2⟩
      · simp [h1,h2]
      · simp [h1,h2,add_comm]
    exact single.append ih

theorem ExactAtomicArcRoute.chain {A : Set E} {a b : E} (R : ExactAtomicArcRoute A a b) :
    IsChainFrom R.W a b :=
  overlay_walk_atoms_chain R.path.isWalk

end Q23.Repair
#print axioms Q23.Repair.ExactAtomicArcRoute.chain
