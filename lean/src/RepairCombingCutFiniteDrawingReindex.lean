import RepairCombingCutFiniteCappedBand
import Schoenflies.Graph.Relabel

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace ArcGraphSystem
variable {B : Type*} {J : Graph E B} {a : B → ℝ → E}

theorem drawingLink (h : Graph.IsDrawing J a) (full : E(J) = univ) (e : B) :
    J.IsLink e (a e 0) (a e 1) :=
  (h.edge_param (by rw [full]; trivial)).2.2

noncomputable def ofFullDrawing (h : Graph.IsDrawing J a) (full : E(J) = univ) :
    ArcGraphSystem V(J) B where
  point := Subtype.val
  injective := Subtype.val_injective
  src e := ⟨a e 0,(drawingLink h full e).left_mem⟩
  dst e := ⟨a e 1,(drawingLink h full e).right_mem⟩
  curve := Graph.edgeArc a
  arc e := by
    have he : e ∈ E(J) := by rw [full]; trivial
    exact ⟨a e,(h.edge_param he).1,(h.edge_param he).2.1,rfl,rfl,rfl⟩
  only_vertices e v hx := (h.vertex_mem_edgeArc (drawingLink h full e) v.property hx).imp
    Subtype.ext Subtype.ext
  crossing := by
    intro e f ne x hx hy
    obtain ⟨hv,he,hf⟩ := h.edge_inter (drawingLink h full e).edge_mem
      (drawingLink h full f).edge_mem ne hx hy
    exact ⟨⟨x,hv⟩,rfl,(he.eq_or_eq_of_isLink (drawingLink h full e)).imp
      Subtype.ext Subtype.ext,(hf.eq_or_eq_of_isLink (drawingLink h full f)).imp
      Subtype.ext Subtype.ext⟩

theorem ofFullDrawing_link_iff (h : Graph.IsDrawing J a) (full : E(J) = univ)
    (e : B) (x y : E) : (ofFullDrawing h full).graph.IsLink e x y ↔ J.IsLink e x y := by
  change ((x = a e 0 ∧ y = a e 1) ∨ (x = a e 1 ∧ y = a e 0)) ↔ _
  exact ⟨fun h' => by
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact drawingLink h full e
    · exact (drawingLink h full e).symm,
    fun hl => hl.eq_and_eq_or_eq_and_eq (drawingLink h full e)⟩

end ArcGraphSystem

namespace ArcGraphSystem.FiniteModel
variable {V B : Type*} {S : ArcGraphSystem V B} (M : S.FiniteModel)

theorem planeVertex_eq (v : M.G.Vertex) : M.localDraw.planeVertex v = S.point (M.vertexLabel v) := by
  simp [LocalDrawing.planeVertex,M.vertexExact]

theorem planeGraph_relabel :
    M.localDraw.asPlaneGraph = S.graph.relabelEdges M.edgeLabel.symm M.edgeLabel.symm.injective.injOn := by
  apply Graph.ext
  · change range M.localDraw.planeVertex = range S.point
    ext p
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,(M.planeVertex_eq v).symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := M.vertexLabel.surjective v
      exact ⟨_,M.planeVertex_eq x⟩
  · intro f x y
    change (f ∈ M.localDraw.localEdges ∧
        ((x = M.localDraw.planeVertex (M.G.src f) ∧ y = M.localDraw.planeVertex (M.G.dst f)) ∨
         (x = M.localDraw.planeVertex (M.G.dst f) ∧ y = M.localDraw.planeVertex (M.G.src f)))) ↔
      ∃ e ∈ E(S.graph), M.edgeLabel.symm e = f ∧ S.graph.IsLink e x y
    rw [M.full,M.planeVertex_eq,M.planeVertex_eq,M.source,M.target]
    constructor
    · intro h
      exact ⟨M.edgeLabel f,mem_univ _,M.edgeLabel.symm_apply_apply _,h.2⟩
    · rintro ⟨e,_,he,h⟩
      have eq : e = M.edgeLabel f := by rw [← he,M.edgeLabel.apply_symm_apply]
      exact ⟨mem_univ _,eq ▸ h⟩

theorem planeGraph_twoConnected (h : S.graph.IsTwoConnected) :
    M.localDraw.asPlaneGraph.IsTwoConnected := by
  rw [M.planeGraph_relabel]
  exact h.relabelEdges M.edgeLabel.symm.injective.injOn

theorem card_vertices : M.G.vertexCount = Nat.card V :=
  (Nat.card_fin _).symm.trans (Nat.card_congr M.vertexLabel)

theorem card_edges : M.G.edgeCount = Nat.card B :=
  (Nat.card_fin _).symm.trans (Nat.card_congr M.edgeLabel)

end ArcGraphSystem.FiniteModel

end Q23.Repair
#print axioms Q23.Repair.ArcGraphSystem.ofFullDrawing
#print axioms Q23.Repair.ArcGraphSystem.FiniteModel.planeGraph_relabel
#print axioms Q23.Repair.ArcGraphSystem.FiniteModel.planeGraph_twoConnected
