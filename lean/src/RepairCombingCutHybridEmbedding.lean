import RepairCombingCutActualHybridLabels
import RepairCombingCutPolylineEmbedding

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace ActualHybridLabels
variable {G : FiniteMultigraph} {d : LocalDrawing G} {F : Type*}
variable {a : G.Edge → ℝ → E} {z : F → E}
variable {S : ActualFaceStarSystem d.asPlaneGraph a z}
variable {b : ActualFaceStarSystem.Edge d.asPlaneGraph a z → ℝ → E}

local notation "I" => nativeFaceIncidence d a z
local notation "HV" => ((F ⊕ G.Edge) ⊕ G.Vertex)

structure Child where
  aux : F ⊕ G.Edge
  v : G.Vertex
  valid : v ∈ hybridIncidence I aux

namespace Child

def left (c : Child (d:=d) (a:=a) (z:=z)) : HV := .inl c.aux
def right (c : Child (d:=d) (a:=a) (z:=z)) : HV := .inr c.v

noncomputable def parent : Child (d:=d) (a:=a) (z:=z) → ActualFaceStarSystem.Edge d.asPlaneGraph a z
  | ⟨.inr e,_,_⟩ => .inl e
  | ⟨.inl f,v,h⟩ => .inr ⟨f,⟨d.planeVertex v,⟨mem_range_self _,h⟩⟩⟩

theorem adj (c : Child (d:=d) (a:=a) (z:=z)) : (hybridRadialGraph I).Adj c.left c.right := c.valid

end Child

variable (R : ActualHybridLabels d S b)
variable (hd : Graph.IsDrawing S.augmentedGraph b) (full : d.localEdges = univ)

include full in
private theorem oldLink (e : G.Edge) : S.augmentedGraph.IsLink (.inl e)
    (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
  ⟨by rw [full]; exact mem_univ _,Or.inl ⟨rfl,rfl⟩⟩

private theorem cover_rev (x y : HV) :
    cover (R.label.pieces x y) = cover (R.label.pieces y x) :=
  (R.label.reversal x y).cover_eq

include full in
private theorem child_parent_mem (c : Child (d:=d) (a:=a) (z:=z)) : c.parent ∈ E(S.augmentedGraph) := by
  rcases c with ⟨f|e,v,h⟩
  · exact (show S.augmentedGraph.IsLink (Child.parent ⟨Sum.inl f,v,h⟩) (z f) (d.planeVertex v)
      from Or.inl ⟨(S.faceCenter_eq f).symm,rfl⟩).edge_mem
  · exact (oldLink full e (S:=S)).edge_mem

private theorem child_sub_parent (c : Child (d:=d) (a:=a) (z:=z)) :
    cover (R.label.pieces c.left c.right) ⊆ Graph.edgeArc b c.parent := by
  rcases c with ⟨f|e,v,h⟩
  · exact (R.spoke f v h).subset
  · have hCov := R.oldHalves e
    rw [cover_append, R.cover_rev (Sum.inr (G.src e)), R.oldCarrier] at hCov
    rcases h with e₁|e₂
    · subst v
      exact hCov ▸ subset_union_left
    · subst v
      exact hCov ▸ subset_union_right

private theorem old_leftPoint_augmented (f : F) :
    R.label.point (Sum.inl (.inl f)) ∈ V(S.augmentedGraph) := by
  rw [R.facePoint]
  exact Or.inr ⟨f,S.faceCenter_eq f⟩

private theorem old_rightPoint_augmented (v : G.Vertex) :
    R.label.point (Sum.inr v) ∈ V(S.augmentedGraph) := by
  rw [R.oldVertex]
  exact Or.inl (mem_range_self _)

include hd full in
private theorem child_aug_vertex_endpoint (c : Child (d:=d) (a:=a) (z:=z))
    {p : E} (hpV : p ∈ V(S.augmentedGraph)) (hp : p ∈ cover (R.label.pieces c.left c.right)) :
    p = R.label.point c.left ∨ p = R.label.point c.right := by
  rcases c with ⟨f|e,v,h⟩
  · have hq : S.augmentedGraph.IsLink (Child.parent (d:=d) (a:=a) (z:=z) ⟨.inl f,v,h⟩)
        (z f) (d.planeVertex v) := Or.inl ⟨(S.faceCenter_eq f).symm,rfl⟩
    have hh := hd.vertex_mem_edgeArc hq hpV (R.child_sub_parent ⟨.inl f,v,h⟩ hp)
    change p = R.label.point (Sum.inl (Sum.inl f)) ∨ p = R.label.point (Sum.inr v)
    rwa [R.facePoint,R.oldVertex]
  · have hq := hd.vertex_mem_edgeArc (oldLink full e (S:=S)) hpV (R.child_sub_parent ⟨.inr e,v,h⟩ hp)
    have hm : p ≠ R.label.point (Sum.inl (.inr e)) :=
      fun eq => R.midpoint_not_old_vertex e (eq ▸ hpV)
    have hInt := R.halfIntersection e
    rw [R.cover_rev (Sum.inr (G.src e))] at hInt
    change p ∈ cover (R.label.pieces (Sum.inl (.inr e)) (Sum.inr v)) at hp
    rcases h with e1|e2
    · subst v
      rcases hq with hsrc|hdst
      · exact Or.inr (hsrc.trans (R.oldVertex _).symm)
      · have er : (hybridRadialGraph I).Adj (Sum.inl (.inr e)) (Sum.inr (G.dst e)) := Or.inr rfl
        have hr := (R.actualArc er).right_mem
        have pe : p = R.label.point (Sum.inr (G.dst e)) := hdst.trans (R.oldVertex _).symm
        exact (hm (by
          apply Set.mem_singleton_iff.mp
          rw [← hInt]
          exact ⟨hp,pe.symm ▸ hr⟩)).elim
    · subst v
      rcases hq with hsrc|hdst
      · have el : (hybridRadialGraph I).Adj (Sum.inl (.inr e)) (Sum.inr (G.src e)) := Or.inl rfl
        have hl := (R.actualArc el).right_mem
        have pe : p = R.label.point (Sum.inr (G.src e)) := hsrc.trans (R.oldVertex _).symm
        exact (hm (by
          apply Set.mem_singleton_iff.mp
          rw [← hInt]
          exact ⟨pe.symm ▸ hl,hp⟩)).elim
      · exact Or.inr (hdst.trans (R.oldVertex _).symm)

include hd full in
private theorem child_vertex_only (c : Child (d:=d) (a:=a) (z:=z))
    {w : HV} (hp : R.label.point w ∈ cover (R.label.pieces c.left c.right)) :
    w = c.left ∨ w = c.right := by
  have deduce (h : R.label.point w ∈ V(S.augmentedGraph)) : w = c.left ∨ w = c.right :=
    (R.child_aug_vertex_endpoint hd full c h hp).imp (fun h => R.points_injective h) (fun h => R.points_injective h)
  rcases w with (f|e)|v
  · exact deduce (R.old_leftPoint_augmented f)
  · have eq : c.parent = Sum.inl e := by
      by_contra ne
      have er : (hybridRadialGraph I).Adj (Sum.inr (G.src e)) (Sum.inl (.inr e)) := Or.inl rfl
      have hMid : R.label.point (Sum.inl (.inr e)) ∈ Graph.edgeArc b (.inl e) :=
        R.child_sub_parent ⟨.inr e,G.src e,Or.inl rfl⟩
          (R.cover_rev _ _ ▸ (R.actualArc er).right_mem)
      exact R.midpoint_not_old_vertex e
        (hd.edge_inter (child_parent_mem full c) (oldLink full e (S:=S)).edge_mem ne
          (R.child_sub_parent c hp) hMid).1
    rcases c with ⟨f|j,v,h⟩
    · cases eq
    · have ej : j = e := Sum.inl.inj eq
      subst j
      exact Or.inl rfl
  · exact deduce (R.old_rightPoint_augmented v)

include hd full in
private theorem child_overlap (c k : Child (d:=d) (a:=a) (z:=z))
    (ne : s(c.left,c.right) ≠ s(k.left,k.right)) {p : E}
    (hc : p ∈ cover (R.label.pieces c.left c.right))
    (hk : p ∈ cover (R.label.pieces k.left k.right)) :
    p = R.label.point c.left ∨ p = R.label.point c.right := by
  by_cases eq : c.parent = k.parent
  · rcases c with ⟨f|e,v,hv⟩ <;> rcases k with ⟨g|j,w,hw⟩
    · have e' := Sum.inr.inj eq
      have fg : f = g := congrArg Sigma.fst e'
      subst g
      have xy := Sigma.mk.inj e'
      have vw : v = w := d.planeVertex_injective
        (congrArg Subtype.val (eq_of_heq xy.2))
      subst w
      exact (ne rfl).elim
    · cases eq
    · cases eq
    · have ej : e = j := Sum.inl.inj eq
      subst j
      have hvw : v ≠ w := fun h => ne (by subst w; rfl)
      have hI := R.halfIntersection e
      rw [R.cover_rev (Sum.inr (G.src e))] at hI
      change p ∈ cover (R.label.pieces (Sum.inl (.inr e)) (Sum.inr v)) at hc
      change p ∈ cover (R.label.pieces (Sum.inl (.inr e)) (Sum.inr w)) at hk
      left
      rcases hv with ev|ev <;> rcases hw with ew|ew
      · exact (hvw (ev.symm.trans ew)).elim
      · rw [← ev] at hc
        rw [← ew] at hk
        exact Set.mem_singleton_iff.mp (hI ▸ ⟨hc,hk⟩)
      · rw [← ev] at hc
        rw [← ew] at hk
        exact Set.mem_singleton_iff.mp (hI ▸ ⟨hk,hc⟩)
      · exact (hvw (ev.symm.trans ew)).elim
  · have h := (hd.edge_inter (child_parent_mem full c) (child_parent_mem full k) eq
      (R.child_sub_parent c hc) (R.child_sub_parent k hk)).1
    exact R.child_aug_vertex_endpoint hd full c h hc

include hd full in
/-- The constructed complete hybrid labelling is an embedded drawing, not
merely a parity model. Every simple hybrid cycle is therefore a Jordan curve. -/
theorem polylineEmbedded : PolylineEmbedded R.label := by
  classical
  refine ⟨R.points_injective,R.actualArc,?_,?_⟩
  · rintro (u|v) (w|y) h p hp
    · exact h.elim
    · exact R.child_vertex_only hd full ⟨u,y,h⟩ hp
    · exact (R.child_vertex_only hd full ⟨w,v,h⟩ (R.cover_rev _ _ ▸ hp)).symm
    · exact h.elim
  · rintro (u|v) (w|y) (s|t) (j|k) h1 h2 hn p hp hq
    all_goals try exact h1.elim
    all_goals try exact h2.elim
    · exact R.child_overlap hd full ⟨u,y,h1⟩ ⟨s,k,h2⟩ hn hp hq
    · have ne : s(Sum.inl u,Sum.inr y) ≠ s(Sum.inl j,Sum.inr t) := by
        simpa only [Sym2.eq_swap (a:=Sum.inr t) (b:=Sum.inl j)] using hn
      exact R.child_overlap hd full ⟨u,y,h1⟩ ⟨j,t,h2⟩ ne hp (R.cover_rev _ _ ▸ hq)
    · have ne : s(Sum.inl w,Sum.inr v) ≠ s(Sum.inl s,Sum.inr k) := by
        simpa only [Sym2.eq_swap (a:=Sum.inr v) (b:=Sum.inl w)] using hn
      exact (R.child_overlap hd full ⟨w,v,h1⟩ ⟨s,k,h2⟩ ne (R.cover_rev _ _ ▸ hp) hq).symm
    · have ne : s(Sum.inl w,Sum.inr v) ≠ s(Sum.inl j,Sum.inr t) := by
        simpa only [Sym2.eq_swap (a:=Sum.inr v) (b:=Sum.inl w),
          Sym2.eq_swap (a:=Sum.inr t) (b:=Sum.inl j)] using hn
      exact (R.child_overlap hd full ⟨w,v,h1⟩ ⟨j,t,h2⟩ ne
        (R.cover_rev _ _ ▸ hp) (R.cover_rev _ _ ▸ hq)).symm

end ActualHybridLabels
end Q23.Repair
#print axioms Q23.Repair.ActualHybridLabels.polylineEmbedded
