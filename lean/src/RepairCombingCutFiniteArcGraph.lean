import RepairCombingCutCappedBandDrawing

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace ArcGraphSystem
variable {V B : Type*} (S : ArcGraphSystem V B)

theorem drawing_zero (e : B) : S.drawing e 0 = S.point (S.src e) :=
  (Classical.choose_spec (S.arc e)).2.2.2.1

theorem drawing_one (e : B) : S.drawing e 1 = S.point (S.dst e) :=
  (Classical.choose_spec (S.arc e)).2.2.2.2

theorem drawing_injOn (e : B) : InjOn (S.drawing e) (Icc (0:ℝ) 1) :=
  (Classical.choose_spec (S.arc e)).2.1

theorem drawing_continuousOn (e : B) : ContinuousOn (S.drawing e) (Icc (0:ℝ) 1) :=
  (Classical.choose_spec (S.arc e)).1

theorem endpoint_time (e : B) (t : UnitInterval) (v : V)
    (hit : S.drawing e t.val = S.point v) : t = intervalZero ∨ t = intervalOne := by
  have hx : S.point v ∈ S.curve e := by
    rw [← S.exact_carrier]
    exact ⟨t.val,t.property,hit⟩
  rcases S.only_vertices e v hx with h|h
  · exact Or.inl (Subtype.ext (S.drawing_injOn e t.property intervalZero.property
      (hit.trans ((congrArg S.point h).trans (S.drawing_zero e).symm))))
  · exact Or.inr (Subtype.ext (S.drawing_injOn e t.property intervalOne.property
      (hit.trans ((congrArg S.point h).trans (S.drawing_one e).symm))))

/-- A genuine finite geometric graph, including the cap stars, can be
reused as a production Fin-indexed Q23 local drawing. The inverse
labels retain both endpoints and the original complete arc carriers. -/
structure FiniteModel where
  G : FiniteMultigraph
  vertexLabel : G.Vertex ≃ V
  edgeLabel : G.Edge ≃ B
  source : ∀ e, vertexLabel (G.src e) = S.src (edgeLabel e)
  target : ∀ e, vertexLabel (G.dst e) = S.dst (edgeLabel e)
  localDraw : LocalDrawing G
  full : localDraw.localEdges = univ
  vertexExact : ∀ v, localDraw.vertexPoint v = eucl (S.point (vertexLabel v))
  edgeExact : ∀ e, localDraw.edgeImage e = eucl '' S.curve (edgeLabel e)

noncomputable def finiteModel [Finite V] [Finite B] : S.FiniteModel := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  let v := (Fintype.equivFin V).symm
  let e := (Fintype.equivFin B).symm
  let G : FiniteMultigraph :=
    ⟨Fintype.card V,Fintype.card B,fun f => v.symm (S.src (e f)),fun f => v.symm (S.dst (e f))⟩
  have hs (f : G.Edge) : v (G.src f) = S.src (e f) := v.apply_symm_apply _
  have ht (f : G.Edge) : v (G.dst f) = S.dst (e f) := v.apply_symm_apply _
  let d : LocalDrawing G := {
    vertexPoint := fun x => eucl (S.point (v x))
    vertex_injective := Q23.External.planeHomeomorph.injective.comp (S.injective.comp v.injective)
    localEdges := univ
    edgeArc := fun f _ t => eucl (S.drawing (e f) t.val)
    arc_continuous := by
      intro f _
      exact Q23.External.planeHomeomorph.continuous.comp
        (continuousOn_iff_continuous_restrict.mp (S.drawing_continuousOn (e f)))
    arc_start := by
      intro f _
      change eucl (S.drawing (e f) 0) = eucl (S.point (v (G.src f)))
      rw [S.drawing_zero,hs]
    arc_end := by
      intro f _
      change eucl (S.drawing (e f) 1) = eucl (S.point (v (G.dst f)))
      rw [S.drawing_one,ht]
    arc_simple := by
      intro f _ t u h
      exact Or.inl (Subtype.ext (S.drawing_injOn (e f) t.property u.property
        (Q23.External.planeHomeomorph.injective h)))
    arc_avoids_vertices := by
      intro f _ t h0 h1 x h
      exact (S.endpoint_time (e f) t (v x) (Q23.External.planeHomeomorph.injective h)).elim h0 h1
    arcs_intersect_at_ends := by
      intro f g _ _ ne t u h
      have hi := Q23.External.planeHomeomorph.injective h
      have hf : S.drawing (e f) t.val ∈ S.curve (e f) := by
        rw [← S.exact_carrier]
        exact ⟨t.val,t.property,rfl⟩
      have hg : S.drawing (e f) t.val ∈ S.curve (e g) := by
        rw [hi,← S.exact_carrier]
        exact ⟨u.val,u.property,rfl⟩
      obtain ⟨x,hx,_,_⟩ := S.crossing (fun h => ne (e.injective h)) hf hg
      exact ⟨S.endpoint_time _ _ _ hx, S.endpoint_time _ _ _ (hi.symm.trans hx)⟩ }
  refine ⟨G,v,e,hs,ht,d,rfl,fun _ => rfl,?_⟩
  intro f
  ext x
  rw [← S.exact_carrier]
  constructor
  · intro hx
    obtain ⟨h,t,rfl⟩ := mem_iUnion.mp hx
    exact ⟨S.drawing (e f) t.val,⟨t.val,t.property,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact mem_iUnion.mpr ⟨Set.mem_univ _,⟨t,ht⟩,rfl⟩

end ArcGraphSystem
end Q23.Repair
#print axioms Q23.Repair.ArcGraphSystem.finiteModel
