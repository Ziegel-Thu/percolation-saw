import RepairCombingCutActualInteriorCapacity

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))

/-- Exact finite reindexing of one partial physical piece: unlike
annularSection, isolated vertices outside the chosen scope are absent. -/
structure ScopedEdgeModel (G : FiniteMultigraph) (U : Set G.Vertex) (L : Set G.Edge) where
  K : FiniteMultigraph
  vl : K.Vertex ≃ U
  el : K.Edge ≃ L
  source : ∀ j, (vl (K.src j)).val = G.src (el j).val
  target : ∀ j, (vl (K.dst j)).val = G.dst (el j).val

noncomputable def ScopedEdgeModel.make {G : FiniteMultigraph} (U : Set G.Vertex) (L : Set G.Edge)
    (inside : ∀ e ∈ L, G.src e ∈ U ∧ G.dst e ∈ U) : ScopedEdgeModel G U L := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  letI : Fintype L := Fintype.ofFinite L
  let u := (Fintype.equivFin U).symm; let l := (Fintype.equivFin L).symm
  let K : FiniteMultigraph :=
    ⟨Fintype.card U,Fintype.card L,
      fun j => u.symm ⟨G.src (l j).val,(inside _ (l j).property).1⟩,
      fun j => u.symm ⟨G.dst (l j).val,(inside _ (l j).property).2⟩⟩
  exact ⟨K,u,l,fun j => congrArg Subtype.val (u.apply_symm_apply _),
    fun j => congrArg Subtype.val (u.apply_symm_apply _)⟩

/-- An actual two-half subdivision of the desired retained old edges.
No condition is imposed on unused midpoint or auxiliary vertices. -/
structure PhysicalHalfModel (G M : FiniteMultigraph) (U : Set G.Vertex) (L : Set G.Edge) where
  inside : ∀ e ∈ L, G.src e ∈ U ∧ G.dst e ∈ U
  center : U ↪ M.Vertex
  mid : L ↪ M.Vertex
  disjoint : Disjoint (range center) (range mid)
  left : ∀ e : L, ∃ j, M.Incident j (center ⟨G.src e.val,(inside _ e.property).1⟩) (mid e)
  right : ∀ e : L, ∃ j, M.Incident j (mid e) (center ⟨G.dst e.val,(inside _ e.property).2⟩)

namespace PhysicalHalfModel
variable {G M : FiniteMultigraph} {U : Set G.Vertex} {L : Set G.Edge}
variable (P : PhysicalHalfModel G M U L)

noncomputable def model : ScopedEdgeModel G U L := ScopedEdgeModel.make U L P.inside

noncomputable def midOwner (j : L) : P.model.K.Vertex :=
  P.model.vl.symm ⟨G.src j.val,(P.inside _ j.property).1⟩

noncomputable def owner (x : M.Vertex) : Option P.model.K.Vertex := by
  classical
  exact if h : x ∈ range P.center then some (P.model.vl.symm h.choose)
    else if h' : x ∈ range P.mid then some (P.midOwner h'.choose) else none

@[simp] theorem owner_center (v : P.model.K.Vertex) :
    P.owner (P.center (P.model.vl v)) = some v := by
  classical
  unfold owner
  rw [dif_pos (mem_range_self (P.model.vl v))]
  have eq : (mem_range_self (f := P.center) (P.model.vl v)).choose = P.model.vl v :=
    P.center.injective (Classical.choose_spec (mem_range_self (P.model.vl v)))
  rw [eq,P.model.vl.symm_apply_apply]

@[simp] theorem owner_mid (e : L) : P.owner (P.mid e) = some (P.midOwner e) := by
  classical
  have ho : P.mid e ∉ range P.center :=
    fun h => disjoint_left.mp P.disjoint h (mem_range_self e)
  unfold owner
  rw [dif_neg ho,dif_pos (mem_range_self e)]
  have eq : (mem_range_self (f := P.mid) e).choose = e :=
    P.mid.injective (Classical.choose_spec (mem_range_self e))
  rw [eq]

theorem midOwner_src (e : P.model.K.Edge) : P.midOwner (P.model.el e) = P.model.K.src e := by
  apply P.model.vl.injective
  apply Subtype.ext
  exact (congrArg Subtype.val (P.model.vl.apply_symm_apply _)).trans (P.model.source e).symm

noncomputable def projection : StarBagProjection P.model.K M := by
  classical
  refine ⟨P.owner,(fun x => P.center (P.model.vl x)),P.owner_center,?_,?_⟩
  · intro v x own
    by_cases h : x ∈ range P.center
    · obtain ⟨u,rfl⟩ := h
      have eq := (P.owner_center (P.model.vl.symm u))
      rw [P.model.vl.apply_symm_apply] at eq
      have hv := Option.some.inj (own.symm.trans eq)
      exact Or.inl ((congrArg (fun w => P.center (P.model.vl w)) hv).trans
        (congrArg P.center (P.model.vl.apply_symm_apply u))).symm
    · by_cases h' : x ∈ range P.mid
      · obtain ⟨e,rfl⟩ := h'
        rw [P.owner_mid] at own
        have eV := Option.some.inj own
        obtain ⟨j,hj⟩ := P.left e
        refine Or.inr ⟨j,?_⟩
        rw [← eV]
        exact (congrArg P.center (P.model.vl.apply_symm_apply _)).symm ▸ hj
      · rw [show P.owner x = none by unfold owner; rw [dif_neg h,dif_neg h']] at own
        contradiction
  · intro e
    let g := P.model.el e
    have he : P.owner (P.mid g) = some (P.model.K.src e) :=
      (P.owner_mid g).trans (congrArg some (P.midOwner_src e))
    have eq : P.center ⟨G.dst g.val,(P.inside _ g.property).2⟩ =
        P.center (P.model.vl (P.model.K.dst e)) :=
      congrArg P.center (Subtype.ext (P.model.target e).symm)
    obtain ⟨f,hf⟩ := P.right g
    rw [eq] at hf
    have hd := P.owner_center (P.model.K.dst e)
    rcases hf with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨f,Or.inl ⟨(congrArg P.owner h1).trans he,(congrArg P.owner h2).trans hd⟩⟩
    · exact ⟨f,Or.inr ⟨(congrArg P.owner h2).trans he,(congrArg P.owner h1).trans hd⟩⟩

end PhysicalHalfModel
end Q23.Repair
#print axioms Q23.Repair.PhysicalHalfModel.projection

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace PlanePolylineLabelling
variable {G : FiniteMultigraph} {F : Type*} {inc : F → Set G.Vertex}
variable (P : PlanePolylineLabelling (hybridRadialGraph inc))

def physicalBandVertices (B D : JordanDisk) : Set G.Vertex :=
  {v | eucl (P.point (.inr v)) ∈ closedAnnulus B D}

def physicalBandEdges (B D : JordanDisk) : Set G.Edge :=
  {e | (P.closedBandGraph B D).Adj (.inr (G.src e)) (.inl (.inr e)) ∧
       (P.closedBandGraph B D).Adj (.inl (.inr e)) (.inr (G.dst e))}

theorem vertex_in_band_from_link (R : PolylineEmbedded P) {B D : JordanDisk} {u v}
    (h : (P.closedBandGraph B D).Adj u v) :
    eucl (P.point u) ∈ closedAnnulus B D ∧ eucl (P.point v) ∈ closedAnnulus B D := by
  change (hybridRadialGraph inc).Adj u v ∧
    eucl '' cover (P.pieces u v) ⊆ closedAnnulus B D at h
  exact ⟨h.2 ⟨_,(R.arc h.1).left_mem,rfl⟩,h.2 ⟨_,(R.arc h.1).right_mem,rfl⟩⟩

theorem physicalBandEdges_endpoints (R : PolylineEmbedded P) {B D : JordanDisk} {e : G.Edge}
    (h : e ∈ P.physicalBandEdges B D) :
    G.src e ∈ P.physicalBandVertices B D ∧ G.dst e ∈ P.physicalBandVertices B D :=
  ⟨(P.vertex_in_band_from_link R h.1).1,(P.vertex_in_band_from_link R h.2).2⟩

end PlanePolylineLabelling

namespace DrawnBandCapFans
variable {G : FiniteMultigraph} {F : Type*} {inc : F → Set G.Vertex}
variable {P : PlanePolylineLabelling (hybridRadialGraph inc)}
variable {s t : ((F ⊕ G.Edge) ⊕ G.Vertex)}
variable {p : (hybridRadialGraph inc).Walk s s} {q : (hybridRadialGraph inc).Walk t t}
variable {D B : JordanDisk} (A : DrawnBandCapFans P p q D B)
variable (R : PolylineEmbedded P) (nest : D.closedDisk ⊆ B.openDisk)
variable [Finite ((F ⊕ G.Edge) ⊕ G.Vertex)]

include A R nest in
private theorem active_edge_incident (u v : P.BandVertex B D)
    (adj : (P.closedBandGraph B D).Adj u.val v.val) :
    ∃ f, (A.finiteCappedBand R nest).G.Incident f
      ((A.finiteCappedBand R nest).vertexLabel.symm (.inl u))
      ((A.finiteCappedBand R nest).vertexLabel.symm (.inl v)) := by
  apply ((A.finiteCappedBand R nest).label_link_iff _ _).mpr
  simpa only [Equiv.apply_symm_apply,realCappedBand] using
    (A.cappedAdj_iff_endpoints R (.inl u) (.inl v)).mp adj

/-- The production physical branch model. The original target edges
are exactly the old edges whose two actual carriers survive clipping.
Their midpoints can be contracted to either end; choose the source. -/
noncomputable def physicalHalfModel :
    PhysicalHalfModel G (A.finiteCappedBand R nest).G
      (P.physicalBandVertices B D) (P.physicalBandEdges B D) := by
  classical
  let M := A.finiteCappedBand R nest
  let center (v : P.physicalBandVertices B D) : M.G.Vertex :=
    M.vertexLabel.symm (.inl ⟨.inr v.val,v.property⟩)
  let mid (e : P.physicalBandEdges B D) : M.G.Vertex :=
    M.vertexLabel.symm (.inl ⟨.inl (.inr e.val),(P.vertex_in_band_from_link R e.property.1).2⟩)
  have ci : Function.Injective center := by
    intro x y h
    have eq := M.vertexLabel.symm.injective h
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj eq)))
  have mi : Function.Injective mid := by
    intro x y h
    have eq := M.vertexLabel.symm.injective h
    exact Subtype.ext (Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj eq))))
  refine ⟨(fun _ h => P.physicalBandEdges_endpoints R h),⟨center,ci⟩,⟨mid,mi⟩,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨v,rfl⟩ ⟨e,eq⟩
    have z := congrArg Subtype.val (Sum.inl.inj (M.vertexLabel.symm.injective eq))
    change (Sum.inl (.inr e.val) : (F ⊕ G.Edge) ⊕ G.Vertex) = Sum.inr v.val at z
    cases z
  · intro e
    exact A.active_edge_incident R nest _ _ e.property.1
  · intro e
    exact A.active_edge_incident R nest _ _ e.property.2

end DrawnBandCapFans
end Q23.Repair
#print axioms Q23.Repair.DrawnBandCapFans.physicalHalfModel
