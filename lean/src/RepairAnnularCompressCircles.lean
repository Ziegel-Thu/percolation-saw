import RepairAnnularBranchContained
import RepairNormalizationPathClosure
import RepairZeroReductionCycleOrders

open Set
namespace Q23.Repair.GridContactCollapse
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} (X : GridContactCollapse R)
private structure AnnularSpanningCut (S : GraphCycle G) (e : G.Edge) where
  path : GraphPath G
  vertices : path.vertexSet = S.vertexSet
  edges : path.edgeSet = S.edgeSet \ {e}
  seam : G.Incident e path.finish path.start

private theorem annularSpanningCut_exists (S : GraphCycle G) (b : Fin S.length) :
    Nonempty (AnnularSpanningCut S (S.edge b)) := by
  let a := cycleNext S.length (by have := S.length_ge_two; omega) b
  have hn := S.length_ge_two
  have ha : a.val = (b.val+1)%S.length := rfl
  have hdist (i : Fin S.length) : cycleForwardDistance S.length a i =
      if i.val < b.val+1 then i.val+S.length-(b.val+1) else i.val-(b.val+1) := by
    unfold cycleForwardDistance
    have hi := i.isLt
    have hb := b.isLt
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha]
      split_ifs with hi'
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show i.val+S.length-(b.val+1) = S.length + (i.val-(b.val+1)) by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    · have he : b.val+1=S.length := by omega
      rw [he,Nat.mod_self] at ha
      rw [he,ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi,if_pos hi]
      omega
  have hd : cycleForwardDistance S.length a b = S.length-1 := by
    rw [hdist,if_pos (by omega)]
    omega
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    have hb := b.isLt
    by_cases hb' : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt hb'] at ha
      omega
    · have he : b.val+1=S.length := by omega
      rw [he,Nat.mod_self] at ha
      omega
  obtain ⟨Q,_,_,hstart,hfinish,hV,hE⟩ := graphCycle_forward_arc S a b hab
  refine ⟨⟨Q,?_,?_,?_⟩⟩
  · rw [hV]
    ext u
    constructor
    · rintro ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i,rfl,?_⟩
      rw [hd]
      unfold cycleForwardDistance
      have := Nat.mod_lt (i.val+S.length-a.val) (show 0 < S.length by omega)
      omega
  · rw [hE]
    ext e
    constructor
    · rintro ⟨i,rfl,h⟩
      refine ⟨⟨i,rfl⟩,?_⟩
      intro hi
      have he := S.edge_injective (Set.mem_singleton_iff.mp hi)
      subst i
      omega
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,rfl,?_⟩
      have hi' : i.val ≠ b.val := fun he => hi (Set.mem_singleton_iff.mpr (congrArg S.edge (Fin.ext he)))
      have := i.isLt
      rw [hd,hdist]
      split_ifs <;> omega
  · rw [hstart,hfinish]
    exact S.incidence b

private theorem path_image_subset {P Q : GraphPath G} (hV : P.vertexSet ⊆ Q.vertexSet)
    (hE : P.edgeSet ⊆ Q.edgeSet) : A.drawing.pathImage P ⊆ A.drawing.pathImage Q := by
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact Or.inl ⟨v,hV hv,rfl⟩
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    obtain ⟨he,hz⟩ := mem_iUnion.mp he
    exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hE he,hz⟩⟩)

private theorem path_preconn (P : GraphPath G) (hL : P.edgeSet ⊆ A.drawing.localEdges) :
    IsPreconnected (A.drawing.pathImage P) := by
  by_cases hp : 0 < P.length
  · obtain ⟨f,_,hf⟩ := A.drawing.drawn_path_arc P hp hL
    rw [← hf]
    exact isPreconnected_range f.continuous
  · rw [A.drawing.pathImage_eq_singleton_of_length_zero _ (by omega)]
    exact isPreconnected_singleton

private theorem circle_exists_change (r : Fin a) (hs : 2 ≤ s) :
    ∃ i : Fin (R.circle r).cycle.length,
      X.projVertex ((R.circle r).cycle.vertex i) ≠
        X.projVertex ((R.circle r).cycle.vertex (cycleNext _ (by
          have := (R.circle r).cycle.length_ge_two; omega) i)) := by
  let C := (R.circle r).cycle
  let q := X.projVertex ∘ C.vertex
  let t : Fin s := ⟨0,by omega⟩
  let u : Fin s := ⟨1,by omega⟩
  have htu : t ≠ u := fun h => by have hh := congrArg Fin.val h; simp [t,u] at hh
  obtain ⟨i,hi⟩ := (R.gridContact (r,t)).lo_row
  obtain ⟨j,hj⟩ := (R.gridContact (r,u)).lo_row
  have hi' : C.vertex i ∈ (R.rail t).vertexSet := ⟨_,hi.symm⟩
  have hj' : C.vertex j ∈ (R.rail u).vertexSet := ⟨_,hj.symm⟩
  have hne : q i ≠ q j := by
    intro h
    rcases (X.projVertex_eq_iff _ _).mp h with h | ⟨x,hx,hy⟩
    · exact Set.disjoint_left.mp (R.rails_disjoint t u htu) hi' (h.symm ▸ hj')
    · rw [(R.gridContact x).vertices] at hx hy
      have xt : x.2 = t := by
        by_contra h
        exact Set.disjoint_left.mp (R.rails_disjoint x.2 t h) hx.1 hi'
      have xu : x.2 = u := by
        by_contra h
        exact Set.disjoint_left.mp (R.rails_disjoint x.2 u h) hy.1 hj'
      exact htu (xt.symm.trans xu)
  by_contra! hn
  have hC : 0 < C.length := by have := C.length_ge_two; omega
  have all (k : ℕ) (hk : k < C.length) : q ⟨k,hk⟩ = q ⟨0,hC⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let v : Fin C.length := ⟨k,by omega⟩
      have hh : cycleNext C.length hC v = ⟨k+1,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      exact (congrArg q hh).symm.trans ((hn v).symm.trans (ih v.isLt))
  exact hne ((all i.val i.isLt).trans (all j.val j.isLt).symm)

/-- The original row cycle reduces to a simple physical quotient cycle,
retaining exactly its original noncontracted edges and projected vertices. -/
theorem exists_quotient_circle (r : Fin a) (hs : 2 ≤ s) :
    ∃ C : GraphCycle X.graph,
      C.vertexSet = X.projVertex '' (R.circle r).cycle.vertexSet ∧
      X.origEdge '' C.edgeSet = (R.circle r).cycle.edgeSet ∩ X.edgeSet := by
  let C := (R.circle r).cycle
  obtain ⟨i,hi⟩ := X.circle_exists_change r hs
  let seam := C.edge i
  have hseam : X.projVertex (G.src seam) ≠ X.projVertex (G.dst seam) := by
    intro he
    rcases C.incidence i with h | h
    · exact hi ((congrArg X.projVertex h.1).symm.trans (he.trans (congrArg X.projVertex h.2)))
    · exact hi ((congrArg X.projVertex h.2).symm.trans (he.symm.trans (congrArg X.projVertex h.1)))
  have keep_circle (e : G.Edge) (he : e ∈ C.edgeSet)
      (hh : X.projVertex (G.src e) ≠ X.projVertex (G.dst e)) : X.keptEdge e :=
    ⟨(R.circle r).edges_local he,fun x hx => hh (X.collapsed_edge_endpoints e x hx),
      Or.inl (mem_iUnion.mpr ⟨r,he⟩)⟩
  have hkee : X.keptEdge seam := keep_circle seam ⟨i,rfl⟩ hseam
  obtain ⟨J⟩ := annularSpanningCut_exists C i
  let P := J.path
  have branch_in (x : Fin a × Fin s) {w : G.Vertex} (hw : w ∈ P.vertexSet)
      (hx : w ∈ (R.gridContact x).arc.path.vertexSet) :
      (R.gridContact x).arc.path.vertexSet ⊆ P.vertexSet ∧
      (R.gridContact x).arc.path.edgeSet ⊆ P.edgeSet := by
    have hw' := J.vertices ▸ hw
    have hx' := (R.gridContact x).vertices ▸ hx
    have he : x.1 = r := by
      by_contra h
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint x.1 r h) hx'.2 hw'
    constructor
    · rw [J.vertices,(R.gridContact x).vertices,he]
      exact inter_subset_right
    · intro e eh
      have eh' := (R.gridContact x).edges ▸ eh
      rw [J.edges]
      refine ⟨(by change e ∈ (R.circle r).cycle.edgeSet; rw [← he]; exact eh'.2),?_⟩
      intro h
      rw [Set.mem_singleton_iff.mp h] at eh
      exact hkee.2.1 x eh
  have convex (i j k : Fin (P.length+1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val)
      (h : X.projVertex (P.vertex i) = X.projVertex (P.vertex k)) :
      X.projVertex (P.vertex i) = X.projVertex (P.vertex j) := by
    rcases (X.projVertex_eq_iff _ _).mp h with h | ⟨x,hi,hk⟩
    · have he : i = j := Fin.ext (by have := congrArg Fin.val (P.vertex_injective h); omega)
      rw [he]
    · have hB := branch_in x ⟨i,rfl⟩ hi
      have hz := connected_subpath_contains_intervening_vertices A.drawing P
        (R.gridContactImage x)
        (path_preconn _ ((R.gridContact x).arc.edge_subset.trans (R.rail_edges_local x.2)))
        (path_image_subset hB.1 hB.2) i k j hij hjk
        (Or.inl ⟨_,hi,rfl⟩) (Or.inl ⟨_,hk,rfl⟩)
      exact (X.projVertex_eq_iff _ _).mpr (Or.inr ⟨x,hi,
        (A.drawing.vertex_mem_pathImage_iff _ _).mp hz⟩)
  have kept_iff (j : Fin P.length) :
      X.keptEdge (P.edge j) ↔
        X.projVertex (P.vertex j.castSucc) ≠ X.projVertex (P.vertex j.succ) := by
    constructor
    · intro h hh
      rcases (X.projVertex_eq_iff _ _).mp hh with he | ⟨x,hx,hy⟩
      · have hk := congrArg Fin.val (P.vertex_injective he)
        simp at hk
      · exact h.2.1 x (graphPath_contained_adjacent_edge P _
          (branch_in x ⟨j.castSucc,rfl⟩ hx).2 j hx hy)
    · intro h
      have he : P.edge j ∈ C.edgeSet := (J.edges ▸ (show P.edge j ∈ P.edgeSet from ⟨j,rfl⟩)).1
      apply keep_circle _ he
      intro hh
      rcases P.incidence j with q | q
      · exact h ((congrArg X.projVertex q.1).symm.trans (hh.trans (congrArg X.projVertex q.2)))
      · exact h ((congrArg X.projVertex q.2).symm.trans (hh.symm.trans (congrArg X.projVertex q.1)))
  obtain ⟨Q,hQs,hQt,hV,hE⟩ := compress_linear_trace (K := X.graph)
      (X.projVertex ∘ P.vertex) convex
      (fun j h => X.projectEdge (P.edge j) ((kept_iff j).mpr h))
      (fun j h => X.project_incidence _ (P.incidence j))
  have hpos : 0 < Q.length := by
    by_contra! hh
    have he : Q.start = Q.finish := congrArg Q.vertex (Fin.ext (by simpa using (Nat.eq_zero_of_le_zero hh).symm))
    have he' := hQs.symm.trans (he.trans hQt)
    rcases J.seam with h | h
    · exact hseam ((congrArg X.projVertex h.1).trans (he'.symm.trans (congrArg X.projVertex h.2).symm))
    · exact hseam ((congrArg X.projVertex h.1).trans (he'.trans (congrArg X.projVertex h.2).symm))
  have hproject := X.project_incidence hkee J.seam
  have hout : X.projectEdge seam hkee ∉ Q.edgeSet := by
    rw [hE]
    rintro ⟨k,hk,h⟩
    have he : P.edge k = seam := by simpa only [X.orig_projectEdge] using congrArg X.origEdge h
    have hp : seam ∈ P.edgeSet := ⟨k,he⟩
    exact (J.edges ▸ hp).2 (mem_singleton _)
  have hproject' : X.graph.Incident (X.projectEdge seam hkee) Q.finish Q.start := by
    rw [hQs,hQt]
    exact hproject
  obtain ⟨C',hC'V,hC'E⟩ := graphCycle_of_path_and_edge Q hpos _ hproject' hout
  refine ⟨C',?_,?_⟩
  · rw [hC'V,hV,Set.range_comp]
    change X.projVertex '' P.vertexSet = _
    rw [J.vertices]
  · rw [hC'E,Set.image_insert_eq,X.orig_projectEdge,hE]
    ext e
    constructor
    · rintro (rfl | ⟨f,⟨k,h,rfl⟩,rfl⟩)
      · exact ⟨⟨i,rfl⟩,hkee⟩
      · rw [X.orig_projectEdge]
        exact ⟨(J.edges ▸ (show P.edge k ∈ P.edgeSet from ⟨k,rfl⟩)).1,(kept_iff k).mpr h⟩
    · rintro ⟨he,hk⟩
      by_cases h : e = seam
      · exact Or.inl h
      · have hv : e ∈ P.edgeSet := J.edges.symm ▸ ⟨he,fun h' => h (Set.mem_singleton_iff.mp h')⟩
        obtain ⟨k,rfl⟩ := hv
        exact Or.inr ⟨_,⟨k,(kept_iff k).mp hk,rfl⟩,X.orig_projectEdge _ _⟩

#print axioms exists_quotient_circle
end
end Q23.Repair.GridContactCollapse
