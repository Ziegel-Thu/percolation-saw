import RepairCombedProtectedEmbeddingBoundary
import RepairCombedProtectedGraphSpec

open Set
namespace Q23.Repair
noncomputable section

variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v}
variable {e : Edge} {C : CombedBandChoice ω A n v P e}
variable (K : CombedProtectedGraph C)

private theorem reverse_adj {x y : Vertex} (h : latticeAdj x y) : latticeAdj y x := by
  simpa only [latticeAdj,← neg_sub x.1 y.1,← neg_sub x.2 y.2,Int.natAbs_neg] using h

theorem protected_label_adj {x y : Vertex} {g : Edge} (h : g.val = s(x,y)) :
    latticeAdj x y := by
  obtain ⟨u,w,ha,hh⟩ := g.property
  rcases Sym2.eq_iff.mp (h.symm.trans hh) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha
  · exact reverse_adj ha

theorem protected_label_edge_eq {x y : Vertex} {g : Edge} (h : g.val = s(x,y)) :
    edgeOfAdjacent x y (protected_label_adj h) = g := Subtype.ext h.symm

private def bond (f : K.G.Edge) : Set Plane :=
  segment ℝ (latticePoint (K.encoding.point (K.G.src f)))
    (latticePoint (K.encoding.point (K.G.dst f)))

private theorem adjacent (f : K.G.Edge) (h : f ∈ K.ordinary) :
    latticeAdj (K.encoding.point (K.G.src f)) (K.encoding.point (K.G.dst f)) := by
  obtain ⟨g,hg⟩ := K.ordinary_label f h
  exact protected_label_adj (K.encoding.label_endpoints f g hg)

theorem protected_drawing_bond_trace {f : K.G.Edge} {g : Edge}
    (h : K.encoding.label f = some g) :
    endpointEdgeTrace g = bond K f := by
  have hh := K.encoding.label_endpoints f g h
  rw [← protected_label_edge_eq hh, endpoint_edge_trace_adjacent]
  rfl

private def localEdges : Set K.G.Edge :=
  {f | f ∈ K.ordinary ∧ bond K f ⊆ C.B.annulus.closedRegion}

private def arc (f : K.G.Edge) (t : UnitInterval) : Plane :=
  AffineMap.lineMap (k := ℝ) (K.realizes (K.G.src f)) (K.realizes (K.G.dst f)) t.val

private theorem arc_inj (f : K.G.Edge) (h : f ∈ K.ordinary) :
    Function.Injective (arc K f) := by
  apply (AffineMap.lineMap_injective ℝ ?_).comp Subtype.val_injective
  intro hh
  have he := K.realizes_injective hh
  have ha := adjacent K f h
  simp [he,latticeAdj] at ha

private theorem arc_range (f : K.G.Edge) (hf : f ∈ K.ordinary) : range (arc K f) = bond K f := by
  have he := (K.ordinary_exact f).mp hf
  unfold bond
  rw [← K.physical_realizes _ he.1,← K.physical_realizes _ he.2,segment_eq_image_lineMap]
  ext z
  exact ⟨fun ⟨t,h⟩ => ⟨t.val,t.property,h⟩,fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩⟩

private theorem arc_left (f : K.G.Edge) : arc K f intervalZero = K.realizes (K.G.src f) :=
  AffineMap.lineMap_apply_zero _ _

private theorem arc_right (f : K.G.Edge) : arc K f intervalOne = K.realizes (K.G.dst f) :=
  AffineMap.lineMap_apply_one _ _

def CombedProtectedGraph.localDrawing : LocalDrawing K.G where
  vertexPoint := K.realizes
  vertex_injective := K.realizes_injective
  localEdges := localEdges K
  edgeArc := fun f _ => arc K f
  arc_continuous := by
    intro f _
    unfold arc
    rw [show (fun t : UnitInterval => AffineMap.lineMap (k := ℝ)
      (K.realizes (K.G.src f)) (K.realizes (K.G.dst f)) t.val) =
      fun t => (1-t.val) • K.realizes (K.G.src f) + t.val • K.realizes (K.G.dst f) by
        funext t; exact AffineMap.lineMap_apply_module _ _ _]
    fun_prop
  arc_start := fun f _ => arc_left K f
  arc_end := fun f _ => arc_right K f
  arc_simple := fun f hf _ _ h => Or.inl (arc_inj K f hf.1 h)
  arc_avoids_vertices := by
    intro f hf t h0 h1 x he
    have hx : x ∈ K.encoding.physical := by
      by_contra hn
      apply K.terminal_outside x hn
      rw [← he]
      exact hf.2 ((arc_range K f hf.1) ▸ ⟨t,rfl⟩)
    have hz : latticePoint (K.encoding.point x) ∈ bond K f := by
      rw [← K.physical_realizes _ hx,← he,← arc_range K f hf.1]
      exact ⟨t,rfl⟩
    have hend := (K.ordinary_exact f).mp hf.1
    rcases lattice_vertex_on_segment_endpoint _ _ _ (adjacent K f hf.1) hz with hl|hr
    · apply h0 (arc_inj K f hf.1 _)
      rw [arc_left,he,K.physical_realizes _ hx,K.physical_realizes _ hend.1,hl]
    · apply h1 (arc_inj K f hf.1 _)
      rw [arc_right,he,K.physical_realizes _ hx,K.physical_realizes _ hend.2,hr]
  arcs_intersect_at_ends := by
    intro f g hf hg hne t u heq
    have hP : arc K f t ∈ bond K f := (arc_range K f hf.1) ▸ ⟨t,rfl⟩
    have hQ : arc K f t ∈ bond K g := (arc_range K g hg.1) ▸ ⟨u,heq.symm⟩
    obtain ⟨b,hb⟩ := K.ordinary_label f hf.1
    obtain ⟨c,hc⟩ := K.ordinary_label g hg.1
    have hB : b ≠ c := fun h => hne (K.ordinary_label_inj f hf.1 g hg.1
      (hb.trans (congrArg some h |>.trans hc.symm)))
    have hBond : edgeOfAdjacent _ _ (adjacent K f hf.1) ≠ edgeOfAdjacent _ _ (adjacent K g hg.1) := by
      rw [show edgeOfAdjacent _ _ (adjacent K f hf.1) = b from
        protected_label_edge_eq (K.encoding.label_endpoints f b hb)]
      rw [show edgeOfAdjacent _ _ (adjacent K g hg.1) = c from
        protected_label_edge_eq (K.encoding.label_endpoints g c hc)]
      exact hB
    obtain ⟨h,j⟩ := uniformSupply_lattice_segments_meet_at_ends
      (adjacent K f hf.1) (adjacent K g hg.1) hBond hP hQ
    have hF := (K.ordinary_exact f).mp hf.1
    have hG := (K.ordinary_exact g).mp hg.1
    exact ⟨h.imp (fun h => arc_inj K f hf.1 (h.trans (by
      rw [arc_left,K.physical_realizes _ hF.1])))
      (fun h => arc_inj K f hf.1 (h.trans (by rw [arc_right,K.physical_realizes _ hF.2]))),
      j.imp (fun h => arc_inj K g hg.1 (heq.symm.trans (h.trans (by
        rw [arc_left,K.physical_realizes _ hG.1]))))
      (fun h => arc_inj K g hg.1 (heq.symm.trans (h.trans (by
        rw [arc_right,K.physical_realizes _ hG.2]))))⟩

theorem CombedProtectedGraph.localDrawing_edgeImage (f : K.G.Edge)
    (hf : f ∈ K.localDrawing.localEdges) : K.localDrawing.edgeImage f = bond K f := by
  rw [← arc_range K f hf.1]
  ext z
  exact ⟨fun h => (mem_iUnion.mp h).2,fun h => mem_iUnion.mpr ⟨hf,h⟩⟩

/-- Retain exactly those physical bonds whose straight trace lies entirely
in the original closed annulus; virtual edges are not drawn. -/
def CombedProtectedGraph.localAnnulus : LocalAnnulusEmbedding K.G where
  outer := C.B.annulus.outer
  inner := C.B.annulus.inner
  inner_inside := C.B.annulus.inner_inside
  drawing := K.localDrawing
  edges_in_annulus := fun f hf => K.localDrawing_edgeImage f hf ▸ hf.2
  interior_complete := by
    intro x hx f hf
    have hOrd : f ∈ K.ordinary := by
      by_contra hn
      rcases hf with hp|hp
      · exact (K.nonordinary_outside f hn).1 (hp.symm ▸ hx)
      · exact (K.nonordinary_outside f hn).2 (hp.symm ▸ hx)
    have hends := (K.ordinary_exact f).mp hOrd
    have hmem : K.realizes x ∈ bond K f := by
      rcases hf with hp|hp
      · rw [← hp,K.physical_realizes _ hends.1]
        exact left_mem_segment ℝ _ _
      · rw [← hp,K.physical_realizes _ hends.2]
        exact right_mem_segment ℝ _ _
    exact ⟨hOrd,C.B.touching_segment_in_closedAnnulus (adjacent K f hOrd) hmem hx⟩

theorem CombedProtectedGraph.localAnnulus_edge_trace (f : K.G.Edge) (g : Edge)
    (h : f ∈ K.localAnnulus.drawing.localEdges) (hg : K.encoding.label f = some g) :
    K.localAnnulus.drawing.edgeImage f = endpointEdgeTrace g :=
  (K.localDrawing_edgeImage f h).trans (protected_drawing_bond_trace K hg).symm

theorem CombedProtectedGraph.localAnnulus_local_of_label (f : K.G.Edge) (g : Edge)
    (h : f ∈ K.ordinary) (hg : K.encoding.label f = some g)
    (hsub : endpointEdgeTrace g ⊆ C.B.annulus.closedRegion) :
    f ∈ K.localAnnulus.drawing.localEdges :=
  ⟨h,protected_drawing_bond_trace K hg ▸ hsub⟩

private theorem nonordinary_label_outside {f : K.G.Edge} {g : Edge}
    (hn : f ∉ K.ordinary) (hg : K.encoding.label f = some g) :
    g ∉ innerEdges (protectedBox A n e) := by
  have hend : ∃ x, x ∉ K.encoding.physical ∧ K.G.IncidentAt f x := by
    by_cases hs : K.G.src f ∈ K.encoding.physical
    · exact ⟨K.G.dst f,fun hd => hn ((K.ordinary_exact f).mpr ⟨hs,hd⟩),Or.inr rfl⟩
    · exact ⟨K.G.src f,hs,Or.inl rfl⟩
  obtain ⟨x,hx,hi⟩ := hend
  have hT : x ∈ K.encoding.terminals := hx
  rw [K.terminals_exact] at hT
  have hp : f = K.encoding.paid x hx := by
    rcases K.encoding.degree_two x hx f hi with h|h
    · exact (((K.encoding.label_some_iff f).mp ⟨g,hg⟩).1
        (h.symm ▸ K.encoding.half_zero x hx)).elim
    · exact h
  rcases hT with h|⟨k,hk⟩
  · subst x
    exact (((K.encoding.label_some_iff f).mp ⟨g,hg⟩).2 hp).elim
  · subst x
    have heb := Option.some.inj (hg.symm.trans (hp.symm ▸ K.mid_label k))
    exact heb.symm ▸ k.property

theorem CombedProtectedGraph.undrawn_label_misses_open (f : K.G.Edge) (g : Edge)
    (hf : f ∉ K.localAnnulus.drawing.localEdges) (hg : K.encoding.label f = some g) :
    Disjoint (endpointEdgeTrace g) C.B.annulus.openRegion := by
  apply disjoint_left.mpr
  intro z hz ho
  have htr := protected_drawing_bond_trace K hg
  have hAdj := protected_label_adj (K.encoding.label_endpoints f g hg)
  have hz' : z ∈ bond K f := htr ▸ hz
  by_cases hOrd : f ∈ K.ordinary
  · exact hf ⟨hOrd,C.B.touching_segment_in_closedAnnulus hAdj hz' ho⟩
  · have hout := nonordinary_label_outside K hOrd hg
    have hu : K.encoding.point (K.G.src f) ∉ protectedBox A n e ∨
        K.encoding.point (K.G.dst f) ∉ protectedBox A n e := by
      have hh := K.encoding.label_endpoints f g hg
      classical
      by_contra! ha
      apply hout
      intro w hw
      rw [hh,Sym2.mem_iff] at hw
      exact hw.elim (fun h => h.symm ▸ ha.1) (fun h => h.symm ▸ ha.2)
    have hbox : z ∈ geometricBox (latticePoint (edgeAnchor e)) ((repairRadius A n : ℝ)-1) :=
      C.outerBox (show z ∈ C.B.annulus.outer.closedDisk from
        by obtain ⟨u,_,rfl⟩ := ho.1; exact ⟨u,rfl⟩)
    rcases hu with hu|hu
    · exact disjoint_left.mp (combed_outside_step_avoids_support hAdj hu) hz' hbox
    · have hz'' : z ∈ segment ℝ (latticePoint (K.encoding.point (K.G.dst f)))
          (latticePoint (K.encoding.point (K.G.src f))) := by
        rw [segment_symm]; exact hz'
      exact disjoint_left.mp (combed_outside_step_avoids_support (reverse_adj hAdj) hu) hz'' hbox

end
end Q23.Repair

#print axioms Q23.Repair.CombedProtectedGraph.localAnnulus
#print axioms Q23.Repair.CombedProtectedGraph.localAnnulus_edge_trace
#print axioms Q23.Repair.CombedProtectedGraph.undrawn_label_misses_open
