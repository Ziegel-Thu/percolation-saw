import RepairCombingCutArcGraphSystem

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace PlanePolylineLabelling
variable {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)

def BandVertex (B D : JordanDisk) :=
  {v : V // eucl (P.point v) ∈ closedAnnulus B D}

abbrev BandEdge (B D : JordanDisk) := (P.closedBandGraph B D).edgeSet

def capSupport {s t : V} (p : H.Walk s s) (q : H.Walk t t) (c : Bool) : Set V :=
  if c then {v | v ∈ q.support} else {v | v ∈ p.support}

abbrev CappedBandEdge (B D : JordanDisk) {s t : V} (p : H.Walk s s) (q : H.Walk t t) :=
  P.BandEdge B D ⊕ (Σ c : Bool, {v // v ∈ capSupport p q c})

private theorem bandEdge_out_adj {B D : JordanDisk} (e : P.BandEdge B D) :
    (P.closedBandGraph B D).Adj e.val.out.1 e.val.out.2 := by
  rw [← SimpleGraph.mem_edgeSet,Sym2.mk,e.val.out_eq]
  exact e.property

noncomputable def bandEndpoints {B D : JordanDisk} (R : PolylineEmbedded P) (e : P.BandEdge B D) :
    P.BandVertex B D × P.BandVertex B D := by
  have h := P.bandEdge_out_adj e
  exact ⟨⟨e.val.out.1,h.2 ⟨_,(R.arc h.1).left_mem,rfl⟩⟩,
    ⟨e.val.out.2,h.2 ⟨_,(R.arc h.1).right_mem,rfl⟩⟩⟩

end PlanePolylineLabelling

namespace DrawnBandCapFans
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable {s t : V} {p : H.Walk s s} {q : H.Walk t t} {D B : JordanDisk}
variable (A : DrawnBandCapFans P p q D B)
local notation "BV" => P.BandVertex B D
local notation "BE" => P.CappedBandEdge B D p q
local notation "tip" => (fun x : V => eucl (P.point x))

def fanRegion (D B : JordanDisk) (c : Bool) : Set Q23.Repair.Plane :=
  if c then B.closedDiskᶜ else D.openDisk

noncomputable def fan (c : Bool) :
    OpenRegionSpokes (fanRegion D B c) (fun x : {v // v ∈ PlanePolylineLabelling.capSupport p q c} => tip x.val) :=
  match c with
  | false => A.inner.toOpenRegion
  | true => A.outer

theorem fan_hits_band (c : Bool) (x : {v // v ∈ PlanePolylineLabelling.capSupport p q c}) (t' : UnitInterval) :
    (A.fan c).arc x t' ∈ closedAnnulus B D ↔ t' = intervalOne := by
  cases c
  · exact A.inner_meets_band x t'
  · exact A.outer_meets_band x t'

include A in
theorem capTip_mem_band (c : Bool) (x : {v // v ∈ PlanePolylineLabelling.capSupport p q c}) :
    tip x.val ∈ closedAnnulus B D := by
  have h := (A.fan_hits_band c x intervalOne).mpr rfl
  rwa [(A.fan c).finish] at h

private theorem center_outside_band (c : Bool) : (A.fan c).center ∉ closedAnnulus B D := by
  cases c <;> intro h
  · exact h.2 (A.fan false).center_mem
  · exact (A.fan true).center_mem h.1

private theorem centers_distinct (nest : D.closedDisk ⊆ B.openDisk) :
    (A.fan false).center ≠ (A.fan true).center := by
  intro h
  have inD : (A.fan false).center ∈ D.openDisk := (A.fan false).center_mem
  have inB : (A.fan false).center ∈ B.closedDisk := by
    rw [← B.closure_openDisk]
    apply subset_closure
    apply nest
    rw [← D.closure_openDisk]
    exact subset_closure inD
  exact (A.fan true).center_mem (h ▸ inB)

noncomputable def vertexPoint : BV ⊕ Bool → E
  | .inl x => P.point x.val
  | .inr c => Q23.External.planeHomeomorph.symm (A.fan c).center

private theorem vertexPoint_cap (c : Bool) : eucl (A.vertexPoint (.inr c)) = (A.fan c).center :=
  Q23.External.planeHomeomorph.apply_symm_apply _

theorem vertexPoint_injective (R : PolylineEmbedded P) (nest : D.closedDisk ⊆ B.openDisk) :
    Function.Injective A.vertexPoint := by
  rintro (x|c) (y|d) h
  · exact congrArg Sum.inl (Subtype.ext (R.inj h))
  · have h' := congrArg (fun z => eucl z) h
    change tip x.val = eucl (A.vertexPoint (.inr d)) at h'
    rw [A.vertexPoint_cap] at h'
    exact (A.center_outside_band d (h' ▸ x.property)).elim
  · have h' := congrArg (fun z => eucl z) h.symm
    change tip y.val = eucl (A.vertexPoint (.inr c)) at h'
    rw [A.vertexPoint_cap] at h'
    exact (A.center_outside_band c (h' ▸ y.property)).elim
  · have h' := congrArg (fun z => eucl z) h
    rw [A.vertexPoint_cap,A.vertexPoint_cap] at h'
    cases c <;> cases d <;> try rfl
    · exact (A.centers_distinct nest h').elim
    · exact (A.centers_distinct nest h'.symm).elim

noncomputable def source (R : PolylineEmbedded P) : BE → BV ⊕ Bool
  | .inl e => .inl (P.bandEndpoints R e).1
  | .inr ⟨c,_⟩ => .inr c

noncomputable def target (R : PolylineEmbedded P) : BE → BV ⊕ Bool
  | .inl e => .inl (P.bandEndpoints R e).2
  | .inr ⟨c,x⟩ => .inl ⟨x.val,A.capTip_mem_band c x⟩

noncomputable def edgeCurve : BE → Set E
  | .inl e => cover (P.pieces e.val.out.1 e.val.out.2)
  | .inr ⟨c,x⟩ => Q23.External.planeHomeomorph.symm '' Set.range ((A.fan c).arc x)

private theorem isArc (R : PolylineEmbedded P) (e : BE) :
    IsArcBetween (A.edgeCurve e) (A.vertexPoint (source R e)) (A.vertexPoint (A.target R e)) := by
  rcases e with e|⟨c,x⟩
  · exact R.arc (P.bandEdge_out_adj e).1
  · have h := (A.fan c).arcRange_isArcBetween x
    rw [Q23.External.planeHomeomorph.symm_apply_apply] at h
    exact h

private theorem old_curve_in_band (e : P.BandEdge B D) :
    eucl '' A.edgeCurve (.inl e) ⊆ closedAnnulus B D :=
  (P.bandEdge_out_adj e).2

private theorem cap_curve_witness {c} {x : {v // v ∈ PlanePolylineLabelling.capSupport p q c}} {y : E}
    (h : y ∈ A.edgeCurve (.inr ⟨c,x⟩)) :
    ∃ t', (A.fan c).arc x t' = eucl y := by
  obtain ⟨_,⟨t',rfl⟩,rfl⟩ := h
  exact ⟨t',(Q23.External.planeHomeomorph.apply_symm_apply _).symm⟩

private theorem cap_tip_of_band {c} {x : {v // v ∈ PlanePolylineLabelling.capSupport p q c}} {y : E}
    (h : y ∈ A.edgeCurve (.inr ⟨c,x⟩)) (band : eucl y ∈ closedAnnulus B D) :
    y = P.point x.val := by
  obtain ⟨t',he⟩ := A.cap_curve_witness h
  have ht : t' = intervalOne := (A.fan_hits_band c x t').mp (he.symm ▸ band)
  rw [ht,(A.fan c).finish] at he
  exact Q23.External.planeHomeomorph.injective he.symm

private theorem cap_arc_distinct {c d : Bool} (ne : c ≠ d)
    (x : {v // v ∈ PlanePolylineLabelling.capSupport p q c})
    (y : {v // v ∈ PlanePolylineLabelling.capSupport p q d}) (t' u' : UnitInterval) :
    (A.fan c).arc x t' ≠ (A.fan d).arc y u' := by
  cases c <;> cases d
  · exact (ne rfl).elim
  · exact A.capArcs_disjoint x y t' u'
  · exact (A.capArcs_disjoint y x u' t').symm
  · exact (ne rfl).elim

private theorem onlyVertices (R : PolylineEmbedded P) (e : BE) (v : BV ⊕ Bool)
    (h : A.vertexPoint v ∈ A.edgeCurve e) :
    v = source R e ∨ v = A.target R e := by
  rcases e with e|⟨c,x⟩ <;> rcases v with v|d
  · exact (R.vertexOnly (P.bandEdge_out_adj e).1 h).imp
      (fun h => congrArg Sum.inl (Subtype.ext h)) (fun h => congrArg Sum.inl (Subtype.ext h))
  · exact (A.center_outside_band d
      (A.vertexPoint_cap d ▸ A.old_curve_in_band e ⟨_,h,rfl⟩)).elim
  · exact Or.inr (congrArg Sum.inl (Subtype.ext (R.inj (A.cap_tip_of_band h v.property))))
  · obtain ⟨t',h⟩ := A.cap_curve_witness h
    rw [A.vertexPoint_cap] at h
    by_cases ne : c = d
    · exact Or.inl (congrArg Sum.inr ne.symm)
    · have hit : {v // v ∈ PlanePolylineLabelling.capSupport p q d} := by
        cases d
        · exact ⟨s,p.start_mem_support⟩
        · exact ⟨t,q.start_mem_support⟩
      exact (A.cap_arc_distinct ne x hit t' intervalZero (h.trans ((A.fan d).start hit).symm)).elim

private theorem crossing (R : PolylineEmbedded P) {e f : BE} (ne : e ≠ f) {y : E}
    (he : y ∈ A.edgeCurve e) (hf : y ∈ A.edgeCurve f) :
    ∃ v, y = A.vertexPoint v ∧ (v = source R e ∨ v = A.target R e) ∧
      (v = source R f ∨ v = A.target R f) := by
  rcases e with e|⟨c,x⟩ <;> rcases f with f|⟨d,z⟩
  · have neq : s(e.val.out.1,e.val.out.2) ≠ s(f.val.out.1,f.val.out.2) := by
      intro h
      rw [Sym2.mk,Sym2.mk,e.val.out_eq,f.val.out_eq] at h
      exact ne (congrArg Sum.inl (Subtype.ext h))
    rcases R.overlap (P.bandEdge_out_adj e).1 (P.bandEdge_out_adj f).1 neq he hf with hy|hy
    · let v := source R (.inl e : BE)
      exact ⟨v,hy,Or.inl rfl,A.onlyVertices R (.inl f) v (Eq.mp (congrArg (fun x : E => x ∈ A.edgeCurve (.inl f)) (show y = A.vertexPoint v from hy)) hf)⟩
    · let v := A.target R (.inl e : BE)
      exact ⟨v,hy,Or.inr rfl,A.onlyVertices R (.inl f) v (Eq.mp (congrArg (fun x : E => x ∈ A.edgeCurve (.inl f)) (show y = A.vertexPoint v from hy)) hf)⟩
  · have yy := A.cap_tip_of_band hf (A.old_curve_in_band e ⟨_,he,rfl⟩)
    let v := A.target R (.inr ⟨d,z⟩ : BE)
    exact ⟨v,yy,A.onlyVertices R (.inl e) v (Eq.mp (congrArg (fun x : E => x ∈ A.edgeCurve (.inl e)) (show y = A.vertexPoint v from yy)) he),Or.inr rfl⟩
  · have yy := A.cap_tip_of_band he (A.old_curve_in_band f ⟨_,hf,rfl⟩)
    let v := A.target R (.inr ⟨c,x⟩ : BE)
    exact ⟨v,yy,Or.inr rfl,A.onlyVertices R (.inl f) v (Eq.mp (congrArg (fun x : E => x ∈ A.edgeCurve (.inl f)) (show y = A.vertexPoint v from yy)) hf)⟩
  · obtain ⟨s',hs'⟩ := A.cap_curve_witness he
    obtain ⟨t',ht'⟩ := A.cap_curve_witness hf
    by_cases cd : c = d
    · subst d
      have nx : x ≠ z := fun h => ne (h ▸ rfl)
      have co := (A.fan c).only_common_center nx s' t' (hs'.trans ht'.symm)
      have cc : y = A.vertexPoint (.inr c) := by
        apply Q23.External.planeHomeomorph.injective
        rw [A.vertexPoint_cap,← hs',co.1,(A.fan c).start]
      exact ⟨.inr c,cc,Or.inl rfl,Or.inl rfl⟩
    · exact (A.cap_arc_distinct cd x z s' t' (hs'.trans ht'.symm)).elim

/-- The capped drawing contains exactly the kept in-band edges and
the two disjoint cap fans. Its vertex type deletes all old vertices
outside this one band. -/
noncomputable def realCappedBand (R : PolylineEmbedded P) (nest : D.closedDisk ⊆ B.openDisk) :
    ArcGraphSystem (BV ⊕ Bool) BE where
  point := A.vertexPoint
  injective := A.vertexPoint_injective R nest
  src := source R
  dst := A.target R
  curve := A.edgeCurve
  arc := A.isArc R
  only_vertices := A.onlyVertices R
  crossing := fun _ _ ne _ he hf => A.crossing R ne he hf

theorem realCappedBand_isDrawing (R : PolylineEmbedded P) (nest : D.closedDisk ⊆ B.openDisk) :
    Graph.IsDrawing (A.realCappedBand R nest).graph (A.realCappedBand R nest).drawing :=
  (A.realCappedBand R nest).isDrawing

end DrawnBandCapFans
end Q23.Repair
#print axioms Q23.Repair.DrawnBandCapFans.realCappedBand_isDrawing

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
namespace DrawnBandCapFans
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable {s t : V} {p : H.Walk s s} {q : H.Walk t t} {D B : JordanDisk}
variable (A : DrawnBandCapFans P p q D B)
local notation "BV" => P.BandVertex B D
local notation "BE" => P.CappedBandEdge B D p q

def forgetActive : BV ⊕ Bool → V ⊕ Bool
  | .inl v => .inl v.val
  | .inr c => .inr c

theorem cappedAdj_endpoints (R : PolylineEmbedded P) (e : BE) :
    (P.cappedBandGraph B D {v | v ∈ p.support} {v | v ∈ q.support}).Adj
      (forgetActive (source R e)) (forgetActive (A.target R e)) := by
  rcases e with e|⟨c,x⟩
  · exact P.bandEdge_out_adj e
  · exact x.property

/-- The graph underlying the physical capped embedding is precisely
the combinatorial capped band used by the radius proof. -/
theorem cappedAdj_iff_endpoints (R : PolylineEmbedded P) (x y : BV ⊕ Bool) :
    (P.cappedBandGraph B D {v | v ∈ p.support} {v | v ∈ q.support}).Adj
      (forgetActive x) (forgetActive y) ↔
      ∃ e : BE, (source R e = x ∧ A.target R e = y) ∨
          (source R e = y ∧ A.target R e = x) := by
  constructor
  · rintro h
    rcases x with x|c <;> rcases y with y|d
    · have old : (P.closedBandGraph B D).Adj x.val y.val := h
      let e : P.BandEdge B D := ⟨s(x.val,y.val),by rw [SimpleGraph.mem_edgeSet]; exact old⟩
      have hh : s(e.val.out.1,e.val.out.2) = s(x.val,y.val) := by
        rw [Sym2.mk,e.val.out_eq]
      refine ⟨.inl e,(Sym2.eq_iff.mp hh).imp ?_ ?_⟩
      · exact fun w => ⟨congrArg Sum.inl (Subtype.ext w.1),congrArg Sum.inl (Subtype.ext w.2)⟩
      · exact fun w => ⟨congrArg Sum.inl (Subtype.ext w.1),congrArg Sum.inl (Subtype.ext w.2)⟩
    · let z : {v // v ∈ PlanePolylineLabelling.capSupport p q d} := ⟨x.val,h⟩
      exact ⟨.inr ⟨d,z⟩,Or.inr ⟨rfl,congrArg Sum.inl (Subtype.ext rfl)⟩⟩
    · let z : {v // v ∈ PlanePolylineLabelling.capSupport p q c} := ⟨y.val,h⟩
      exact ⟨.inr ⟨c,z⟩,Or.inl ⟨rfl,congrArg Sum.inl (Subtype.ext rfl)⟩⟩
    · exact h.elim
  · rintro ⟨e,h|h⟩
    · exact h.1 ▸ h.2 ▸ A.cappedAdj_endpoints R e
    · exact h.2 ▸ h.1 ▸ (A.cappedAdj_endpoints R e).symm

theorem edge_noloop (R : PolylineEmbedded P) (e : BE) :
    source R e ≠ A.target R e := by
  intro h
  have he : forgetActive (source R e) = forgetActive (A.target R e) :=
    congrArg (fun z : BV ⊕ Bool => forgetActive z) h
  exact (A.cappedAdj_endpoints R e).ne he

theorem edge_unique_of_endpoints (R : PolylineEmbedded P) (e f : BE)
    (h : (source R e = source R f ∧ A.target R e = A.target R f) ∨
      (source R e = A.target R f ∧ A.target R e = source R f)) : e = f := by
  rcases e with e|⟨c,x⟩ <;> rcases f with f|⟨d,z⟩
  · have eOut : s(e.val.out.1,e.val.out.2) = e.val := by rw [Sym2.mk,e.val.out_eq]
    have fOut : s(f.val.out.1,f.val.out.2) = f.val := by rw [Sym2.mk,f.val.out_eq]
    have eq : e.val = f.val := by
      rw [← eOut,← fOut]
      apply Sym2.eq_iff.mpr
      exact h.imp (fun z => ⟨congrArg Subtype.val (Sum.inl.inj z.1),
        congrArg Subtype.val (Sum.inl.inj z.2)⟩)
        (fun z => ⟨congrArg Subtype.val (Sum.inl.inj z.1),congrArg Subtype.val (Sum.inl.inj z.2)⟩)
    exact congrArg Sum.inl (Subtype.ext eq)
  · rcases h with h|h
    · have t : Sum.inl (P.bandEndpoints R e).1 = (Sum.inr d : BV ⊕ Bool) := h.1
      cases t
    · have t : Sum.inl (P.bandEndpoints R e).2 = (Sum.inr d : BV ⊕ Bool) := h.2
      cases t
  · rcases h with h|h
    · have t : (Sum.inr c : BV ⊕ Bool) = Sum.inl (P.bandEndpoints R f).1 := h.1
      cases t
    · have t : (Sum.inr c : BV ⊕ Bool) = Sum.inl (P.bandEndpoints R f).2 := h.1
      cases t
  · rcases h with h|h
    · have eq : c = d := Sum.inr.inj h.1
      subst d
      have h' : (⟨x.val,A.capTip_mem_band c x⟩ : BV) = ⟨z.val,A.capTip_mem_band c z⟩ :=
        Sum.inl.inj h.2
      have hz : x = z := Subtype.ext (congrArg (fun v : BV => v.val) h')
      subst z
      rfl
    · have t : (Sum.inr c : BV ⊕ Bool) = Sum.inl ⟨z.val,A.capTip_mem_band d z⟩ := h.1
      cases t

end DrawnBandCapFans
end Q23.Repair
#print axioms Q23.Repair.DrawnBandCapFans.cappedAdj_iff_endpoints
#print axioms Q23.Repair.DrawnBandCapFans.edge_unique_of_endpoints
