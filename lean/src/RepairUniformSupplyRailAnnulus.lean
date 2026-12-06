import RepairUniformSupplyNestedRealization
import RepairDrawnPathArc

open Set
namespace Q23.Repair

/-- A genuinely drawn arc meeting the outer and inner boundaries once at its
ends stays in the actual closed annulus. No intermediate point is inferred
from a coarse sketch. -/
theorem uniformSupply_arc_in_closed_annulus {O I : JordanDisk}
    (hnest : I.closedDisk ⊆ O.openDisk) {a b : Plane} (f : Path a b)
    (ha : a ∈ O.boundary) (hb : b ∈ I.boundary)
    (hO : ∀ u : UnitInterval, f u ∈ O.boundary → u = 0)
    (hI : ∀ u : UnitInterval, f u ∈ I.boundary → u = 1) :
    range f ⊆ closedAnnulus O I := by
  have ha' := ha
  have hb' := hb
  rw [O.boundary_eq_closed_sdiff_open] at ha'
  rw [I.boundary_eq_closed_sdiff_open] at hb'
  have hbi := hnest hb'.1
  have hbi' : b ∈ O.closedDisk := by
    rw [← O.closure_openDisk]
    exact subset_closure hbi
  have hai : a ∉ I.closedDisk := fun hi => ha'.2 (hnest hi)
  have houter (u : UnitInterval) : f u ∈ O.closedDisk := by
    by_cases hu : u = 0
    · rw [hu,f.source]
      exact ha'.1
    · let S := f '' Ioi (0 : UnitInterval)
      have hpre : IsPreconnected S := isPreconnected_Ioi.image _ f.continuous.continuousOn
      have havoid : Disjoint S O.boundary := by
        apply disjoint_left.mpr
        rintro _ ⟨t,ht,rfl⟩ h
        exact (ne_of_gt ht) (hO t h)
      by_contra h
      have hpos : 0 < u := lt_of_le_of_ne u.property.1 (Ne.symm hu)
      exact O.connected_avoids_boundary_outside S hpre havoid ⟨f u,⟨u,hpos,rfl⟩,h⟩
        ⟨1,by change (0:ℝ) < 1; norm_num,f.target⟩ hbi'
  have hinner (u : UnitInterval) : f u ∉ I.openDisk := by
    by_cases hu : u = 1
    · rw [hu,f.target]
      exact hb'.2
    · let S := f '' Iio (1 : UnitInterval)
      have hpre : IsPreconnected S := isPreconnected_Iio.image _ f.continuous.continuousOn
      have havoid : Disjoint S I.boundary := by
        apply disjoint_left.mpr
        rintro _ ⟨t,ht,rfl⟩ h
        exact (ne_of_lt ht) (hI t h)
      have hout := I.connected_avoids_boundary_outside S hpre havoid
        ⟨a,⟨0,by change (0:ℝ) < 1; norm_num,f.source⟩,hai⟩
      intro h
      have hz : f u ∈ I.closedDisk := by rw [← I.closure_openDisk]; exact subset_closure h
      have hu' : u < (1 : UnitInterval) := lt_of_le_of_ne (show u ≤ 1 from u.property.2) hu
      exact hout ⟨u,hu',rfl⟩ hz
  rintro p ⟨u,rfl⟩
  exact ⟨houter u,hinner u⟩

/-- A true lattice rail, once its actual open graph trace meets each boundary
only at the named endpoint, automatically lies in the corresponding annulus. -/
theorem uniformSupply_rail_in_annulus {ω : Environment} {O I : JordanDisk}
    (hnest : I.closedDisk ⊆ O.openDisk) {s : Vertex} {n : ℕ} (P : SAW s n)
    (hp : isOpenWalk ω P) (hn : 0 < n)
    (ha : endpointVertexPoint s ∈ O.boundary)
    (hb : endpointVertexPoint (P.vertices (Fin.last n)) ∈ I.boundary)
    (hO : endpointWalkTrace P ∩ O.boundary ⊆ {endpointVertexPoint s})
    (hI : endpointWalkTrace P ∩ I.boundary ⊆ {endpointVertexPoint (P.vertices (Fin.last n))}) :
    endpointWalkTrace P ⊆ closedAnnulus O I := by
  obtain ⟨A,F,_,hF,_⟩ := uniformSupply_realize_open_pieces (ι := Unit) ω
    (fun _ => s) (fun _ => n) (fun _ => P) (fun _ => hp)
  let Q := F ()
  obtain ⟨hstart,hfinish,htrace,hvertices,_⟩ := hF ()
  have hpos : 0 < Q.length := by
    by_contra h
    have hz : Q.length = 0 := by omega
    have hj : Q.start = Q.finish := by
      apply congrArg Q.vertex
      apply Fin.ext
      simpa using hz.symm
    have he : s = P.vertices (Fin.last n) := hstart.symm.trans ((congrArg A.vertex hj).trans hfinish)
    have hh := congrArg Fin.val (P.injective (P.start.trans he))
    simp only [Fin.val_zero,Fin.val_last] at hh
    omega
  obtain ⟨f,hfinj,hftrace⟩ := A.drawing.drawn_path_arc Q hpos (by intro e _; trivial)
  have hsrc : A.drawing.vertexPoint Q.start = endpointVertexPoint s := by
    change latticePoint (A.vertex Q.start) = endpointVertexPoint s
    rw [hstart]
    rfl
  have htgt : A.drawing.vertexPoint Q.finish = endpointVertexPoint (P.vertices (Fin.last n)) := by
    change latticePoint (A.vertex Q.finish) = _
    rw [hfinish]
    rfl
  have hF : range f = endpointWalkTrace P := hftrace.trans htrace
  rw [← hF]
  apply uniformSupply_arc_in_closed_annulus hnest f (hsrc ▸ ha) (htgt ▸ hb)
  · intro u hu
    apply hfinj
    have hh := hO ⟨hF ▸ mem_range_self u,hu⟩
    exact hh.trans (hsrc.symm.trans f.source.symm)
  · intro u hu
    apply hfinj
    have hh := hI ⟨hF ▸ mem_range_self u,hu⟩
    exact hh.trans (htgt.symm.trans f.target.symm)

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_rail_in_annulus
