import RepairCombingCutRiverBound

open Set
namespace Q23.Repair

/-- A wholly local drawn path avoiding all vertices of a Jordan circle lies
on one open side as a whole point set. There is no hidden assumption that
the witness on that side is itself a graph vertex. -/
theorem EmbeddedJordanCycle.pathImage_one_side_of_no_contact
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (P : GraphPath G) (hl : P.edgeSet ⊆ d.localEdges)
    (h : Disjoint P.vertexSet J.cycle.vertexSet) :
    d.pathImage P ⊆ J.disk.openDisk ∨ d.pathImage P ⊆ J.disk.closedDiskᶜ := by
  have H := J.path_interval_one_side P 0 (Fin.last P.length)
    (fun k _ _ hk => Set.disjoint_left.mp h ⟨k,rfl⟩ hk)
    (fun k _ _ => hl ⟨k,rfl⟩)
  have lift (U : Set Plane)
      (hv : ∀ i : Fin (P.length+1), 0 ≤ i.val → i.val ≤ P.length →
        d.vertexPoint (P.vertex i) ∈ U)
      (he : ∀ (k : Fin P.length) (hk : 0 ≤ k.val) (hk' : k.val < P.length),
        range (d.edgeArc (P.edge k) (hl ⟨k,rfl⟩)) ⊆ U) : d.pathImage P ⊆ U := by
    intro x hx
    rcases hx with ⟨_,⟨j,rfl⟩,rfl⟩ | hx
    · exact hv j (Nat.zero_le _) (Nat.le_of_lt_succ j.isLt)
    · obtain ⟨e,he'⟩ := mem_iUnion.mp hx
      have hh : ∃ (_ : e ∈ P.edgeSet), x ∈ d.edgeImage e := mem_iUnion.mp he'
      obtain ⟨⟨j,rfl⟩,h⟩ := hh
      obtain ⟨he'',h⟩ := mem_iUnion.mp h
      exact he j (Nat.zero_le _) j.isLt h
  exact H.imp (fun h => lift _ h.1 h.2) (fun h => lift _ h.1 h.2)

theorem EmbeddedJordanCycle.path_has_contact_of_points_opposite
    {G : FiniteMultigraph} {d : LocalDrawing G} (J : EmbeddedJordanCycle d)
    (P : GraphPath G) (hl : P.edgeSet ⊆ d.localEdges) {u v : Plane}
    (hu : u ∈ d.pathImage P) (hv : v ∈ d.pathImage P)
    (hinside : u ∈ J.disk.openDisk) (houtside : v ∉ J.disk.closedDisk) :
    (P.vertexSet ∩ J.cycle.vertexSet).Nonempty := by
  by_contra hn
  have hdis : Disjoint P.vertexSet J.cycle.vertexSet :=
    Set.disjoint_left.mpr fun w hp hj => hn ⟨w,hp,hj⟩
  rcases J.pathImage_one_side_of_no_contact P hl hdis with h | h
  · exact houtside (combing_openDisk_subset_closedDisk _ (h hv))
  · exact h hu (combing_openDisk_subset_closedDisk _ hinside)

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s) (hw : 4 ≤ a) (S : GraphCycle G)

local notation "O" => R.circle (R.toWeakRailedAnnulus.trimOuterIndex 1 hw)
local notation "I" => R.circle (R.toWeakRailedAnnulus.trimInnerIndex 1 hw)
local notation "d" => A.drawing

/-- An outer cap hitting the deep closed trim meets every shallower work
row of the appropriate range at an actual vertex. The deep hit may be in
the relative interior of an original edge. -/
theorem AnnularActivePiece.outer_cap_meets_row_of_deep_hit
    (P : AnnularActivePiece R hw S)
    (hstart : (P.val.path S).start ∈ (O).cycle.vertexSet)
    (b : ℕ) (hb : 2*b+2 ≤ a) (j : Fin a) (hj : 1 < j.val) (hjb : j.val < b)
    (hit : ((d).pathInterior (P.val.path S) ∩ R.toWeakRailedAnnulus.trimClosed b hb).Nonempty) :
    ((P.val.path S).vertexSet ∩ (R.circle j).cycle.vertexSet).Nonempty := by
  let P' := P.val.path S
  obtain ⟨z,hzp,hzb⟩ := hit
  have hs := ((O).mem_boundary_iff_vertex P'.start).mpr hstart
  rw [(O).disk.boundary_eq_closed_sdiff_open] at hs
  have h' : (d).vertexPoint P'.start ∉ (R.circle j).disk.closedDisk :=
    fun h => hs.2 (R.nested _ _ hj h)
  have hzj := R.nested j (R.toWeakRailedAnnulus.trimOuterIndex b hb) hjb hzb.1
  exact (R.circle j).path_has_contact_of_points_opposite P' (P.geometry R hw S).1 hzp.1
    (Or.inl ⟨P'.start,⟨0,rfl⟩,rfl⟩) hzj h'

/-- The analogous actual-vertex contact for an inner cap, measured from
the other work boundary. -/
theorem AnnularActivePiece.inner_cap_meets_row_of_deep_hit
    (P : AnnularActivePiece R hw S)
    (hstart : (P.val.path S).start ∈ (I).cycle.vertexSet)
    (b : ℕ) (hb : 2*b+2 ≤ a) (j : Fin a) (hj : j.val < a-2)
    (hjb : (R.toWeakRailedAnnulus.trimInnerIndex b hb).val < j.val)
    (hit : ((d).pathInterior (P.val.path S) ∩ R.toWeakRailedAnnulus.trimClosed b hb).Nonempty) :
    ((P.val.path S).vertexSet ∩ (R.circle j).cycle.vertexSet).Nonempty := by
  let P' := P.val.path S
  obtain ⟨z,hzp,hzb⟩ := hit
  have hs := ((I).mem_boundary_iff_vertex P'.start).mpr hstart
  rw [(I).disk.boundary_eq_closed_sdiff_open] at hs
  have hj' : j.val < (R.toWeakRailedAnnulus.trimInnerIndex 1 hw).val := by
    dsimp [WeakRailedAnnulus.trimInnerIndex]
    omega
  have h' : (d).vertexPoint P'.start ∈ (R.circle j).disk.openDisk :=
    R.nested _ _ hj' hs.1
  have hzj : z ∉ (R.circle j).disk.closedDisk :=
    fun h => hzb.2 (R.nested _ _ hjb h)
  exact (R.circle j).path_has_contact_of_points_opposite P' (P.geometry R hw S).1
    (Or.inl ⟨P'.start,⟨0,rfl⟩,rfl⟩) hzp.1 h' hzj

#print axioms EmbeddedJordanCycle.path_has_contact_of_points_opposite
#print axioms AnnularActivePiece.outer_cap_meets_row_of_deep_hit
#print axioms AnnularActivePiece.inner_cap_meets_row_of_deep_hit
end Q23.Repair
