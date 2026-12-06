import RepairCombingCutTerminalBands

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

namespace JordanDisk
def strictSide (D : JordanDisk) (inside : Bool) : Set Q23.Repair.Plane :=
  if inside then D.openDisk else D.closedDiskᶜ

def closedSide (D : JordanDisk) (inside : Bool) : Set Q23.Repair.Plane :=
  if inside then D.closedDisk else D.openDiskᶜ

theorem strictSide_subset_closedSide (D : JordanDisk) (c : Bool) :
    D.strictSide c ⊆ D.closedSide c := by
  have h : D.openDisk ⊆ D.closedDisk := D.closure_openDisk ▸ subset_closure
  cases c
  · exact fun _ hx ho => hx (h ho)
  · exact h

theorem boundary_subset_closedSide (D : JordanDisk) (c : Bool) :
    D.boundary ⊆ D.closedSide c := by
  intro x h
  rw [D.boundary_eq_closed_sdiff_open] at h
  cases c
  · exact h.2
  · exact h.1

theorem strictSide_off_boundary (D : JordanDisk) (c : Bool) :
    Disjoint (D.strictSide c) D.boundary := by
  apply Set.disjoint_left.mpr
  intro x h hx
  rw [D.boundary_eq_closed_sdiff_open] at hx
  cases c
  · exact h hx.1
  · exact hx.2 h

theorem preconnected_in_strictSide (D : JordanDisk) (c : Bool)
    (W : Set Q23.Repair.Plane) (hW : IsPreconnected W)
    (dis : Disjoint W D.boundary) {x : Q23.Repair.Plane}
    (hx : x ∈ W) (hs : x ∈ D.strictSide c) : W ⊆ D.strictSide c := by
  cases c
  · exact D.connected_avoids_boundary_outside W hW dis ⟨x,hx,hs⟩
  · change W ⊆ D.openDisk
    rw [← D.connectedComponentIn_boundary_compl_of_openDisk hs]
    exact hW.subset_connectedComponentIn hx (Set.disjoint_left.mp dis)

theorem strict_of_closed_off_boundary (D : JordanDisk) (c : Bool)
    {x : Q23.Repair.Plane} (h : x ∈ D.closedSide c) (off : x ∉ D.boundary) :
    x ∈ D.strictSide c := by
  rw [D.boundary_eq_closed_sdiff_open] at off
  cases c
  · change x ∉ D.closedDisk
    exact fun hc => off ⟨hc,h⟩
  · change x ∈ D.openDisk
    by_contra hh
    exact off ⟨h,hh⟩

end JordanDisk

namespace PlanePolylineLabelling
variable {V : Type*} {H : SimpleGraph V} (P : PlanePolylineLabelling H)

def closedSideGraph (D : JordanDisk) (c : Bool) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ eucl '' cover (P.pieces u v) ⊆ D.closedSide c
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm,((P.reversal _ _).cover_eq).symm ▸ h.2⟩
  loopless.irrefl := fun _ h => H.loopless.irrefl _ h.1

end PlanePolylineLabelling

namespace PolylineEmbedded
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable (R : PolylineEmbedded P) {u x y : V}

private theorem arc_without_last_preconnected {C : Set E} {x y : E}
    (h : IsArcBetween C x y) : IsPreconnected (C \ {y}) := by
  obtain ⟨f,hc,hi,he,hx,hy⟩ := h
  have eq : C \ {y} = f '' Ico (0 : ℝ) 1 := by
    ext p
    constructor
    · rintro ⟨hp,hn⟩
      rw [← he] at hp
      obtain ⟨t,ht,rfl⟩ := hp
      exact ⟨t,⟨ht.1,lt_of_le_of_ne ht.2 (fun e => hn (by rw [e,hy]; trivial))⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      have ti : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
      exact ⟨he ▸ ⟨t,ti,rfl⟩,fun hn => (ne_of_lt ht.2)
        (hi ti (by simp) ((mem_singleton_iff.mp hn).trans hy.symm))⟩
  rw [eq]
  exact isPreconnected_Ico.image _ (hc.mono (fun _ z => ⟨z.1,z.2.le⟩))

include R in
theorem edge_closed_single_side (p : H.Walk u u) (pc : p.IsCycle) (D : JordanDisk) (dir : Bool)
    (bd : D.boundary = eucl '' cover (P.walkPieces p)) (adj : H.Adj x y)
    (start : eucl (P.point x) ∈ D.strictSide dir) :
    eucl '' cover (P.pieces x y) ⊆ D.closedSide dir := by
  have hOff : x ∉ p.support := fun h =>
    Set.disjoint_left.mp (D.strictSide_off_boundary dir) start ((show eucl (P.point x) ∈ D.boundary from bd.symm ▸ ⟨_, R.point_in_walk_carrier_of_support p (Walk.not_nil_iff_lt_length.mp pc.not_nil) h, rfl⟩))
  let T := eucl '' (cover (P.pieces x y) \ {P.point y})
  have dis : Disjoint T D.boundary := by
    rw [bd]
    apply Disjoint.image _ Q23.External.planeHomeomorph.injective.injOn (subset_univ _) (subset_univ _)
    apply Set.disjoint_left.mpr
    rintro w ⟨hw,hn⟩ hsw
    obtain ⟨a,b,e,ha,hb,hp⟩ := PolylineEmbedded.walk_carrier_mem_support_edge p hsw
    have ne : s(x,y) ≠ s(a,b) := by
      intro eq
      rcases Sym2.eq_iff.mp eq with q|q
      · exact hOff (q.1.symm ▸ ha)
      · exact hOff (q.1.symm ▸ hb)
    rcases R.overlap adj e ne hw hp with eq|eq
    · have hx : eucl (P.point x) ∈ D.boundary := bd.symm ▸ ⟨_,eq ▸ hsw,rfl⟩
      exact Set.disjoint_left.mp (D.strictSide_off_boundary dir) start hx
    · exact hn (mem_singleton_iff.mpr eq)
  have hc : IsPreconnected T := (arc_without_last_preconnected (R.arc adj)).image _
    Q23.External.planeHomeomorph.continuous.continuousOn
  have hx : eucl (P.point x) ∈ T :=
    ⟨_,⟨(R.arc adj).left_mem,fun h => adj.ne (R.inj (mem_singleton_iff.mp h))⟩,rfl⟩
  have strict := D.preconnected_in_strictSide dir T hc dis hx start
  by_cases on : eucl (P.point y) ∈ D.boundary
  · rintro w ⟨v,hv,rfl⟩
    by_cases e : v = P.point y
    · exact e.symm ▸ D.boundary_subset_closedSide dir on
    · exact D.strictSide_subset_closedSide dir (strict ⟨_,⟨hv,fun h => e (mem_singleton_iff.mp h)⟩,rfl⟩)
  · have df : Disjoint (eucl '' cover (P.pieces x y)) D.boundary := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨v,hv,rfl⟩ h
      by_cases e : v = P.point y
      · exact on (e ▸ h)
      · exact Set.disjoint_left.mp dis ⟨v,⟨hv,e⟩,rfl⟩ h
    have pre : IsPreconnected (eucl '' cover (P.pieces x y)) := by
      obtain ⟨f,hf,hi,he,_,_⟩ := R.arc adj
      have hp : IsPreconnected (cover (P.pieces x y)) := by
        rw [← he]
        exact isPreconnected_Icc.image _ hf
      exact hp.image _ Q23.External.planeHomeomorph.continuous.continuousOn
    exact (D.preconnected_in_strictSide dir _ pre df ⟨_,(R.arc adj).left_mem,rfl⟩ start).trans
      (D.strictSide_subset_closedSide dir)

include R in
/-- Clip a true route on first touching the sole boundary cycle, or
retain its intended endpoint if no contact occurs. -/
theorem first_hit_in_closed_single_side (p : H.Walk u u) (pc : p.IsCycle)
    (D : JordanDisk) (dir : Bool) (bd : D.boundary = eucl '' cover (P.walkPieces p))
    (w : H.Walk x y) (start : eucl (P.point x) ∈ D.strictSide dir) :
    ∃ z, (z ∈ p.support ∨ z = y) ∧
      ∃ W : (P.closedSideGraph D dir).Walk x z, W.length ≤ w.length := by
  classical
  have pointOn (v : V) (h : eucl (P.point v) ∈ D.boundary) : v ∈ p.support := by
    rw [bd] at h
    obtain ⟨w,hw,e⟩ := h
    have eq := Q23.External.planeHomeomorph.injective e
    rw [eq] at hw
    obtain ⟨a,b,adj,ha,hb,hm⟩ := PolylineEmbedded.walk_carrier_mem_support_edge p hw
    exact (R.vertexOnly adj hm).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  induction w with
  | nil => exact ⟨_,Or.inr rfl,.nil,le_rfl⟩
  | @cons x v y edge w ih =>
    let s : (P.closedSideGraph D dir).Adj x v :=
      ⟨edge,R.edge_closed_single_side p pc D dir bd edge start⟩
    by_cases hit : v ∈ p.support
    · exact ⟨v,Or.inl hit,s.toWalk,by simp [Adj.toWalk]⟩
    · have vc : eucl (P.point v) ∈ D.closedSide dir := s.2 ⟨_,(R.arc edge).right_mem,rfl⟩
      have hv := D.strict_of_closed_off_boundary dir vc (fun h => hit (pointOn v h))
      obtain ⟨z,hz,W,hW⟩ := ih hv
      exact ⟨z,hz,W.cons s,by simpa using hW⟩

end PolylineEmbedded
end Q23.Repair
#print axioms Q23.Repair.PolylineEmbedded.edge_closed_single_side

#print axioms Q23.Repair.PolylineEmbedded.first_hit_in_closed_single_side
