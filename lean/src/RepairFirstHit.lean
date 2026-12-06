import RepairLatticeSegments
import RepairDiskTopology

open Set

namespace Q23.Repair

/-- A hit by an actual path vertex yields its genuine open simple prefix. -/
theorem open_root_connection_of_vertex_hit (ω : Environment) (s : Vertex) (m : ℕ)
    (ρ : SAW s m) (C : EndpointLatticeCircle) (hopen : isOpenWalk ω ρ)
    (hhit : ∃ i : Fin (m+1), endpointVertexPoint (ρ.vertices i) ∈ C.disk.boundary) :
    endpointOpenRootConnection ω s C.disk := by
  obtain ⟨i, hi⟩ := hhit
  have him : i.val ≤ m := by have := i.isLt; omega
  refine ⟨i.val, sawPrefix ρ him, sawPrefix_open ω ρ him hopen, ?_⟩
  change endpointVertexPoint (ρ.vertices ((Fin.last i.val).castLE (by omega))) ∈ C.disk.boundary
  have heq : (Fin.last i.val).castLE (by omega : i.val + 1 ≤ m + 1) = i := Fin.ext rfl
  rw [heq]
  exact hi

/-- The closed disk is the disjoint union of its actual interior-parameter image
and boundary-parameter image; no separation assertion is used here. -/
private theorem jordan_closed_eq_open_union_boundary (D : JordanDisk) :
    D.closedDisk = D.openDisk ∪ D.boundary := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have hp : p.val.1 ^ 2 + p.val.2 ^ 2 ≤ 1 := p.property
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact Or.inl ⟨p, hlt, rfl⟩
    · exact Or.inr ⟨p, heq, rfl⟩
  · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact ⟨p, rfl⟩

/-- A genuine lattice path from inside to outside meets the boundary at one
of its original vertices, conditional only on openness of the Jordan interior. -/
theorem saw_vertex_hits_boundary_of_openDisk_isOpen (s : Vertex) (m : ℕ)
    (ρ : SAW s m) (C : EndpointLatticeCircle)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (hout : endpointVertexPoint (ρ.vertices (Fin.last m)) ∉ C.disk.closedDisk)
    (hD : IsOpen C.disk.openDisk) :
    ∃ i : Fin (m+1), endpointVertexPoint (ρ.vertices i) ∈ C.disk.boundary := by
  classical
  by_contra hhit
  have hnone : ∀ i : Fin (m+1), endpointVertexPoint (ρ.vertices i) ∉ C.disk.boundary := by
    simpa only [not_exists] using hhit
  have hclosed := C.disk.closedDisk_isClosed
  have hsub : C.disk.openDisk ⊆ C.disk.closedDisk := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨p, rfl⟩
  have hdis : Disjoint C.disk.openDisk C.disk.closedDiskᶜ := by
    apply Set.disjoint_left.mpr
    intro p hp hpc
    exact hpc (hsub hp)
  have hind : ∀ i : Fin (m+1), endpointVertexPoint (ρ.vertices i) ∈ C.disk.openDisk := by
    intro i
    induction i using Fin.induction with
    | zero => simpa only [ρ.start] using hs
    | succ j ih =>
      let a := endpointVertexPoint (ρ.vertices j.castSucc)
      let b := endpointVertexPoint (ρ.vertices j.succ)
      have ha : a ∈ C.disk.openDisk := ih
      have hseg : segment ℝ a b ⊆ C.disk.openDisk ∪ C.disk.closedDiskᶜ := by
        intro p hp
        by_cases hpclosed : p ∈ C.disk.closedDisk
        · have hp' : p ∈ C.disk.openDisk ∨ p ∈ C.disk.boundary := by
            simpa only [jordan_closed_eq_open_union_boundary, Set.mem_union] using hpclosed
          rcases hp' with hp' | hp'
          · exact Or.inl hp'
          · have hends := segment_circle_hit_endpoint C _ _ (ρ.adjacent j) p hp hp'
            exact (hends.elim (hnone j.castSucc) (hnone j.succ)).elim
        · exact Or.inr hpclosed
      have hsegment : segment ℝ a b ⊆ C.disk.openDisk :=
        (convex_segment a b).isPreconnected.subset_left_of_subset_union hD
          hclosed.isOpen_compl hdis hseg ⟨a, left_mem_segment ℝ a b, ha⟩
      exact hsegment (right_mem_segment ℝ a b)
  exact hout (hsub (hind (Fin.last m)))

/-- The least boundary vertex is the first hit, and all earlier vertices of
this same path are strictly inside. -/
theorem saw_first_boundary_vertex_of_openDisk_isOpen (s : Vertex) (m : ℕ)
    (ρ : SAW s m) (C : EndpointLatticeCircle)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (hout : endpointVertexPoint (ρ.vertices (Fin.last m)) ∉ C.disk.closedDisk)
    (hD : IsOpen C.disk.openDisk) :
    ∃ i : Fin (m+1), endpointVertexPoint (ρ.vertices i) ∈ C.disk.boundary ∧
      ∀ j : Fin (m+1), j.val < i.val → endpointVertexPoint (ρ.vertices j) ∈ C.disk.openDisk := by
  classical
  let P : ℕ → Prop := fun k => ∃ hk : k < m+1,
    endpointVertexPoint (ρ.vertices ⟨k, hk⟩) ∈ C.disk.boundary
  have hex : ∃ k, P k := by
    obtain ⟨i, hi⟩ := saw_vertex_hits_boundary_of_openDisk_isOpen s m ρ C hs hout hD
    exact ⟨i.val, i.isLt, hi⟩
  let i : Fin (m+1) := ⟨Nat.find hex, (Nat.find_spec hex).choose⟩
  refine ⟨i, (Nat.find_spec hex).choose_spec, ?_⟩
  intro j hj
  have hnotboundary : endpointVertexPoint (ρ.vertices j) ∉ C.disk.boundary := by
    intro hjb
    have hjnot : ¬ P j.val := Nat.find_min hex hj
    exact hjnot ⟨j.isLt, hjb⟩
  by_contra hnotinside
  have hjout : endpointVertexPoint (ρ.vertices j) ∉ C.disk.closedDisk := by
    intro hc
    have hc' : endpointVertexPoint (ρ.vertices j) ∈ C.disk.openDisk ∨
        endpointVertexPoint (ρ.vertices j) ∈ C.disk.boundary := by
      simpa only [jordan_closed_eq_open_union_boundary, Set.mem_union] using hc
    exact hc'.elim hnotinside hnotboundary
  have hjle : j.val ≤ m := by have := j.isLt; omega
  let π := sawPrefix ρ hjle
  have hpout : endpointVertexPoint (π.vertices (Fin.last j.val)) ∉ C.disk.closedDisk := by
    change endpointVertexPoint (ρ.vertices ((Fin.last j.val).castLE (by omega))) ∉ C.disk.closedDisk
    have heq : (Fin.last j.val).castLE (by omega : j.val + 1 ≤ m + 1) = j := Fin.ext rfl
    rwa [heq]
  obtain ⟨k, hk⟩ := saw_vertex_hits_boundary_of_openDisk_isOpen s j.val π C hs hpout hD
  let k' : Fin (m+1) := k.castLE (by omega)
  have hk' : endpointVertexPoint (ρ.vertices k') ∈ C.disk.boundary := hk
  have hklt : k'.val < i.val := by
    have hkle : k.val ≤ j.val := by have := k.isLt; omega
    dsimp [k']
    omega
  have hknot : ¬ P k'.val := Nat.find_min hex hklt
  exact hknot ⟨k'.isLt, hk'⟩

/-- The complete polygonal trace touches the actual circle boundary. -/
theorem saw_trace_hits_boundary_of_openDisk_isOpen (s : Vertex) (m : ℕ)
    (ρ : SAW s m) (C : EndpointLatticeCircle)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (hout : endpointVertexPoint (ρ.vertices (Fin.last m)) ∉ C.disk.closedDisk)
    (hD : IsOpen C.disk.openDisk) :
    (endpointWalkTrace ρ ∩ C.disk.boundary).Nonempty := by
  obtain ⟨i, hi⟩ := saw_vertex_hits_boundary_of_openDisk_isOpen s m ρ C hs hout hD
  refine ⟨endpointVertexPoint (ρ.vertices i), ?_, hi⟩
  left
  refine ⟨i, by omega, by have := i.isLt; omega, rfl⟩

/-- Once the true Jordan open-disk image is known open, the rest of first-hit
uses compactness, straight lattice incidence, and an actual open SAW prefix. -/
theorem open_path_first_hit_circle_of_openDisk_isOpen (ω : Environment) (s : Vertex) (m : ℕ)
    (ρ : SAW s m) (C : EndpointLatticeCircle) (hopen : isOpenWalk ω ρ)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (hout : endpointVertexPoint (ρ.vertices (Fin.last m)) ∉ C.disk.closedDisk)
    (hD : IsOpen C.disk.openDisk) : endpointOpenRootConnection ω s C.disk := by
  obtain ⟨i, hi, _⟩ := saw_first_boundary_vertex_of_openDisk_isOpen s m ρ C hs hout hD
  exact open_root_connection_of_vertex_hit ω s m ρ C hopen ⟨i, hi⟩

/-- Deterministic first-hit part of §4.2: an actual open lattice path from the
strict inside to the outside of a true physical lattice circle has an open
rooted prefix ending on that circle. This has no infinitude/probability premise;
planar separation and the straight lattice-circle incidence must be proved. -/
theorem open_path_first_hit_circle (ω : Environment) (s : Vertex) (m : ℕ)
    (ρ : SAW s m) (C : EndpointLatticeCircle) (hopen : isOpenWalk ω ρ)
    (hs : endpointVertexPoint s ∈ C.disk.openDisk)
    (hout : endpointVertexPoint (ρ.vertices (Fin.last m)) ∉ C.disk.closedDisk) :
    endpointOpenRootConnection ω s C.disk := by
  exact open_path_first_hit_circle_of_openDisk_isOpen ω s m ρ C hopen hs hout
    C.disk.openDisk_isOpen

end Q23.Repair

#print axioms Q23.Repair.open_root_connection_of_vertex_hit
#print axioms Q23.Repair.saw_vertex_hits_boundary_of_openDisk_isOpen
#print axioms Q23.Repair.saw_first_boundary_vertex_of_openDisk_isOpen
#print axioms Q23.Repair.saw_trace_hits_boundary_of_openDisk_isOpen
#print axioms Q23.Repair.open_path_first_hit_circle_of_openDisk_isOpen
#print axioms Q23.Repair.open_path_first_hit_circle
