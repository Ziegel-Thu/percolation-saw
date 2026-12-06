import RepairUniformSupplyAssembly
import RepairUniformSupplyConnector
import RepairUniformSupplyCorridorSeparation

open Set

namespace Q23.Repair

theorem uniformSupply_site_unitEnd (x u : Vertex) (L : ℕ) (dir : Fin 2) :
    uniformSupplyCorridorEnd (uniformSupplySite L x u) L dir =
      uniformSupplySite L x (uniformSupplyUnitEnd u dir) := by
  fin_cases dir <;>
    simp [uniformSupplyCorridorEnd, uniformSupplySite, uniformSupplyUnitEnd] <;> ring

private theorem uniformSupply_endpoint_point_injective :
    Function.Injective endpointVertexPoint := by
  intro a b h
  have h₁ : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
  have h₂ : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

private theorem uniformSupply_open_le_closed (D : JordanDisk) :
    D.openDisk ⊆ D.closedDisk := by
  rintro _ ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

/-- A nontrivial segment meeting the whole closed Jordan disk at just one
of its ends has its contact on the boundary, not in the disk interior. -/
private theorem uniformSupply_segment_contact_boundary (D : JordanDisk) (p q : Plane)
    (hpq : p ≠ q) (hseg : segment ℝ p q ∩ D.closedDisk ⊆ {p})
    (hp : p ∈ D.closedDisk) : p ∈ D.boundary := by
  rw [D.boundary_eq_closed_sdiff_open]
  refine ⟨hp,?_⟩
  intro hpin
  have hq : q ∉ D.closedDisk := by
    intro hqc
    exact hpq ((hseg ⟨right_mem_segment ℝ _ _,hqc⟩).symm)
  have hd : Disjoint (segment ℝ p q) D.boundary := by
    apply Set.disjoint_left.mpr
    intro z hz hzb
    rw [D.boundary_eq_closed_sdiff_open] at hzb
    have he : z = p := hseg ⟨hz,hzb.1⟩
    exact hzb.2 (he.symm ▸ hpin)
  exact D.connected_avoids_boundary_outside _ (convex_segment _ _).isPreconnected hd
    ⟨q,right_mem_segment ℝ _ _,hq⟩ (left_mem_segment ℝ _ _) hp

/-- Both exact singletons in an actual nonempty corridor section are
genuine ports on the boundaries, not merely designated points in the disks. -/
theorem uniformSupply_section_ports_boundary {v : Vertex} {m : ℕ}
    (γ : SAW v m) (s t : Fin (m + 1)) (hst : s.val < t.val)
    (A B : JordanDisk)
    (hA : endpointWalkSection γ s.val t.val ∩ A.closedDisk =
      {endpointVertexPoint (γ.vertices s)})
    (hB : endpointWalkSection γ s.val t.val ∩ B.closedDisk =
      {endpointVertexPoint (γ.vertices t)}) :
    endpointVertexPoint (γ.vertices s) ∈ A.boundary ∧
      endpointVertexPoint (γ.vertices t) ∈ B.boundary := by
  let i : Fin m := ⟨s.val,by have := t.isLt; omega⟩
  let j : Fin m := ⟨t.val - 1,by have := t.isLt; omega⟩
  have hi : i.castSucc = s := Fin.ext rfl
  have hj : j.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
  constructor
  · have hp : endpointVertexPoint (γ.vertices s) ∈ A.closedDisk := by
      have h : endpointVertexPoint (γ.vertices s) ∈
          endpointWalkSection γ s.val t.val ∩ A.closedDisk := by rw [hA]; rfl
      exact h.2
    refine uniformSupply_segment_contact_boundary A _ (endpointVertexPoint (γ.vertices i.succ))
      (fun h => ?_) (fun z hz => ?_) hp
    · have he := γ.injective (uniformSupply_endpoint_point_injective h)
      rw [← hi] at he
      have h := congrArg Fin.val he
      simp at h
    · rw [← hi] at hz
      rw [← hA]
      exact ⟨Or.inr ⟨i,le_rfl,hst,hz.1⟩,hz.2⟩
  · have hp : endpointVertexPoint (γ.vertices t) ∈ B.closedDisk := by
      have h : endpointVertexPoint (γ.vertices t) ∈
          endpointWalkSection γ s.val t.val ∩ B.closedDisk := by rw [hB]; rfl
      exact h.2
    refine uniformSupply_segment_contact_boundary B _ (endpointVertexPoint (γ.vertices j.castSucc))
      (fun h => ?_) (fun z hz => ?_) hp
    · have he := γ.injective (uniformSupply_endpoint_point_injective h)
      rw [← hj] at he
      have h := congrArg Fin.val he
      simp at h
    · have he := hz.1
      rw [← hj, segment_symm] at he
      rw [← hB]
      exact ⟨Or.inr ⟨j,by change s.val ≤ t.val - 1; omega,
        by change t.val - 1 < t.val; omega, he⟩,hz.2⟩

/-- Selected open local circle with both geometric bounds, for a real
configuration and a fixed coarse vertex. -/
structure UniformSupplyChosenCircle (ω : Environment) (L : ℕ) (p : Vertex) where
  circle : EndpointLatticeCircle
  isOpen : circle.isOpen ω
  inner : geometricBox (endpointVertexPoint p) (L : ℝ) ⊆ circle.disk.openDisk
  outer : circle.disk.boundary ⊆ geometricBox (endpointVertexPoint p) (2 * (L : ℝ))

/-- A time slice of the prescribed open crossing, with exact contacts in two
already chosen circles. Thus choices for incident edges use the same circle. -/
structure UniformSupplyChosenConnector (ω : Environment) (L : ℕ) (p : Vertex)
    (dir : Fin 2) (A B : EndpointLatticeCircle) where
  root : Vertex
  length : ℕ
  walk : SAW root length
  walk_open : isOpenWalk ω walk
  s : Fin (length + 1)
  t : Fin (length + 1)
  st : s.val < t.val
  in_corridor : endpointWalkSection walk s.val t.val ⊆ localLongRectangle p L dir
  left_contact : endpointWalkSection walk s.val t.val ∩ A.disk.closedDisk =
    {endpointVertexPoint (walk.vertices s)}
  right_contact : endpointWalkSection walk s.val t.val ∩ B.disk.closedDisk =
    {endpointVertexPoint (walk.vertices t)}

def UniformSupplyChosenConnector.trace {ω L p dir A B}
    (C : UniformSupplyChosenConnector ω L p dir A B) : Set Plane :=
  endpointWalkSection C.walk C.s.val C.t.val

/-- Existence of a connector for *fixed* certified choices of both endpoint
circles, rather than joint choices that might disagree on another edge. -/
theorem uniformSupply_fixed_connector (ω : Environment) (L : ℕ) (hL : 1 ≤ L)
    (p : Vertex) (dir : Fin 2)
    (A : UniformSupplyChosenCircle ω L p)
    (B : UniformSupplyChosenCircle ω L (uniformSupplyCorridorEnd p L dir))
    (hCross : ω ∈ LocalLongCrossing p L dir) :
    Nonempty (UniformSupplyChosenConnector ω L p dir A.circle B.circle) := by
  obtain ⟨v,m,γ,ho,hfirst,hlast,htrace⟩ := hCross
  obtain ⟨hAi,_,hBi,_,hdis⟩ :=
    uniformSupply_corridor_endpoints p L hL dir γ hfirst hlast htrace
      A.circle B.circle A.inner A.outer B.inner B.outer
  obtain ⟨s,t,hst,hAs,hBt⟩ := uniformSupply_connector_trace γ A.circle B.circle hAi hBi hdis
  refine ⟨⟨v,m,γ,ho,s,t,hst,?_,hAs,hBt⟩⟩
  intro z hz
  apply htrace
  rcases hz with ⟨i,_,_,hi⟩ | ⟨i,_,_,hi⟩
  · exact Or.inl ⟨i,Nat.zero_le _,by have := i.isLt; omega,hi⟩
  · exact Or.inr ⟨i,Nat.zero_le _,by have := i.isLt; omega,hi⟩

/-- Such a selected connector misses the tiny endpoint boxes entirely, since
they are inside the open disks and its genuine contacts lie on the boundaries. -/
theorem uniformSupply_fixed_connector_avoids_boxes {ω L p dir}
    (A : UniformSupplyChosenCircle ω L p)
    (B : UniformSupplyChosenCircle ω L (uniformSupplyCorridorEnd p L dir))
    (C : UniformSupplyChosenConnector ω L p dir A.circle B.circle) :
    Disjoint C.trace (geometricBox (endpointVertexPoint p) ((L:ℝ)/4)) ∧
    Disjoint C.trace
      (geometricBox (endpointVertexPoint (uniformSupplyCorridorEnd p L dir)) ((L:ℝ)/4)) := by
  have hports := uniformSupply_section_ports_boundary C.walk C.s C.t C.st
    A.circle.disk B.circle.disk C.left_contact C.right_contact
  have hwidth : (L : ℝ) / 4 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro p hp hsmall
    have hpo := A.inner (show p ∈ geometricBox _ (L:ℝ) from
      ⟨hsmall.1.trans hwidth,hsmall.2.trans hwidth⟩)
    have hm : p ∈ C.trace ∩ A.circle.disk.closedDisk :=
      ⟨hp,uniformSupply_open_le_closed _ hpo⟩
    change p ∈ endpointWalkSection _ _ _ ∩ _ at hm
    rw [C.left_contact] at hm
    have he : p = endpointVertexPoint (C.walk.vertices C.s) := hm
    rw [he] at hpo
    have hb := hports.1
    rw [A.circle.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hpo
  · intro p hp hsmall
    have hpo := B.inner (show p ∈ geometricBox _ (L:ℝ) from
      ⟨hsmall.1.trans hwidth,hsmall.2.trans hwidth⟩)
    have hm : p ∈ C.trace ∩ B.circle.disk.closedDisk :=
      ⟨hp,uniformSupply_open_le_closed _ hpo⟩
    change p ∈ endpointWalkSection _ _ _ ∩ _ at hm
    rw [C.right_contact] at hm
    have he : p = endpointVertexPoint (C.walk.vertices C.t) := hm
    rw [he] at hpo
    have hb := hports.2
    rw [B.circle.disk.boundary_eq_closed_sdiff_open] at hb
    exact hb.2 hpo

/-- Edge labels are positively oriented horizontal or vertical edges whose
two endpoints are present in the prescribed coarse patch. -/
def UniformSupplyPatchEdge (V : Set Vertex) :=
  {e : Vertex × Fin 2 // e.1 ∈ V ∧ uniformSupplyUnitEnd e.1 e.2 ∈ V}

def UniformSupplyPatchEdge.start {V} (e : UniformSupplyPatchEdge V) : V :=
  ⟨e.val.1,e.property.1⟩

def UniformSupplyPatchEdge.finish {V} (e : UniformSupplyPatchEdge V) : V :=
  ⟨uniformSupplyUnitEnd e.val.1 e.val.2,e.property.2⟩

/-- Coherent choices for every site and every used corridor, not choices
of the local circle made afresh when another corridor is attached. -/
structure UniformSupplyPortNetwork (ω : Environment) (x : Vertex) (L : ℕ) (V : Set Vertex) where
  circle : ∀ u : V, UniformSupplyChosenCircle ω L (uniformSupplySite L x u.val)
  connector : ∀ e : UniformSupplyPatchEdge V,
    UniformSupplyChosenConnector ω L (uniformSupplySite L x e.val.1) e.val.2
      (circle e.start).circle (circle e.finish).circle

private theorem uniformSupply_circle_cast {ω L p q}
    (h : q = p) (C : UniformSupplyChosenCircle ω L p) :
    (h.symm ▸ C : UniformSupplyChosenCircle ω L q).circle = C.circle := by
  cases h
  rfl

/-- The actual common local input on a patch supplies coherent circles and
corridor sections simultaneously. -/
theorem uniformSupply_port_network_exists (ω : Environment) (x : Vertex)
    (L : ℕ) (hL : 1 ≤ L) (V : Set Vertex)
    (hgood : ∀ u ∈ V, ω ∈ LocalOpenCircle (uniformSupplySite L x u) L ∧
      ∀ dir : Fin 2, ω ∈ LocalLongCrossing (uniformSupplySite L x u) L dir) :
    Nonempty (UniformSupplyPortNetwork ω x L V) := by
  classical
  have hcircles (u : V) : Nonempty (UniformSupplyChosenCircle ω L (uniformSupplySite L x u.val)) := by
    obtain ⟨C,ho,hi,hb⟩ := (hgood u.val u.property).1
    exact ⟨⟨C,ho,hi,hb⟩⟩
  let circle (u : V) := Classical.choice (hcircles u)
  refine ⟨⟨circle,fun e => Classical.choice ?_⟩⟩
  have heq : uniformSupplyCorridorEnd (uniformSupplySite L x e.val.1) L e.val.2 =
      uniformSupplySite L x e.finish.val := uniformSupply_site_unitEnd x e.val.1 L e.val.2
  let B : UniformSupplyChosenCircle ω L
      (uniformSupplyCorridorEnd (uniformSupplySite L x e.val.1) L e.val.2) :=
    heq.symm ▸ circle e.finish
  have he : B.circle = (circle e.finish).circle := uniformSupply_circle_cast heq _
  rw [← he]
  exact uniformSupply_fixed_connector ω L hL _ _ (circle e.start) B
    ((hgood e.val.1 e.property.1).2 e.val.2)

/-- All actual trimmed connectors are pairwise disjoint as closed traces,
including edges sharing a local circle; in particular their ports differ. -/
theorem UniformSupplyPortNetwork.connectors_disjoint {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (hL : 1 ≤ L)
    (e f : UniformSupplyPatchEdge V) (hne : e ≠ f) :
    Disjoint (N.connector e).trace (N.connector f).trace := by
  let hc := N.connector e
  have hports := uniformSupply_section_ports_boundary hc.walk hc.s hc.t hc.st
    (N.circle e.start).circle.disk (N.circle e.finish).circle.disk hc.left_contact hc.right_contact
  have hbox : ∀ (R : JordanDisk) (port : Plane) (z : Vertex),
      hc.trace ∩ R.closedDisk = {port} → port ∈ R.boundary →
      geometricBox (endpointVertexPoint z) (L:ℝ) ⊆ R.openDisk →
      Disjoint hc.trace (geometricBox (endpointVertexPoint z) ((L:ℝ)/4)) := by
    intro R port z hcontact hboundary hins
    apply Set.disjoint_left.mpr
    intro p hp hsmall
    have hwidth : (L:ℝ)/4 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hpo := hins (show p ∈ geometricBox _ (L:ℝ) from
      ⟨hsmall.1.trans hwidth,hsmall.2.trans hwidth⟩)
    have hc' : p ∈ hc.trace ∩ R.closedDisk := ⟨hp,uniformSupply_open_le_closed _ hpo⟩
    rw [hcontact] at hc'
    have he' : p = port := hc'
    rw [he'] at hpo
    rw [R.boundary_eq_closed_sdiff_open] at hboundary
    exact hboundary.2 hpo
  exact uniformSupply_trimmed_corridors_disjoint x e.val.1 f.val.1 L hL e.val.2 f.val.2
    (fun h => hne (Subtype.ext h)) _ _ (fun p hp => by change p ∈ endpointWalkSection hc.walk hc.s.val hc.t.val at hp; exact hc.in_corridor hp)
      (fun p hp => by unfold UniformSupplyChosenConnector.trace at hp; exact (N.connector f).in_corridor hp)
    (hbox _ _ _ hc.left_contact hports.1 (N.circle e.start).inner)
    (hbox _ _ _ hc.right_contact hports.2 (N.circle e.finish).inner)

/-- Physical lattice port at either end; false is source, true destination. -/
def UniformSupplyPortNetwork.port {ω x L V} (N : UniformSupplyPortNetwork ω x L V)
    (e : UniformSupplyPatchEdge V × Bool) : Vertex :=
  let C := N.connector e.1
  C.walk.vertices (if e.2 then C.t else C.s)

private theorem UniformSupplyPortNetwork.port_mem {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (e : UniformSupplyPatchEdge V × Bool) :
    endpointVertexPoint (N.port e) ∈ (N.connector e.1).trace := by
  obtain ⟨e,k⟩ := e
  cases k
  · exact Or.inl ⟨_,le_rfl,(N.connector e).st.le,rfl⟩
  · exact Or.inl ⟨_,(N.connector e).st.le,le_rfl,rfl⟩

/-- All named ports are distinct physical lattice vertices, including among
the several ports on one local circle. -/
theorem UniformSupplyPortNetwork.ports_injective {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (hL : 1 ≤ L) :
    Function.Injective N.port := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  by_cases hef : e = f
  · subst f
    obtain he | he : b = c ∨ b ≠ c := em (b = c)
    · subst c; rfl
    · have heq := (N.connector e).walk.injective h
      cases b <;> cases c
      · exact (he rfl).elim
      · change (N.connector e).s = (N.connector e).t at heq
        exact (Nat.ne_of_lt (N.connector e).st (congrArg Fin.val heq)).elim
      · change (N.connector e).t = (N.connector e).s at heq
        exact (Nat.ne_of_lt (N.connector e).st (congrArg Fin.val heq.symm)).elim
      · exact (he rfl).elim
  · have he := N.port_mem (e,b)
    have hf := N.port_mem (f,c)
    rw [h] at he
    exact (Set.disjoint_left.mp (N.connectors_disjoint hL e f hef) he hf).elim

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_site_unitEnd
#print axioms Q23.Repair.uniformSupply_section_ports_boundary
#print axioms Q23.Repair.uniformSupply_fixed_connector
#print axioms Q23.Repair.uniformSupply_fixed_connector_avoids_boxes
#print axioms Q23.Repair.uniformSupply_port_network_exists
#print axioms Q23.Repair.UniformSupplyPortNetwork.connectors_disjoint
#print axioms Q23.Repair.UniformSupplyPortNetwork.ports_injective
