import RepairLinkageChordShapeInterval

open Set
namespace Q23.Repair

private theorem reduced_contact_parameter_finite {x y : Plane} (f : Path x y)
    (hf : Function.Injective f) (D : JordanDisk) (hfin : (range f ∩ D.boundary).Finite) :
    (f ⁻¹' D.boundary).Finite := by
  apply (hfin.preimage hf.injOn).subset
  exact fun t ht => ⟨⟨t,rfl⟩,ht⟩

/-- If closed and open intersections with a true disk are both parameter
intervals, finite boundary contacts force the same two endpoints. -/
theorem linkage_reduced_closed_and_open_intervals_same_ends
    {x y : Plane} (f : Path x y) (hf : Function.Injective f)
    (D : JordanDisk) (hfin : (range f ∩ D.boundary).Finite)
    {c d a b : UnitInterval} (hab : a < b)
    (hClosed : f ⁻¹' D.closedDisk = Icc c d)
    (hOpen : f ⁻¹' D.openDisk = Ioo a b) :
    c = a ∧ d = b := by
  have hbound : f ⁻¹' D.boundary = Icc c d \ Ioo a b := by
    rw [D.boundary_eq_closed_sdiff_open,preimage_sdiff,hClosed,hOpen]
  have hfinite : (Icc c d \ Ioo a b).Finite :=
    hbound ▸ reduced_contact_parameter_finite f hf D hfin
  have hsubset : Ioo a b ⊆ Icc c d := by
    rw [← hOpen,← hClosed]
    apply preimage_mono
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have hclsub := closure_mono hsubset
  rw [closure_Ioo hab.ne,isClosed_Icc.closure_eq] at hclsub
  have hca : c ≤ a := (hclsub (left_mem_Icc.2 hab.le)).1
  have hbd : b ≤ d := (hclsub (right_mem_Icc.2 hab.le)).2
  constructor
  · apply le_antisymm hca
    by_contra! h
    have hIncl : Ioo c a ⊆ Icc c d \ Ioo a b := by
      intro t ht
      exact ⟨⟨ht.1.le,ht.2.le.trans (hab.le.trans hbd)⟩,fun h' => (not_lt_of_ge ht.2.le) h'.1⟩
    exact (Ioo_infinite h) (hfinite.subset hIncl)
  · apply le_antisymm _ hbd
    by_contra! h
    have hIncl : Ioo b d ⊆ Icc c d \ Ioo a b := by
      intro t ht
      exact ⟨⟨hca.trans (hab.le.trans ht.1.le),ht.2.le⟩,fun h' => (not_lt_of_ge ht.1.le) h'.2⟩
    exact (Ioo_infinite h) (hfinite.subset hIncl)

/-- The unique open chord is the entire open trace and hence a strict
parameter interval. Its positive length is witnessed by actual contact. -/
theorem linkage_open_trace_eq_Ioo_of_unique
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) (D : JordanDisk)
    (hx : x ∉ D.openDisk) (hy : y ∉ D.openDisk)
    (hUnique : (components (range f ∩ D.openDisk)).Subsingleton)
    (hN : (range f ∩ D.openDisk).Nonempty) :
    ∃ a b : UnitInterval, a < b ∧ f ⁻¹' D.openDisk = Ioo a b := by
  obtain ⟨z,hz⟩ := hN
  let V := connectedComponentIn (range f ∩ D.openDisk) z
  have hV : V ∈ components (range f ∩ D.openDisk) := ⟨z,hz,rfl⟩
  obtain ⟨a,b,hab,hI,ha,hb⟩ := linkage_open_disk_component_eq_Ioo D f hf hx hy hV
  have hAll : V = range f ∩ D.openDisk := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    intro w hw
    have hwC : connectedComponentIn (range f ∩ D.openDisk) w ∈
        components (range f ∩ D.openDisk) := ⟨w,hw,rfl⟩
    change w ∈ V
    rw [← hUnique hwC hV]
    exact mem_connectedComponentIn hw
  refine ⟨a,b,hab,?_⟩
  ext t
  constructor
  · intro ht
    have h : f t ∈ V := hAll ▸ ⟨⟨t,rfl⟩,ht⟩
    rw [hI] at h
    obtain ⟨u,hu,he⟩ := h
    exact hf he ▸ hu
  · intro ht
    have h : f t ∈ V := hI.symm ▸ mem_image_of_mem f ht
    rw [hAll] at h
    exact h.2

/-- Exact matching boundary contacts for a reduced nonempty chord: its
proper closed subarc includes every point of the segment lying in the
smaller disk, and no additional boundary tangencies can remain. -/
theorem linkage_reduced_exact_boundary_contacts
    {x y : Plane} (f : Path x y) (hf : Function.Injective f) (D : JordanDisk)
    (hx : x ∉ D.openDisk) (hy : y ∉ D.openDisk)
    (hFin : (range f ∩ D.boundary).Finite)
    (hConn : (f ⁻¹' D.closedDisk).OrdConnected)
    (hUnique : (components (range f ∩ D.openDisk)).Subsingleton)
    (hN : (range f ∩ D.openDisk).Nonempty) :
    ∃ a b : UnitInterval, a < b ∧
      f ⁻¹' D.closedDisk = Icc a b ∧ f ⁻¹' D.openDisk = Ioo a b ∧
      range f ∩ D.boundary = {f a,f b} := by
  have hcN : (f ⁻¹' D.closedDisk).Nonempty := by
    obtain ⟨_,⟨u,rfl⟩,⟨v,_,hv⟩⟩ := hN
    exact ⟨u,v,hv⟩
  obtain ⟨c,d,hcd,hC⟩ := linkage_closed_contact_set_eq_Icc_of_ordConnected D f hConn hcN
  obtain ⟨a,b,hab,hO⟩ := linkage_open_trace_eq_Ioo_of_unique f hf D hx hy hUnique hN
  obtain ⟨he₁,he₂⟩ := linkage_reduced_closed_and_open_intervals_same_ends f hf D hFin hab hC hO
  rw [he₁,he₂] at hC
  refine ⟨a,b,hab,hC,hO,?_⟩
  have hB : f ⁻¹' D.boundary = Icc a b \ Ioo a b := by
    rw [D.boundary_eq_closed_sdiff_open,preimage_sdiff,hC,hO]
  have hParam : Icc a b \ Ioo a b = {a,b} := by
    ext t
    constructor
    · rintro ⟨ht,hn⟩
      by_cases he : t = a
      · exact Or.inl he
      · right
        by_contra hn'
        exact hn ⟨lt_of_le_of_ne ht.1 (Ne.symm he),lt_of_le_of_ne ht.2 hn'⟩
    · rintro (rfl | rfl)
      · exact ⟨left_mem_Icc.2 hab.le,fun h => lt_irrefl _ h.1⟩
      · exact ⟨right_mem_Icc.2 hab.le,fun h => lt_irrefl _ h.2⟩
  rw [hParam] at hB
  ext z
  constructor
  · rintro ⟨⟨t,rfl⟩,ht⟩
    have h : t ∈ ({a,b} : Set UnitInterval) := hB ▸ ht
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨a,rfl⟩,?_⟩
      change a ∈ f ⁻¹' D.boundary
      rw [hB]
      exact Or.inl rfl
    · refine ⟨⟨b,rfl⟩,?_⟩
      change b ∈ f ⁻¹' D.boundary
      rw [hB]
      exact Or.inr rfl

#print axioms linkage_reduced_exact_boundary_contacts
end Q23.Repair
