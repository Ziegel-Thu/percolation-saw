import RepairFiniteSizeData

open MeasureTheory
namespace Q23.RepairPercolation.FiniteSize

/-- Restricted connection is monotone in the genuine S-internal edge coordinates. -/
theorem restrictedConnection_mono_internal (S : Finset Vertex) (x y : Vertex)
    (ω η : Environment)
    (hmono : ∀ e ∈ innerEdges (S : Set Vertex), ω e = true → η e = true) :
    ω ∈ RestrictedConnection S x y → η ∈ RestrictedConnection S x y := by
  rintro ⟨hx, hy, hp⟩
  refine ⟨hx, hy, ?_⟩
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hp hstep ih =>
    obtain ⟨hu, hv, hadj, hopen⟩ := hstep
    have he : edgeOfAdjacent u v hadj ∈ innerEdges (S : Set Vertex) := by
      change ∀ z ∈ s(u, v), z ∈ S
      exact Sym2.forall_mem_pair.mpr ⟨hu, hv⟩
    exact (ih hu).tail ⟨hu, hv, hadj, hmono _ he hopen⟩

/-- Restricted connectivity depends only on S-internal coordinates. -/
theorem restrictedConnection_congr_internal (S : Finset Vertex) (x y : Vertex)
    (ω η : Environment) (hagree : ∀ e ∈ innerEdges (S : Set Vertex), ω e = η e) :
    ω ∈ RestrictedConnection S x y ↔ η ∈ RestrictedConnection S x y := by
  constructor
  · exact restrictedConnection_mono_internal S x y ω η (fun e he ho => (hagree e he).symm ▸ ho)
  · exact restrictedConnection_mono_internal S x y η ω (fun e he ho => (hagree e he) ▸ ho)

/-- The actual restricted-connection event is supported on S-internal edges. -/
theorem restrictedConnection_supported_internal (S : Finset Vertex) (x y : Vertex) :
    Exploration.EventSupported (innerEdges (S : Set Vertex)) (RestrictedConnection S x y) := by
  apply Exploration.finite_coordinates_support _ (Exploration.inner_edges_finset_finite S)
  intro ω η hagree hconn
  exact (restrictedConnection_congr_internal S x y ω η hagree).1 hconn

@[simp] theorem mem_boxEdges_iff (n : ℕ) (e : Edge) :
    e ∈ boxEdges n ↔ e ∈ innerEdges (outerBox n : Set Vertex) := by
  simp [boxEdges]

/-- A canonical box extension agrees with the original environment on internal edges. -/
theorem extend_restrictBox_agree (n : ℕ) (ω : Environment) (e : Edge)
    (he : e ∈ innerEdges (outerBox n : Set Vertex)) :
    extendBox n (restrictBox n ω) e = ω e := by
  classical
  simp [extendBox, restrictBox, (mem_boxEdges_iff n e).2 he]

/-- All shell-hit events are monotone in the outer box's internal edges. -/
theorem boxHit_mono_internal (n : ℕ) (x : Vertex) (ω η : Environment)
    (hmono : ∀ e ∈ innerEdges (outerBox n : Set Vertex), ω e = true → η e = true) :
    ω ∈ boxHit n x → η ∈ boxHit n x := by
  rintro ⟨z, hz, hp⟩
  exact ⟨z, hz, restrictedConnection_mono_internal (outerBox n) x z ω η hmono hp⟩

/-- Literal finite-coordinate representation of the actual bounded graph event. -/
theorem box_hit_finite_representation : BoxRepresentationLaw := by
  intro n
  ext ω
  change ω ∈ boxHit n (0, 0) ↔ extendBox n (restrictBox n ω) ∈ boxHit n (0, 0)
  constructor
  · apply boxHit_mono_internal
    intro e he ho
    rw [extend_restrictBox_agree n ω e he]
    exact ho
  · apply boxHit_mono_internal
    intro e he ho
    rw [extend_restrictBox_agree n ω e he] at ho
    exact ho

theorem box_finite_event_increasing : BoxIncreasingLaw := by
  classical
  intro n a b hab ha
  change extendBox n b ∈ boxHit n (0, 0)
  apply boxHit_mono_internal n (0, 0) (extendBox n a) (extendBox n b) _ ha
  intro e he ho
  have he' : e ∈ boxEdges n := (mem_boxEdges_iff n e).2 he
  simp only [extendBox, dif_pos he'] at ho ⊢
  exact hab ⟨e, he'⟩ ho

/-- Apply the existing infinite-product restriction law, not a new measure. -/
theorem box_restrict_law : BoxRestrictLaw := by
  intro n p
  have hr : restrictBox n = (boxEdges n).restrict := by
    funext ω e
    rfl
  rw [hr]
  exact Measure.infinitePi_map_restrict (μ := fun _ : Edge => edgeMeasure p)
    (I := boxEdges n)

/-- Restriction commutes with changing the very same physical edge. -/
theorem restrictBox_update (n : ℕ) (ω : Environment) (i : BoxCoord n) (b : Bool) :
    restrictBox n (Function.update ω i.val b) = Function.update (restrictBox n ω) i b := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [restrictBox]
  · have hv : j.val ≠ i.val := fun he => h (Subtype.ext he)
    simp [restrictBox, h, hv]

/-- Update/restriction commutation for the SAME canonical edge cube. -/
theorem box_pivotal_finite_representation : BoxPivotalLaw := by
  classical
  intro n i
  ext ω
  change (Function.update ω i.val false ∉ boxHit n (0, 0) ∧
      Function.update ω i.val true ∈ boxHit n (0, 0)) ↔
    (Function.update (restrictBox n ω) i false ∉ boxFiniteEvent n ∧
      Function.update (restrictBox n ω) i true ∈ boxFiniteEvent n)
  rw [box_hit_finite_representation n]
  simp only [Set.mem_preimage, restrictBox_update]

end Q23.RepairPercolation.FiniteSize
#print axioms Q23.RepairPercolation.FiniteSize.restrictedConnection_mono_internal
#print axioms Q23.RepairPercolation.FiniteSize.restrictedConnection_congr_internal
#print axioms Q23.RepairPercolation.FiniteSize.restrictedConnection_supported_internal
#print axioms Q23.RepairPercolation.FiniteSize.box_hit_finite_representation
#print axioms Q23.RepairPercolation.FiniteSize.box_finite_event_increasing
#print axioms Q23.RepairPercolation.FiniteSize.box_restrict_law
#print axioms Q23.RepairPercolation.FiniteSize.box_pivotal_finite_representation
