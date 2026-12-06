import RepairBandData
import RepairScale
import RepairEndpoint
import RepairRootConnection
import HardInfinite
import RepairCombing
import RepairCombedDiskPhysical

namespace Q23.Repair

/-- §§2–4.3: select an endpoint-free candidate, protect external physical edges,
apply local annulus combing, and recover the true path and a central circle.
The abstract combing theorem is supplied as an input. The protected graph
and the physical crossing transfer are proved independently. -/
theorem combedDiskData_of_combing (hcombing : LocalAnnulusCombing)
    (ω : Environment) (A : ℝ) (n : ℕ)
    (hsize : 3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3)
    (hbands : ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x)
    (v : Vertex) (hv : v ∈ box (0, 0) (n : ℝ)) (γ : SAW v n) (P : RepairWalk v)
    (hlen : P.1 ≤ n + (defectEdges ω γ).card * boxBudgetSize A n)
    (hsub : defectEdges ω P.2 ⊆ defectEdges ω γ) (e : Edge) (he : e ∈ defectEdges ω P.2) :
    CombedDiskData ω A n v P e := by
  exact combed_disk_application_of_protected actual_combed_protected_builder hcombing
    ω A n hsize hbands v hv γ P hlen hsub e he

/-- The physical combing application invokes the genuine abstract graph
combing theorem, whose exterior is allowed to be non-planar. -/
theorem combedDiskData_of_threeBands (ω : Environment) (A : ℝ) (n : ℕ)
    (hsize : 3 ≤ n ^ 3 ∧ 2 * n + (2 * n + 1) * boxBudgetSize A n + 2 ≤ n ^ 3)
    (hbands : ∀ x : Vertex, x ∈ box (0, 0) (2 * (n : ℝ)) → ThreeBandsAt ω A n x)
    (v : Vertex) (hv : v ∈ box (0, 0) (n : ℝ)) (γ : SAW v n) (P : RepairWalk v)
    (hlen : P.1 ≤ n + (defectEdges ω γ).card * boxBudgetSize A n)
    (hsub : defectEdges ω P.2 ⊆ defectEdges ω γ) (e : Edge) (he : e ∈ defectEdges ω P.2) :
    CombedDiskData ω A n v P e := by
  exact combedDiskData_of_combing local_annulus_combing ω A n hsize hbands v hv γ P hlen hsub e he

/-- Whole edge-trace containment implies BOTH endpoints lie in the box. -/
theorem endpointTrace_subset_box_innerEdges (e : Edge) (x : Vertex) (R : ℝ)
    (h : endpointEdgeTrace e ⊆ geometricBox (endpointVertexPoint x) R) :
    e ∈ innerEdges (box x R) := by
  intro y hy
  obtain ⟨a, b, _hab, he⟩ := e.property
  rw [he] at hy
  rcases Sym2.mem_iff.mp hy with hy | hy
  · have hp := h ⟨a, b, he, left_mem_segment ℝ _ _⟩
    simpa only [hy, box, geometricBox, endpointVertexPoint, Set.mem_setOf_eq] using hp
  · have hp := h ⟨a, b, he, right_mem_segment ℝ _ _⟩
    simpa only [hy, box, geometricBox, endpointVertexPoint, Set.mem_setOf_eq] using hp

/-- The absolute one-step length estimate is DERIVED from whole-edge support,
not assumed from the paper's one-sided (4.2). -/
theorem abs_length_change_of_box_support (A : ℝ) (n : ℕ) (v x : Vertex)
    (P Q : RepairWalk v)
    (hsupport : ∀ f ∈ repairWalkDiff P.2 Q,
      f ∈ innerEdges (box x (repairRadius A n : ℝ))) :
    |(Q.1 : ℝ) - (P.1 : ℝ)| ≤ (boxBudgetSize A n : ℝ) := by
  classical
  let E := (Q23.innerEdges_box_finite x (repairRadius A n : ℝ)).toFinset
  have hE : E.card ≤ boxBudgetSize A n := by
    dsimp [E, boxBudgetSize]
    rw [← Set.ncard_eq_toFinset_card _
      (Q23.innerEdges_box_finite x (repairRadius A n : ℝ)), Q23.innerEdges_box_ncard]
    nlinarith
  have hremoved : (walkEdges P.2 \ walkEdges Q.2).card ≤ boxBudgetSize A n := by
    apply (Finset.card_le_card ?_).trans hE
    intro f hf
    simpa only [E, Set.Finite.mem_toFinset] using
      hsupport f (Finset.mem_union_left _ hf)
  have hadded : (walkEdges Q.2 \ walkEdges P.2).card ≤ boxBudgetSize A n := by
    apply (Finset.card_le_card ?_).trans hE
    intro f hf
    simpa only [E, Set.Finite.mem_toFinset] using
      hsupport f (Finset.mem_union_right _ hf)
  have hPQ := Finset.card_le_card_sdiff_add_card (s := walkEdges P.2) (t := walkEdges Q.2)
  have hQP := Finset.card_le_card_sdiff_add_card (s := walkEdges Q.2) (t := walkEdges P.2)
  rw [Q23.walkEdges_card, Q23.walkEdges_card] at hPQ hQP
  have hPQ' : P.1 ≤ boxBudgetSize A n + Q.1 := hPQ.trans (Nat.add_le_add_right hremoved _)
  have hQP' : Q.1 ≤ boxBudgetSize A n + P.1 := hQP.trans (Nat.add_le_add_right hadded _)
  have h₁ : (P.1 : ℝ) ≤ (boxBudgetSize A n : ℝ) + (Q.1 : ℝ) := by exact_mod_cast hPQ'
  have h₂ : (Q.1 : ℝ) ≤ (boxBudgetSize A n : ℝ) + (P.1 : ℝ) := by exact_mod_cast hQP'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Actual §4.3 combination after combing: reconnect at the SAME infinite root,
remove the chosen closed edge, and derive support and absolute length control. -/
theorem singleEdge_from_combedDiskData (ω : Environment) (A : ℝ) (n : ℕ)
    (v : Vertex) (hInf : inInfiniteCluster ω v) (P : RepairWalk v) (e : Edge)
    (he : e ∈ defectEdges ω P.2) (hdata : CombedDiskData ω A n v P e) :
    ∃ P' : RepairWalk v,
      defectEdges ω P'.2 ⊆ (defectEdges ω P.2).erase e ∧
      (∀ f ∈ repairWalkDiff P.2 P',
        f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ))) ∧
      |(P'.1 : ℝ) - (P.1 : ℝ)| ≤ (boxBudgetSize A n : ℝ) := by
  classical
  obtain ⟨Q, C, hCopen, hstart, hfinish, hcontacts, hCbox, heinside, hPQ, hdefQ⟩ := hdata
  obtain ⟨m, η, _houtside, hopeninside, hchanges⟩ :=
    endpoint_reconnect ω v Q.1 Q.2 C hCopen hstart hfinish hcontacts
      (root_connection_from_infinite ω v C hInf)
  let P' : RepairWalk v := ⟨m, η⟩
  have hQQ' : ∀ f ∈ repairWalkDiff Q.2 P',
      f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ)) := by
    intro f hf
    apply endpointTrace_subset_box_innerEdges f (edgeAnchor e) (repairRadius A n : ℝ)
    apply Set.Subset.trans (hchanges f ?_) hCbox
    simpa only [repairWalkDiff, Finset.mem_union, Finset.mem_sdiff] using hf
  have hsupport : ∀ f ∈ repairWalkDiff P.2 P',
      f ∈ innerEdges (box (edgeAnchor e) (repairRadius A n : ℝ)) := by
    intro f hf
    have hf' : f ∈ repairWalkDiff P.2 Q ∨ f ∈ repairWalkDiff Q.2 P' := by
      simp only [repairWalkDiff, Finset.mem_union, Finset.mem_sdiff] at hf ⊢
      tauto
    exact hf'.elim (hPQ f) (hQQ' f)
  refine ⟨P', ?_, hsupport, abs_length_change_of_box_support A n v (edgeAnchor e) P P' hsupport⟩
  intro f hf
  have hf' := Finset.mem_filter.mp hf
  have hfQ : f ∈ walkEdges Q.2 := by
    by_contra hnot
    have htrace := hchanges f (Or.inr ⟨hf'.1, hnot⟩)
    have hop := hopeninside f hf'.1 htrace
    simp only [hf'.2] at hop
    contradiction
  have hfP := hdefQ (Finset.mem_filter.mpr ⟨hfQ, hf'.2⟩)
  have hfne : f ≠ e := by
    intro hfe
    subst f
    have hop := hopeninside e hf'.1 heinside
    have heclosed := (Finset.mem_filter.mp he).2
    simp only [heclosed] at hop
    contradiction
  exact Finset.mem_erase.mpr ⟨hfne, hfP⟩

end Q23.Repair

#print axioms Q23.Repair.combedDiskData_of_combing
#print axioms Q23.Repair.combedDiskData_of_threeBands
#print axioms Q23.Repair.endpointTrace_subset_box_innerEdges
#print axioms Q23.Repair.abs_length_change_of_box_support
#print axioms Q23.Repair.singleEdge_from_combedDiskData
