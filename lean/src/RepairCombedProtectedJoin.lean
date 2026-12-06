import RepairCombedProtectedJoinSupport
import RepairCombedProtectedJoinTrace
import RepairCombedProtectedEmbeddingDrawing
import RepairCombedProtectedRecoverSAW

open Set
namespace Q23.Repair

theorem protected_trace_geometry_of_exact_annulus
    {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
    {C : CombedBandChoice ω A n v P e}
    (K : CombedProtectedGraph C) (D : CombedProtectedGeometry C K.G)
    (ha : D.ann = K.localAnnulus) :
    CombedProtectedTraceGeometry K D := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rw [ha]
    rfl
  · rw [ha]
    rfl
  · intro f h
    rw [ha] at h ⊢
    have hord : f ∈ K.ordinary := h.1
    obtain ⟨g,hg⟩ := K.ordinary_label f hord
    exact ⟨g,hg,K.localAnnulus_edge_trace f g h hg⟩
  · intro f hf g hg
    rw [ha] at hf ⊢
    exact K.undrawn_label_misses_open f g hf hg

/-- The entire abstract cycle-lift/physical-trace path now consists of
proved lemmas. The only inputs are the actual finite graph and actual
supplied band embedding; no protection or combing theorem is assumed. -/
theorem combedProtectedBuilder_from_finite_lattice
    (build : ∀ {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
      {P : RepairWalk v} {e : Edge}, e ∈ defectEdges ω P.2 →
      ∀ C : CombedBandChoice ω A n v P e, Nonempty (CombedProtectedGraph C))
    (embed : ∀ {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex}
      {P : RepairWalk v} {e : Edge} {C : CombedBandChoice ω A n v P e}
      (K : CombedProtectedGraph C), ∃ D : CombedProtectedGeometry C K.G, D.ann = K.localAnnulus) :
    CombedProtectedBuilder := by
  intro ω A n v P e he C
  obtain ⟨K⟩ := build he C
  obtain ⟨D,ha⟩ := embed K
  have geo := protected_trace_geometry_of_exact_annulus K D ha
  exact combedProtectedInput_from_join_stages K D geo K.encoding.recover
    (actual_combed_protected_join_support K) (actual_combed_protected_join_trace K D geo)

end Q23.Repair
#print axioms Q23.Repair.combedProtectedBuilder_from_finite_lattice
