import RepairUniformSupplyRingRailContactTrim
import RepairUniformSupplyNestedRealization

open Set
namespace Q23.Repair

/-- A real horizontal rail in the annulus of the prescribed nested mesh.
Its outer and inner contacts are single vertices of the trimmed SAW; the
intermediate contacts are connected and occur in strictly increasing order. -/
theorem UniformSupplyPortNetwork.realized_rail_exists {ω x L k q H}
    (M : UniformSupplyPortNetwork ω x L (box (0,0) (uniformSupplyOuter L (k+2) q H)))
    (T : ∀ w, UniformSupplySiteTree M w) (hL : 1 ≤ L)
    (C : ∀ i : Fin (k+2),
      UniformSupplyRealizedRing M T (uniformSupplyRingRadius L (k+2) q H i))
    (j : Fin q) :
    ∃ v : Fin (uniformSupplyOuter L (k+2) q H - uniformSupplyInner L q H + 1) →
        box (0,0) (uniformSupplyOuter L (k+2) q H),
      (∀ i, (v i).val = uniformSupplyCoarseRail _ _ (j.val:ℤ) i) ∧
      ∃ F : UniformSupplyLinearPorts v, ∃ R : UniformSupplyLinearPieces M F T,
      ∃ s : Vertex, ∃ d : ℕ, 0 < d ∧ ∃ Q : SAW s d, isOpenWalk ω Q ∧
        endpointWalkTrace Q ⊆ closedAnnulus (C 0).circle.disk (C (Fin.last (k+1))).circle.disk ∧
        endpointWalkTrace Q ∩ (C 0).circle.disk.boundary = {endpointVertexPoint s} ∧
        endpointWalkTrace Q ∩ (C (Fin.last (k+1))).circle.disk.boundary =
          {endpointVertexPoint (Q.vertices (Fin.last d))} ∧
        endpointWalkTrace Q ⊆ ((⋃ i, endpointWalkTrace (R.localPath i)) ∪
          ⋃ i, endpointWalkTrace (R.corridorPath i)) ∧
        (∀ i, IsConnected (endpointWalkTrace Q ∩ (C i).circle.disk.boundary)) ∧
        ∃ f : Fin (k+2) → Fin (d+1), StrictMono f ∧
          ∀ i, endpointVertexPoint (Q.vertices (f i)) ∈ (C i).circle.disk.boundary := by
  classical
  obtain ⟨v,F,hv,hS₁,hS₂,hE₁,hE₂,hstep,R,_,_,_,_,_⟩ := M.lift_horizontal_rail T hL j
  have hinj : Function.Injective v := by
    intro i k h
    have hh := congrArg Subtype.val h
    rw [hv,hv] at hh
    exact uniformSupplyCoarseRail_injective _ _ _ hh
  obtain ⟨m,P,hPo,_,hPt,A,hA,hstrict,hWin⟩ := R.lifted_path_ordered hL hinj
  have coi (i : Fin (k+2)) := uniformSupply_mesh_ring_rail_contact hL i j (C i).v_eq hv
    (C i).pieces R (C i).coherent hstep ⟨hS₁,hS₂⟩ ⟨hE₁,hE₂⟩
  choose a b hb ht hw using coi
  have exactContact (i : Fin (k+2)) :
      endpointWalkTrace P ∩ (C i).circle.disk.boundary =
        endpointWalkTrace ((C i).pieces.localPath (a i)) ∩ endpointWalkTrace (R.localPath (b i)) := by
    rw [hPt,(C i).literal_boundary,inter_comm]
    exact ht i
  have hExist (i : Fin (k+2)) : ∃ d : ℕ, ∃ z : Vertex, ∃ W : SAW z d,
      isOpenWalk ω W ∧ endpointWalkTrace W = endpointWalkTrace P ∩ (C i).circle.disk.boundary := by
    obtain ⟨d,_,z,W,ho,hW⟩ := hw i
    exact ⟨d,z,W,ho,hW.trans (exactContact i).symm⟩
  have hWindow (i : Fin (k+2)) : endpointWalkTrace P ∩ (C i).circle.disk.boundary ⊆
      endpointWalkSection P (A (b i)) (A (b i)+R.localLength (b i)) := by
    rw [exactContact,uniformSupply_trace_of_vertex_window P (R.localPath (b i))
      (A (b i)) (hA (b i)) (hWin (b i))]
    exact inter_subset_right
  have hSep (i l : Fin (k+2)) (hil : i < l) :
      A (b i)+R.localLength (b i) < A (b l) := by
    apply hstrict
    rw [hb,hb]
    exact Nat.mul_lt_mul_of_pos_left hil (by decide)
  have hNest : (C (Fin.last (k+1))).circle.disk.closedDisk ⊆ (C 0).circle.disk.openDisk :=
    (C (Fin.last (k+1))).strictly_inside (C 0) hL
      (uniformSupply_ringRadius_strict L (k+2) q H (by simp))
  obtain ⟨a',b',hab,Q,hQ,hEnd,hTrace,hAnn,hO,hI,hMid,hSub,hCon,f,hf,hmem⟩ :=
    uniformSupply_trim_preserving_contacts P hPo (fun i => (C i).circle) hNest
      (fun i => A (b i)) (fun i => A (b i)+R.localLength (b i)) hSep hExist hWindow
  refine ⟨v,hv,F,R,_,b'.val-a'.val,by omega,Q,hQ,hAnn,hO,?_,?_,hCon,f,hf,hmem⟩
  · rwa [hEnd]
  · exact hSub.trans hPt.le

end Q23.Repair
#print axioms Q23.Repair.UniformSupplyPortNetwork.realized_rail_exists
