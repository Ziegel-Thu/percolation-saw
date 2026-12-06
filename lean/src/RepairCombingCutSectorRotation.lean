import RepairCombingCutSectorFaceAdjacency
import RepairCombingCutDualRotation

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Physical record of an original endpoint incidence. The two face
labels are read from actual windows on opposite angular sides of the
outgoing radial stub. -/
structure DartSectorWindows (full : List Piece) (x d : GeoPlane) (r : ℝ) where
  rayCW : GeoPlane
  rayCCW : GeoPlane
  cw : EdgeSideWindow full rayCW
  ccw : EdgeSideWindow full rayCCW
  sw : ℝ
  sc : ℝ
  sw_pos : 0 < sw
  sc_pos : 0 < sc
  cw_point : cw.p = x+sw • d
  ccw_point : ccw.p = x+sc • d
  cw_near : dist cw.p x < r
  ccw_near : dist ccw.p x < r
  cw_sign : det d rayCW < 0
  ccw_sign : 0 < det d rayCCW

/-- Physical sector adjacency produces the required cyclic incidence
certificate around a vertex of degree at least two, including the last
sector back to the first. The orientation of each named edge's stored
pair may be arbitrary. -/
theorem dualRotation_of_actual_radial_windows
    {G : FiniteMultigraph} (full : List Piece) (v : G.Vertex) (x : GeoPlane) (r : ℝ)
    (h : IsLocalRadius (cover full) x r)
    (hfin : (localDirs (cover full) x).Finite)
    (n : ℕ) (hn : 0 < n) (hcard : Nat.card (localDirs (cover full) x) = n+1)
    (dir : PrimalIncidentDart G v ≃ localDirs (cover full) x)
    (W : ∀ k : PrimalIncidentDart G v, DartSectorWindows full x (dir k).val r)
    (left right : G.Edge → OverlayFace full)
    (correct : ∀ k : PrimalIncidentDart G v,
      (left k.val.1 = OverlayFace.plus (W k).cw ∧ right k.val.1 = OverlayFace.plus (W k).ccw) ∨
      (right k.val.1 = OverlayFace.plus (W k).cw ∧ left k.val.1 = OverlayFace.plus (W k).ccw)) :
    Nonempty (DualFaceRotation left right v) := by
  obtain ⟨f,hf⟩ := exists_sector_cyclic_index _ hfin (fun _ => isDirection_of_mem_localDirs)
    n hcard hn
  let d := f.trans dir.symm
  let corner (i : Fin (n+1)) := OverlayFace.plus (W (d i)).cw
  refine ⟨⟨n,d,corner,?_⟩⟩
  intro i
  have ht : IsSectorPair (localDirs (cover full) x) (dir (d i)).val (dir (d (i+1))).val := by
    simpa only [d,Equiv.trans_apply,Equiv.apply_symm_apply] using hf i
  let B := W (d i)
  let C := W (d (i+1))
  have link : OverlayFace.plus B.ccw = OverlayFace.plus C.cw :=
    consecutive_radial_windows_share_face h ht B.ccw C.cw B.sc_pos C.sw_pos
      B.ccw_point C.cw_point B.ccw_near C.cw_near B.ccw_sign C.cw_sign
  rcases correct (d i) with hh|hh
  · exact Or.inl ⟨hh.1,hh.2.trans link⟩
  · exact Or.inr ⟨hh.1,hh.2.trans link⟩

end Q23.Repair
#print axioms Q23.Repair.dualRotation_of_actual_radial_windows
