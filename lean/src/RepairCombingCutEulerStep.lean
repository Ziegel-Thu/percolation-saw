import RepairCombingCutFaceCountMonotone
import RepairCombingCutAtomicDrawing

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- The two actual faces of a window differ when the crossed piece
belongs to a closed original sub-frontier. This only needs geometric
crossing parity, not the Euler formula or a formal Jordan polygon
normalization for the complete frontier. -/
theorem OverlayFace.window_distinct_of_closed_frontier
    {full E : List Piece} (sub : E ⊆ full) (hn : E.Nodup)
    {u : GeoPlane} (W : EdgeSideWindow full u)
    (hlev : ∀ P ∈ E, hgt u P.1 ≠ hgt u P.2)
    (close : IsClosedChain E) (he : (W.a,W.b) ∈ E) :
    OverlayFace.minus W ≠ OverlayFace.plus W := by
  classical
  let z := W.p-W.t₀ • u
  let w := W.p+W.t₀ • u
  have hz : z ∈ W.minusFace := W.nearby_minus W.tpos le_rfl
  have hw : w ∈ W.plusFace := W.nearby_plus W.tpos le_rfl
  have hflip := (W.frontier_step sub hn hz hw).parity_eq W.dir_unit hlev close
  rw [decide_eq_true he] at hflip
  intro heq
  have hW : W.minusFace = W.plusFace := congrArg Subtype.val heq
  have hz' : z ∈ W.plusFace := hW ▸ hz
  have hev : (W.plusFace : Set GeoPlane) ⊆ (cover E)ᶜ :=
    (connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr (cover_subset_of_piece_subset sub))
  have eq := parity_eq_of_isPreconnected W.dir_unit hlev close isPreconnected_connectedComponentIn
    (fun _ h => hev h) hz' hw
  rw [eq,add_self_zmod_two] at hflip
  exact (by decide : (0 : ZMod 2) ≠ 1) hflip

namespace LabelledAtomicDrawing

local instance (G : FiniteMultigraph) : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))

variable {G : FiniteMultigraph} {full : List Piece} (A : LabelledAtomicDrawing G full)

noncomputable def atomicPieces (S : Finset G.Edge) : List Piece :=
  S.toList.map (fun e => (A.labels e).val)

theorem mem_atomicPieces {S : Finset G.Edge} {P : Piece} :
    P ∈ A.atomicPieces S ↔ ∃ e ∈ S, (A.labels e).val = P := by
  simp only [atomicPieces,List.mem_map,Finset.mem_toList]

theorem atomicPieces_subset {S T : Finset G.Edge} (h : S ⊆ T) :
    A.atomicPieces S ⊆ A.atomicPieces T := by
  intro p hp
  obtain ⟨e,he,hP⟩ := A.mem_atomicPieces.mp hp
  exact A.mem_atomicPieces.mpr ⟨e,h he,hP⟩

theorem atomicPieces_subset_full (S : Finset G.Edge) : A.atomicPieces S ⊆ full := by
  intro p hp
  obtain ⟨e,_,rfl⟩ := A.mem_atomicPieces.mp hp
  exact (A.labels e).property

theorem atomicPieces_nodup (S : Finset G.Edge) : (A.atomicPieces S).Nodup :=
  S.nodup_toList.map (fun _ _ h => A.labels.injective (Subtype.ext h))

theorem atomicPieces_clean (S : Finset G.Edge) (c : CleanAtomicOverlay full) :
    CleanAtomicOverlay (A.atomicPieces S) :=
  ⟨A.atomicPieces_nodup S,fun P h => c.nondeg _ (A.atomicPieces_subset_full _ h),
    fun P h Q h' hne => c.interiors_avoid _ (A.atomicPieces_subset_full _ h)
      _ (A.atomicPieces_subset_full _ h') hne⟩

theorem atomicPieces_closed_of_even (S : Finset G.Edge)
    (h : ∀ v, frontierDegreeParity S v = 0) : IsClosedChain (A.atomicPieces S) := by
  have hh := evenFrontier_polygonal_closed S h A.point (fun e => [(A.labels e).val]) (by
    intro e he f
    rw [A.endpoints]
    simp)
  have eq (l : List G.Edge) :
      l.flatMap (fun e => [(A.labels e).val]) = l.map (fun e => (A.labels e).val) := by
    induction l with
    | nil => rfl
    | cons e l ih => simp [ih]
  rw [eq] at hh
  exact hh

/-- A named atomic edge in an actual original cycle is necessarily
two-sided in the full selected drawing. Adding such an edge strictly
increases the number of faces. -/
theorem face_count_insert_cycle_edge
    (clean : CleanAtomicOverlay full)
    (S : Finset G.Edge) (e : G.Edge) (he : e ∉ S)
    (C : GraphCycle G) (hC : C.edgeFinset ⊆ insert e S) (heC : e ∈ C.edgeFinset) :
    Nat.card (OverlayFace (A.atomicPieces S)) <
      Nat.card (OverlayFace (A.atomicPieces (insert e S))) := by
  classical
  let small := A.atomicPieces S
  let large := A.atomicPieces (insert e S)
  have hs : small ⊆ large := A.atomicPieces_subset (Finset.subset_insert _ _)
  have hl : CleanAtomicOverlay large := A.atomicPieces_clean _ clean
  obtain ⟨d,hd,hL⟩ := exists_direction_hgt_ne large hl.nondeg
  let P := (A.labels e).val
  have hP : P ∈ large := A.mem_atomicPieces.mpr ⟨e,Finset.mem_insert_self _ _,rfl⟩
  let z : openSegment ℝ P.1 P.2 := ⟨midpoint ℝ P.1 P.2,midpoint_mem_openSegment _ _⟩
  let W := (atomicWindowAt hl d hd hL P hP z).val
  have hww := (atomicWindowAt hl d hd hL P hP z).property
  have hW : W.a = P.1 ∧ W.b = P.2 := ⟨hww.1,hww.2.1⟩
  have hPout : (W.a,W.b) ∉ small := by
    intro hm
    obtain ⟨f,hf,heq⟩ := A.mem_atomicPieces.mp hm
    have ef : f = e := A.labels.injective (Subtype.ext (by simpa only [hW.1,hW.2] using heq))
    exact he (ef ▸ hf)
  have htwo := OverlayFace.window_distinct_of_closed_frontier
    (A.atomicPieces_subset hC) (A.atomicPieces_nodup C.edgeFinset) W
    (fun Q hQ => hL Q (A.atomicPieces_subset hC hQ))
    (A.atomicPieces_closed_of_even C.edgeFinset C.even_incidence)
    (A.mem_atomicPieces.mpr ⟨e,heC,by simp only [hW.1,hW.2]; rfl⟩)
  exact OverlayFace.face_count_strict_of_removed_two_sided_piece hs hl.nondeg
    (A.atomicPieces_clean _ clean) hl W hPout htwo

end LabelledAtomicDrawing
end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.face_count_insert_cycle_edge
