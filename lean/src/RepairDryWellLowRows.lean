import RepairDryWellCircleRows

open Set
namespace Q23.Repair

/-- At or below the top, the only points of the literal circle in the
ordinary closed side are leg contacts (zero or one by the dry-well data). -/
theorem DryWell.low_circle_row_eq_contacts {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i : Fin W.legCount) (k : Fin w) (hk : k.val ≤ (W.level i).val) :
    (W.cycles.circle k).disk.boundary ∩ W.ordinarySide i =
      (W.cycles.circle k).disk.boundary ∩ D.drawing.pathImage (W.leg i) := by
  let J := (W.cycles.circle k).disk
  let I := (W.cycles.circle ⟨0,W.w_positive⟩).disk
  let R := D.drawing.pathImage (W.leg i)
  obtain ⟨S⟩ := D.drawing.exists_drawn_closedCrosscutSides D.disk (W.leg i)
    (W.leg_nontrivial i) (W.leg_edges_local i) (W.leg_start_on_boundary i)
    (W.leg_finish_on_boundary i) (W.leg_interior_inside i)
  have oc (U : JordanDisk) : U.openDisk ⊆ U.closedDisk := by
    rintro x ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  have hJ : J.openDisk ⊆ D.disk.closedDisk \ R :=
    fun x h => ⟨oc _ (W.cycles_strictly_inside k (oc _ h)),
      fun hr => disjoint_left.mp (W.leg_avoids_open_through_level i k hk) hr h⟩
  have hIJ : I.openDisk ⊆ J.openDisk := by
    by_cases h : k.val = 0
    · have eq : k = ⟨0,W.w_positive⟩ := Fin.ext h
      change I.openDisk ⊆ (W.cycles.circle k).disk.openDisk
      rw [eq]
    · exact (oc I).trans (W.cycles.nesting ⟨0,W.w_positive⟩ k (by change 0 < k.val; omega))
  have hI := S.awaySide_eq_either I.openDisk_isConnected (hIJ.trans hJ)
  have hJ' := S.awaySide_eq_either J.openDisk_isConnected hJ
  have finish (A B : JordanDisk) (hAB : A.closedDisk ∩ B.closedDisk = R)
      (hA : J.openDisk ⊆ A.closedDisk \ R) (hOrd : W.ordinarySide i = B.closedDisk) :
      J.boundary ∩ W.ordinarySide i = J.boundary ∩ R := by
    have hJac : J.closedDisk ⊆ A.closedDisk := by
      rw [← J.closure_openDisk]
      exact closure_minimal (hA.trans sdiff_subset) A.closedDisk_isClosed
    have hB : J.boundary ⊆ J.closedDisk := by
      rw [J.boundary_eq_closed_sdiff_open]
      exact sdiff_subset
    rw [hOrd]
    exact Subset.antisymm
      (fun x ⟨hb,hbc⟩ => ⟨hb,hAB ▸ ⟨hJac (hB hb),hbc⟩⟩)
      (fun x ⟨hb,hr⟩ =>
        ⟨hb,(show x ∈ A.closedDisk ∩ B.closedDisk from hAB.symm ▸ hr).2⟩)
  have cant (A B : JordanDisk) (hAB : A.closedDisk ∩ B.closedDisk = R)
      (hA : I.openDisk ⊆ A.closedDisk \ R) (hB : J.openDisk ⊆ B.closedDisk \ R) : False := by
    obtain ⟨x,hx⟩ := I.openDisk_isConnected.nonempty
    exact (hA hx).2 (hAB ▸ ⟨(hA hx).1,(hB (hIJ hx)).1⟩)
  change J.boundary ∩ W.ordinarySide i = J.boundary ∩ R
  rcases hI with ⟨hi,ha⟩|⟨hi,ha⟩ <;> rcases hJ' with ⟨hj,_⟩|⟨hj,_⟩
  · exact finish _ _ S.closed_inter hj ha
  · exact (cant _ _ S.closed_inter hi hj).elim
  · exact (cant _ _ ((inter_comm _ _).trans S.closed_inter) hi hj).elim
  · exact finish _ _ ((inter_comm _ _).trans S.closed_inter) hj ha

#print axioms DryWell.low_circle_row_eq_contacts
end Q23.Repair
