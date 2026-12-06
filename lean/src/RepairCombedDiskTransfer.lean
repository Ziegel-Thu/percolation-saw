import RepairCombedDiskSections
import RepairCombedDiskWalkIndex
import RepairCombedDiskNativeContact

open Set
namespace Q23.Repair

/-- A native simple rail crossing reappears as a contiguous run of the
actual walk. Every bond, including the two off-row steps, is transported
by its midpoint and not merely by connectivity of the contact. -/
theorem combed_transfer_native_crossing {a q : ℕ} {v : Vertex} {n : ℕ}
    (B : PhysicalBand a q) (Q : SAW v n)
    (b : ℕ) (hfit : 2*b+2 ≤ a) (i : Fin a)
    (hi₁ : b+1 < i.val) (hi₂ : i.val+1 < a-1-b)
    (S : Finset (Fin q))
    (htrace : endpointWalkTrace Q ∩ B.railData.toWeakRailedAnnulus.trimOpen b hfit =
      (⋃ j ∈ S, B.annulus.drawing.pathImage (B.railData.rail j)) ∩
        B.railData.toWeakRailedAnnulus.trimOpen b hfit)
    (j : Fin q) (hj : j ∈ S)
    (K : CombedNativeRailContact B i j) :
    ∃ u w : ℕ, endpointTrueCrossing (B.endpointCircle i).disk Q u w ∧
      endpointWalkSection Q u w =
        (B.endpointCircle i).disk.boundary ∩ B.annulus.drawing.pathImage (B.railData.rail j) := by
  have hm := K.two_le
  let W := K.vertex
  have he (k : Fin K.m) :
      ∃ l : Fin n, edgeOfAdjacent (Q.vertices l.castSucc) (Q.vertices l.succ) (Q.adjacent l) =
        edgeOfAdjacent (W k.castSucc) (W k.succ) (K.adjacent k) := by
    by_cases h₀ : 0 < k.val
    · exact (combed_row_local_bonds B Q b hfit i hi₁ hi₂ S htrace _ _ (K.adjacent k)
        (K.middle_on k.castSucc h₀ k.isLt)).mpr ⟨j,hj,K.bonds k⟩
    · have h : latticeAdj (W k.succ) (W k.castSucc) := by
        have h' := K.adjacent k
        unfold latticeAdj at h' ⊢
        rw [← Int.natAbs_neg ((W k.succ).1 - (W k.castSucc).1),
            ← Int.natAbs_neg ((W k.succ).2 - (W k.castSucc).2), neg_sub, neg_sub]
        exact h'
      have hb : edgeOfAdjacent (W k.succ) (W k.castSucc) h =
          edgeOfAdjacent (W k.castSucc) (W k.succ) (K.adjacent k) :=
        Subtype.ext Sym2.eq_swap
      have hz : endpointVertexPoint (W k.succ) ∈ (B.endpointCircle i).disk.boundary :=
        K.middle_on k.succ (by simp) (by simp; omega)
      obtain ⟨l,hl⟩ := (combed_row_local_bonds B Q b hfit i hi₁ hi₂ S htrace _ _ h hz).mpr
        ⟨j,hj,by simpa only [hb] using K.bonds k⟩
      exact ⟨l,hl.trans hb⟩
  choose L hL using he
  have hends (k : Fin K.m) :
      (Q.vertices (L k).castSucc = W k.castSucc ∧ Q.vertices (L k).succ = W k.succ) ∨
      (Q.vertices (L k).castSucc = W k.succ ∧ Q.vertices (L k).succ = W k.castSucc) :=
    Sym2.eq_iff.mp (congrArg Subtype.val (hL k))
  have hv (k : Fin (K.m+1)) : ∃ l : Fin (n+1), Q.vertices l = W k := by
    by_cases hk : k.val < K.m
    · let p : Fin K.m := ⟨k.val,hk⟩
      have hp : p.castSucc = k := Fin.ext rfl
      rcases hends p with h|h
      · exact ⟨(L p).castSucc,h.1.trans (congrArg W hp)⟩
      · exact ⟨(L p).succ,h.2.trans (congrArg W hp)⟩
    · let p : Fin K.m := ⟨K.m-1,by omega⟩
      have hp : p.succ = k := Fin.ext (by simp [p]; have := k.isLt; omega)
      rcases hends p with h|h
      · exact ⟨(L p).succ,h.2.trans (congrArg W hp)⟩
      · exact ⟨(L p).castSucc,h.1.trans (congrArg W hp)⟩
  choose F hF using hv
  have hFi : Function.Injective F := fun p q h =>
    K.vertex_injective ((hF p).symm.trans ((congrArg Q.vertices h).trans (hF q)))
  have hstep (k : Fin K.m) : (F k.succ).val = (F k.castSucc).val+1 ∨
      (F k.succ).val+1 = (F k.castSucc).val := by
    rcases hends k with h|h
    · have h₁ := Q.injective (h.1.trans (hF k.castSucc).symm)
      have h₂ := Q.injective (h.2.trans (hF k.succ).symm)
      exact Or.inl (by rw [← h₁,← h₂]; rfl)
    · have h₁ := Q.injective (h.1.trans (hF k.succ).symm)
      have h₂ := Q.injective (h.2.trans (hF k.castSucc).symm)
      exact Or.inr (by rw [← h₁,← h₂]; rfl)
  have hwhole : combedIndexContactTrace W =
      (B.endpointCircle i).disk.boundary ∩ B.annulus.drawing.pathImage (B.railData.rail j) := K.whole
  have hs : combedIndexContactTrace W ⊆ (B.endpointCircle i).disk.boundary := by
    rw [hwhole]
    exact inter_subset_left
  obtain ⟨u,w,h₁,h₂⟩ := combed_walk_indexed_interval Q (B.endpointCircle i).disk W hm F hFi hF hstep K.opposite hs
  exact ⟨u,w,h₁,h₂.trans hwhole⟩

/-- Closed source-faithful application of native contact extraction to the
per-rail statement. The latter already assembles to the exact ≤2 claim. -/
theorem combed_one_rail_of_native
    (native : ∀ {a q : ℕ} (B : PhysicalBand a q) (i : Fin a),
      0 < i.val → i.val+1 < a → ∀ j : Fin q, Nonempty (CombedNativeRailContact B i j)) :
    CombedOneRailCrossing := by
  intro a q v m B Q b hfit i hi₁ hi₂ S _ _ htrace j hj
  obtain ⟨K⟩ := native B i (by omega) (by omega) j
  exact combed_transfer_native_crossing B Q b hfit i hi₁ hi₂ S htrace j hj K

end Q23.Repair
#print axioms Q23.Repair.combed_transfer_native_crossing
#print axioms Q23.Repair.combed_one_rail_of_native
