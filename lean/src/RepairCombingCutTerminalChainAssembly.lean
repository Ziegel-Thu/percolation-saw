import RepairCombingCutGeometricBandChain
import RepairCombingCutTerminalFaceRoutes
import RepairCombingCutOrderedPacking

open Set
namespace Q23.Repair

private theorem inner_and_band {D B : JordanDisk} (nest : D.closedDisk ⊆ B.openDisk) :
    D.closedDisk ∪ closedAnnulus B D = B.closedDisk := by
  have hB : B.openDisk ⊆ B.closedDisk := B.closure_openDisk ▸ subset_closure
  have hD : D.openDisk ⊆ D.closedDisk := D.closure_openDisk ▸ subset_closure
  ext x
  constructor
  · exact fun h => h.elim (fun h => hB (nest h)) And.left
  · intro h
    by_cases hc : x ∈ D.closedDisk
    · exact Or.inl hc
    · exact Or.inr ⟨h,fun hp => hc (hD hp)⟩

private theorem inner_inter_band_subset {D B : JordanDisk} :
    D.closedDisk ∩ closedAnnulus B D ⊆ D.boundary := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact fun _ h => ⟨h.1,h.2.2⟩

/-- If the innermost actual band and the already-placed interior chain
have the specified physical scopes, their attachments are on exactly
the actual inner seam. The resulting chain has the full closed-disk
scope at the last seam. -/
theorem append_inner_terminal_to_geometric_chain {G : FiniteMultigraph} {cap : ℕ}
    (A M : PlacedBandChain G cap) (vertex : G.Vertex → Plane) (mid : G.Edge → Plane)
    {D B : JordanDisk} (nest : D.closedDisk ⊆ B.openDisk)
    (vA : A.scope = vertex ⁻¹' D.closedDisk)
    (eA : A.E = mid ⁻¹' D.closedDisk)
    (vM : M.scope = vertex ⁻¹' closedAnnulus B D)
    (eM : M.E = mid ⁻¹' closedAnnulus B D)
    (a : A.exit = vertex ⁻¹' D.boundary)
    (m : M.entry = vertex ⁻¹' D.boundary) :
    ∃ C : PlacedBandChain G cap,
      C.scope = vertex ⁻¹' B.closedDisk ∧ C.E = mid ⁻¹' B.closedDisk ∧ C.exit = M.exit := by
  have ov : A.scope ∩ M.scope ⊆ A.exit ∩ M.entry := by
    rw [vA,vM,a,m]
    intro x h
    have h' := inner_inter_band_subset (D := D) (B := B) (show vertex x ∈ _ from h)
    exact ⟨h',h'⟩
  have f := A.append_fields M ov
  refine ⟨A.append M ov,?_,?_,f.2.2.2⟩
  · rw [f.2.1,vA,vM,← preimage_union,inner_and_band nest]
  · rw [f.1,eA,eM,← preimage_union,inner_and_band nest]

/-- The last physical outer-band attachment supplies the entire graph.
It applies also when there is just one seam and no interior band. -/
theorem complete_with_outer_terminal {G : FiniteMultigraph} {cap : ℕ}
    (C O : PlacedBandChain G cap) (vertex : G.Vertex → Plane) (mid : G.Edge → Plane)
    (B : JordanDisk)
    (vC : C.scope = vertex ⁻¹' B.closedDisk) (eC : C.E = mid ⁻¹' B.closedDisk)
    (vO : O.scope = vertex ⁻¹' B.openDiskᶜ) (eO : O.E = mid ⁻¹' B.openDiskᶜ)
    (c : C.exit = vertex ⁻¹' B.boundary) (o : O.entry = vertex ⁻¹' B.boundary) :
    ∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G cap J) := by
  have ov : C.scope ∩ O.scope ⊆ C.exit ∩ O.entry := by
    rw [vC,vO,c,o]
    intro x h
    have h' : vertex x ∈ B.boundary := by
      rw [B.boundary_eq_closed_sdiff_open]
      exact h
    exact ⟨h',h'⟩
  have cover : B.closedDisk ∪ B.openDiskᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ B.openDisk
    · exact Or.inl ((B.closure_openDisk ▸ subset_closure) h)
    · exact Or.inr h
  have f := C.append_fields O ov
  apply (C.append O ov).complete
  · rw [f.1,eC,eO,← preimage_union,cover,preimage_univ]
  · rw [f.2.1,vC,vO,← preimage_union,cover,preimage_univ]

/-- A nonempty ordered physical packing, equipped with the two exact
terminal bands and the exact intervening bands, supplies full bags.
The argument does not assume the two terminal constructions. -/
theorem ordered_physical_bands_complete {G : FiniteMultigraph} {cap n : ℕ}
    (disk : Fin (n+1) → JordanDisk) (vertex : G.Vertex → Plane) (mid : G.Edge → Plane)
    (nest : ∀ i : Fin n, (disk i.castSucc).closedDisk ⊆ (disk i.succ).openDisk)
    (A O : PlacedBandChain G cap)
    (vA : A.scope = vertex ⁻¹' (disk 0).closedDisk)
    (eA : A.E = mid ⁻¹' (disk 0).closedDisk)
    (a : A.exit = vertex ⁻¹' (disk 0).boundary)
    (vO : O.scope = vertex ⁻¹' (disk (Fin.last n)).openDiskᶜ)
    (eO : O.E = mid ⁻¹' (disk (Fin.last n)).openDiskᶜ)
    (o : O.entry = vertex ⁻¹' (disk (Fin.last n)).boundary)
    (interior : ∀ i : Fin n, ∃ M : PlacedBandChain G cap,
      M.scope = vertex ⁻¹' closedAnnulus (disk i.succ) (disk i.castSucc) ∧
      M.E = mid ⁻¹' closedAnnulus (disk i.succ) (disk i.castSucc) ∧
      M.entry = vertex ⁻¹' (disk i.castSucc).boundary ∧
      M.exit = vertex ⁻¹' (disk i.succ).boundary) :
    ∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G cap J) := by
  have pieces (k : ℕ) (hk : k ≤ n) :
      ∃ C : PlacedBandChain G cap,
        C.scope = vertex ⁻¹' (disk ⟨k,by omega⟩).closedDisk ∧
        C.E = mid ⁻¹' (disk ⟨k,by omega⟩).closedDisk ∧
        C.exit = vertex ⁻¹' (disk ⟨k,by omega⟩).boundary := by
    induction k with
    | zero => exact ⟨A,vA,eA,a⟩
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      obtain ⟨C,vC,eC,c⟩ := ih (by omega)
      obtain ⟨M,vM,eM,m,q⟩ := interior i
      obtain ⟨P,hv,he,hx⟩ := append_inner_terminal_to_geometric_chain C M vertex mid
        (nest i) vC eC vM eM c m
      exact ⟨P,hv,he,hx.trans q⟩
  obtain ⟨C,hv,he,hx⟩ := pieces n le_rfl
  exact complete_with_outer_terminal C O vertex mid (disk (Fin.last n)) hv he vO eO hx o

/-- Composition for a nonempty *actual unordered* essential seam
packing. The two terminal low-width obligations are separate and only
asked at the relevant extremum. -/
theorem complete_bags_from_nonempty_physical_packing
    {G : FiniteMultigraph} {cap : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ι → JordanDisk) (marker : Plane) (inside : ∀ i, marker ∈ (D i).openDisk)
    (dis : Pairwise (fun i j => Disjoint (D i).boundary (D j).boundary))
    (v : G.Vertex → Plane) (e : G.Edge → Plane)
    (mkInner : ∀ i, (∀ j, (D i).closedDisk ⊆ (D j).closedDisk) →
      ∃ A : PlacedBandChain G cap, A.scope = v ⁻¹' (D i).closedDisk ∧
        A.E = e ⁻¹' (D i).closedDisk ∧ A.exit = v ⁻¹' (D i).boundary)
    (mkOuter : ∀ i, (∀ j, (D j).closedDisk ⊆ (D i).closedDisk) →
      ∃ O : PlacedBandChain G cap, O.scope = v ⁻¹' (D i).openDiskᶜ ∧
        O.E = e ⁻¹' (D i).openDiskᶜ ∧ O.entry = v ⁻¹' (D i).boundary)
    (mkInterior : ∀ i j, (D i).closedDisk ⊆ (D j).openDisk →
      (∀ l, (D l).closedDisk ⊆ (D i).closedDisk ∨ (D j).closedDisk ⊆ (D l).closedDisk) →
        ∃ M : PlacedBandChain G cap, M.scope = v ⁻¹' closedAnnulus (D j) (D i) ∧
          M.E = e ⁻¹' closedAnnulus (D j) (D i) ∧
          M.entry = v ⁻¹' (D i).boundary ∧ M.exit = v ⁻¹' (D j).boundary) :
    ∃ (J : Type) (_ : PartialOrder J), Nonempty (AnnularSectionBags G cap J) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := ι)))
  obtain ⟨f,hf⟩ := ordered_essential_seams D marker inside dis
  let t : Fin (n+1) ≃ ι := (finCongr hn.symm).trans f
  have h (i j : Fin (n+1)) (hij : i < j) : (D (t i)).closedDisk ⊆ (D (t j)).openDisk :=
    hf _ _ hij
  have mono {i j : Fin (n+1)} (hij : i ≤ j) : (D (t i)).closedDisk ⊆ (D (t j)).closedDisk :=
    (lt_or_eq_of_le hij).elim (fun g =>
      (h i j g).trans ((D (t j)).closure_openDisk ▸ subset_closure))
      (fun g => g ▸ subset_rfl)
  obtain ⟨A,vA,eA,a⟩ := mkInner (t 0) (fun j => by
    obtain ⟨i,rfl⟩ := t.surjective j
    exact mono (Fin.zero_le i))
  obtain ⟨O,vO,eO,o⟩ := mkOuter (t (Fin.last n)) (fun j => by
    obtain ⟨i,rfl⟩ := t.surjective j
    exact mono (Fin.le_last i))
  apply ordered_physical_bands_complete (D ∘ t) v e (fun i => h _ _ i.castSucc_lt_succ) A O
    vA eA a vO eO o
  intro i
  exact mkInterior _ _ (h _ _ i.castSucc_lt_succ) (ordered_essential_seams_consecutive D t h i)

end Q23.Repair
#print axioms Q23.Repair.append_inner_terminal_to_geometric_chain
#print axioms Q23.Repair.complete_with_outer_terminal
#print axioms Q23.Repair.ordered_physical_bands_complete
#print axioms Q23.Repair.complete_bags_from_nonempty_physical_packing
