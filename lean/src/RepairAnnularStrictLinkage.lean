import RepairAnnularStrictAttach

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph} {m n : ℕ} {A : AnnularPointGrid G n}

/-- Two spare rows remove all original boundary-row contacts other than
the prescribed endpoints. The actual strict crop and restored rail
buffers retain the original strict graph support. -/
theorem coherent_grid_strict_prescribed_linkage (D : AnnularGridCoordinates A) (hm : m+1 ≤ n)
    (x y : Fin (m+1) ↪ Fin (2*n+2))
    (hx : StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (x 0) (x i.succ)))
    (hy : StrictMono (fun i : Fin m => cycleForwardDistance (2*n+2) (y 0) (y i.succ))) :
    ∃ P : Fin (m+1) → GraphPath G,
      (∀ i, (P i).start = (A.rail (x i)).start ∧ (P i).finish = (A.rail (y i)).finish ∧
        (P i).edgeSet ⊆ A.edgeSupport ∧
        (P i).vertexSet ∩ (A.row 0).vertexSet ⊆ {(P i).start} ∧
        (P i).vertexSet ∩ (A.row (Fin.last (2*n+1))).vertexSet ⊆ {(P i).finish}) ∧
      ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet := by
  classical
  let S := Finset.univ.map x ∪ Finset.univ.map y
  have hsize : S.card ≤ 2*m+2 := by
    have h := Finset.card_union_le (Finset.univ.map x) (Finset.univ.map y)
    simp at h
    exact h.trans (by omega)
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq
    (show S ⊆ Finset.univ from Finset.subset_univ _) hsize (by simp; omega)
  let e := T.orderIsoOfFin hT
  let f := T.orderEmbOfFin hT
  have hxt (i : Fin (m+1)) : x i ∈ T :=
    hST (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hyt (i : Fin (m+1)) : y i ∈ T :=
    hST (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  let x' : Fin (m+1) ↪ Fin (2*m+2) :=
    ⟨fun i => e.symm ⟨x i,hxt i⟩,fun i j h => x.injective (congrArg Subtype.val (e.symm.injective h))⟩
  let y' : Fin (m+1) ↪ Fin (2*m+2) :=
    ⟨fun i => e.symm ⟨y i,hyt i⟩,fun i j h => y.injective (congrArg Subtype.val (e.symm.injective h))⟩
  have hex (i : Fin (m+1)) : f (x' i) = x i := by
    change (e (e.symm (⟨x i,hxt i⟩ : T))).val = x i
    simp
  have hey (i : Fin (m+1)) : f (y' i) = y i := by
    change (e (e.symm (⟨y i,hyt i⟩ : T))).val = y i
    simp
  have hx' : StrictMono (fun i : Fin m => cycleForwardDistance (2*m+2) (x' 0) (x' i.succ)) := by
    intro i j h
    apply (cyclic_distance_order_subsequence f _ _ _).mpr
    simpa only [hex] using hx h
  have hy' : StrictMono (fun i : Fin m => cycleForwardDistance (2*m+2) (y' 0) (y' i.succ)) := by
    intro i j h
    apply (cyclic_distance_order_subsequence f _ _ _).mpr
    simpa only [hey] using hy h
  obtain ⟨Q,hQ,hd⟩ := coherent_grid_prescribed_linkage (strictCropCoords D hm f) x' y' hx' hy'
  obtain ⟨P,hP,hdP⟩ := strict_crop_attach_family D hm f x' y' Q hQ hd
  exact ⟨P,fun i => by simpa only [hex,hey] using hP i,hdP⟩

#print axioms coherent_grid_strict_prescribed_linkage
end Q23.Repair.AnnularSlit
