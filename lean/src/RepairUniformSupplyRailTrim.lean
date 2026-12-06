import RepairUniformSupplyRailAnnulus
import RepairUniformSupplyRailLift

open Set
namespace Q23.Repair

private theorem railTrace_single_boundary_of_one_vertex {s : Vertex} {n : ℕ}
    (P : SAW s n) (C : EndpointLatticeCircle) (i : Fin (n+1))
    (hv : ∀ k, endpointVertexPoint (P.vertices k) ∈ C.disk.boundary → k = i) :
    endpointWalkTrace P ∩ C.disk.boundary ⊆ {endpointVertexPoint (P.vertices i)} := by
  intro p hp
  obtain ⟨h,hp⟩ := hp
  rcases h with ⟨j,_,_,rfl⟩|⟨j,_,_,hh⟩
  · have he := hv j hp
    rw [he]
    exact mem_singleton _
  · have hp' := hp
    rw [← C.trace_eq_boundary] at hp'
    obtain ⟨k,hk⟩ := hp'
    let u := P.vertices j.castSucc
    let v := P.vertices j.succ
    let a := C.vertex k
    let b := C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k)
    have ha : endpointVertexPoint a ∈ C.disk.boundary := C.vertex_on_boundary _
    have hb : endpointVertexPoint b ∈ C.disk.boundary := C.vertex_on_boundary _
    have hne : edgeOfAdjacent u v (P.adjacent j) ≠ edgeOfAdjacent a b (C.adjacent k) := by
      intro he
      have hh : (edgeOfAdjacent u v (P.adjacent j)).val =
          (edgeOfAdjacent a b (C.adjacent k)).val := congrArg Subtype.val he
      change s(u,v) = s(a,b) at hh
      have hEnds : endpointVertexPoint u ∈ C.disk.boundary ∧
          endpointVertexPoint v ∈ C.disk.boundary := by
        rcases Sym2.eq_iff.mp hh with ⟨he,hf⟩|⟨he,hf⟩
        · exact ⟨he ▸ ha,hf ▸ hb⟩
        · exact ⟨he ▸ hb,hf ▸ ha⟩
      have he1 := (hv j.castSucc hEnds.1).trans (hv j.succ hEnds.2).symm
      have he2 := congrArg Fin.val he1
      simp only [Fin.val_castSucc, Fin.val_succ] at he2
      omega
    obtain ⟨hs,_⟩ := uniformSupply_lattice_segments_meet_at_ends
      (P.adjacent j) (C.adjacent k) hne hh hk
    rcases hs with hs|hs
    · change p = endpointVertexPoint u at hs
      rw [hs] at hp ⊢
      change endpointVertexPoint (P.vertices j.castSucc) ∈ _
      rw [hv j.castSucc hp]
      exact mem_singleton _
    · change p = endpointVertexPoint v at hs
      rw [hs] at hp ⊢
      change endpointVertexPoint (P.vertices j.succ) ∈ _
      rw [hv j.succ hp]
      exact mem_singleton _

/-- Last outer and first inner contact cuts retain an actual positive-length
open rail section, meeting the two boundary circles only at its named ends. -/
theorem uniformSupply_trim_ordered_rail {ω : Environment} {s : Vertex} {n : ℕ} (P : SAW s n)
    (hopen : isOpenWalk ω P) (O I : EndpointLatticeCircle)
    (hnest : I.disk.closedDisk ⊆ O.disk.openDisk)
    (hO : ∃ i : Fin (n+1), endpointVertexPoint (P.vertices i) ∈ O.disk.boundary)
    (hI : ∃ i : Fin (n+1), endpointVertexPoint (P.vertices i) ∈ I.disk.boundary)
    (horder : ∀ i j : Fin (n+1),
      endpointVertexPoint (P.vertices i) ∈ O.disk.boundary →
      endpointVertexPoint (P.vertices j) ∈ I.disk.boundary → i.val < j.val) :
    ∃ a b : Fin (n+1), a.val < b.val ∧
      ∃ Q : SAW (P.vertices a) (b.val-a.val), isOpenWalk ω Q ∧
        Q.vertices (Fin.last _) = P.vertices b ∧
        endpointWalkTrace Q = endpointWalkSection P a.val b.val ∧
        endpointWalkTrace Q ⊆ closedAnnulus O.disk I.disk ∧
        endpointWalkTrace Q ∩ O.disk.boundary = {endpointVertexPoint (P.vertices a)} ∧
        endpointWalkTrace Q ∩ I.disk.boundary = {endpointVertexPoint (P.vertices b)} := by
  classical
  let A := Finset.univ.filter (fun i : Fin (n+1) => endpointVertexPoint (P.vertices i) ∈ O.disk.boundary)
  let B := Finset.univ.filter (fun i : Fin (n+1) => endpointVertexPoint (P.vertices i) ∈ I.disk.boundary)
  have hA : A.Nonempty := by obtain ⟨i,hi⟩ := hO; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hB : B.Nonempty := by obtain ⟨i,hi⟩ := hI; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let a := A.max' hA
  let b := B.min' hB
  have ha : endpointVertexPoint (P.vertices a) ∈ O.disk.boundary :=
    (Finset.mem_filter.mp (A.max'_mem hA)).2
  have hb : endpointVertexPoint (P.vertices b) ∈ I.disk.boundary :=
    (Finset.mem_filter.mp (B.min'_mem hB)).2
  have hab := horder a b ha hb
  let Q := uniformSupply_saw_interval P a b hab.le
  obtain ⟨hEnd,hV,hE,hTrace⟩ := uniformSupply_saw_interval_support P a b hab.le
  have hQO : isOpenWalk ω Q := fun e he => hopen e (hE he)
  have hIndex (k : Fin (b.val-a.val+1)) : ∃ i : Fin (n+1),
      i.val = a.val+k.val ∧ Q.vertices k = P.vertices i := by
    refine ⟨⟨a.val+k.val,by have := b.isLt; have := k.isLt; omega⟩,rfl,rfl⟩
  have hA' (k : Fin (b.val-a.val+1)) (hk : endpointVertexPoint (Q.vertices k) ∈ O.disk.boundary) :
      k = 0 := by
    obtain ⟨i,hi,hq⟩ := hIndex k
    rw [hq] at hk
    have hl := A.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hk⟩)
    have hn : i.val ≤ a.val := hl
    apply Fin.ext
    change k.val = 0
    omega
  have hB' (k : Fin (b.val-a.val+1)) (hk : endpointVertexPoint (Q.vertices k) ∈ I.disk.boundary) :
      k = Fin.last (b.val-a.val) := by
    obtain ⟨i,hi,hq⟩ := hIndex k
    rw [hq] at hk
    have hl := B.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hk⟩)
    have hn : b.val ≤ i.val := hl
    apply Fin.ext
    change k.val = b.val-a.val
    have := k.isLt
    omega
  have hAO := railTrace_single_boundary_of_one_vertex Q O 0 hA'
  have hBI := railTrace_single_boundary_of_one_vertex Q I (Fin.last _) hB'
  rw [Q.start] at hAO
  rw [hEnd] at hBI
  have hBIE : endpointVertexPoint (Q.vertices (Fin.last (b.val-a.val))) ∈ I.disk.boundary := hEnd ▸ hb
  have hAnn : endpointWalkTrace Q ⊆ closedAnnulus O.disk I.disk :=
    uniformSupply_rail_in_annulus hnest Q hQO (by omega) ha hBIE hAO (by rwa [hEnd])
  refine ⟨a,b,hab,Q,hQO,hEnd,hTrace,hAnn,?_,?_⟩
  · exact subset_antisymm hAO (singleton_subset_iff.mpr
      ⟨Or.inl ⟨0,by omega,by omega,(congrArg endpointVertexPoint Q.start).symm⟩,ha⟩)
  · exact subset_antisymm hBI (singleton_subset_iff.mpr
      ⟨Or.inl ⟨Fin.last _,by omega,by simp,(congrArg endpointVertexPoint hEnd).symm⟩,hb⟩)

theorem uniformSupply_trim_ordered_rail_indexed {ω : Environment} {s : Vertex} {n : ℕ} (P : SAW s n)
    (hopen : isOpenWalk ω P) (O I : EndpointLatticeCircle)
    (hnest : I.disk.closedDisk ⊆ O.disk.openDisk)
    (hO : ∃ i : Fin (n+1), endpointVertexPoint (P.vertices i) ∈ O.disk.boundary)
    (hI : ∃ i : Fin (n+1), endpointVertexPoint (P.vertices i) ∈ I.disk.boundary)
    (horder : ∀ i j : Fin (n+1),
      endpointVertexPoint (P.vertices i) ∈ O.disk.boundary →
      endpointVertexPoint (P.vertices j) ∈ I.disk.boundary → i.val < j.val) :
    ∃ a b : Fin (n+1), a.val < b.val ∧
      ∃ Q : SAW (P.vertices a) (b.val-a.val), isOpenWalk ω Q ∧
        Q.vertices (Fin.last _) = P.vertices b ∧
        endpointWalkTrace Q = endpointWalkSection P a.val b.val ∧
        (∀ k : Fin (b.val-a.val+1), ∃ i : Fin (n+1),
          i.val = a.val+k.val ∧ Q.vertices k = P.vertices i) ∧
        endpointWalkTrace Q ⊆ closedAnnulus O.disk I.disk ∧
        endpointWalkTrace Q ∩ O.disk.boundary = {endpointVertexPoint (P.vertices a)} ∧
        endpointWalkTrace Q ∩ I.disk.boundary = {endpointVertexPoint (P.vertices b)} := by
  classical
  let A := Finset.univ.filter (fun i : Fin (n+1) => endpointVertexPoint (P.vertices i) ∈ O.disk.boundary)
  let B := Finset.univ.filter (fun i : Fin (n+1) => endpointVertexPoint (P.vertices i) ∈ I.disk.boundary)
  have hA : A.Nonempty := by obtain ⟨i,hi⟩ := hO; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hB : B.Nonempty := by obtain ⟨i,hi⟩ := hI; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let a := A.max' hA
  let b := B.min' hB
  have ha : endpointVertexPoint (P.vertices a) ∈ O.disk.boundary :=
    (Finset.mem_filter.mp (A.max'_mem hA)).2
  have hb : endpointVertexPoint (P.vertices b) ∈ I.disk.boundary :=
    (Finset.mem_filter.mp (B.min'_mem hB)).2
  have hab := horder a b ha hb
  let Q := uniformSupply_saw_interval P a b hab.le
  obtain ⟨hEnd,hV,hE,hTrace⟩ := uniformSupply_saw_interval_support P a b hab.le
  have hQO : isOpenWalk ω Q := fun e he => hopen e (hE he)
  have hIndex (k : Fin (b.val-a.val+1)) : ∃ i : Fin (n+1),
      i.val = a.val+k.val ∧ Q.vertices k = P.vertices i := by
    refine ⟨⟨a.val+k.val,by have := b.isLt; have := k.isLt; omega⟩,rfl,rfl⟩
  have hA' (k : Fin (b.val-a.val+1)) (hk : endpointVertexPoint (Q.vertices k) ∈ O.disk.boundary) :
      k = 0 := by
    obtain ⟨i,hi,hq⟩ := hIndex k
    rw [hq] at hk
    have hl := A.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hk⟩)
    have hn : i.val ≤ a.val := hl
    apply Fin.ext
    change k.val = 0
    omega
  have hB' (k : Fin (b.val-a.val+1)) (hk : endpointVertexPoint (Q.vertices k) ∈ I.disk.boundary) :
      k = Fin.last (b.val-a.val) := by
    obtain ⟨i,hi,hq⟩ := hIndex k
    rw [hq] at hk
    have hl := B.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hk⟩)
    have hn : b.val ≤ i.val := hl
    apply Fin.ext
    change k.val = b.val-a.val
    have := k.isLt
    omega
  have hAO := railTrace_single_boundary_of_one_vertex Q O 0 hA'
  have hBI := railTrace_single_boundary_of_one_vertex Q I (Fin.last _) hB'
  rw [Q.start] at hAO
  rw [hEnd] at hBI
  have hBIE : endpointVertexPoint (Q.vertices (Fin.last (b.val-a.val))) ∈ I.disk.boundary := hEnd ▸ hb
  have hAnn : endpointWalkTrace Q ⊆ closedAnnulus O.disk I.disk :=
    uniformSupply_rail_in_annulus hnest Q hQO (by omega) ha hBIE hAO (by rwa [hEnd])
  refine ⟨a,b,hab,Q,hQO,hEnd,hTrace,hIndex,hAnn,?_,?_⟩
  · exact subset_antisymm hAO (singleton_subset_iff.mpr
      ⟨Or.inl ⟨0,by omega,by omega,(congrArg endpointVertexPoint Q.start).symm⟩,ha⟩)
  · exact subset_antisymm hBI (singleton_subset_iff.mpr
      ⟨Or.inl ⟨Fin.last _,by omega,by simp,(congrArg endpointVertexPoint hEnd).symm⟩,hb⟩)

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_trim_ordered_rail
#print axioms Q23.Repair.uniformSupply_trim_ordered_rail_indexed
