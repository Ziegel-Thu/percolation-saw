import RepairTightenFiniteCycles
import RepairNormalizationBoundarySides
import RepairCycleCutArc
import RepairPathOps

namespace Q23.Repair
open Set

/-- Containment of Jordan boundaries in a closed Jordan disk implies
containment of the enclosed closed disk. Use unbounded exterior components,
not convexity (the outer disk need not be convex). -/
theorem JordanDisk.closedDisk_subset_of_boundary_subset (A B : JordanDisk)
    (hsub : A.boundary ⊆ B.closedDisk) : A.closedDisk ⊆ B.closedDisk := by
  intro x hx
  by_contra hnx
  let e := Q23.External.planeHomeomorph
  let y := e.symm x
  have hy : e y = x := e.apply_symm_apply x
  let C := e ⁻¹' B.boundary
  let D := e ⁻¹' A.boundary
  have hyC : y ∈ Schoenflies.outside C := by
    rw [show C = _ from rfl,B.schoenflies_outside_eq]
    change e y ∉ B.closedDisk
    rwa [hy]
  have hcomp := (Schoenflies.jordan_curve_theorem B.boundary_isJordanCurve).connectedComponentIn_eq_outside hyC
  have hcd : connectedComponentIn Cᶜ y ⊆ Dᶜ := by
    rw [hcomp,B.schoenflies_outside_eq]
    exact fun z hz hza => hz (hsub hza)
  have hcc : connectedComponentIn Cᶜ y ⊆ connectedComponentIn Dᶜ y :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hyC.1) hcd
  have hyD : y ∈ Schoenflies.outside D := ⟨hcd (mem_connectedComponentIn hyC.1),
    fun hb => hyC.2 (hb.subset hcc)⟩
  rw [show D = _ from rfl,A.schoenflies_outside_eq] at hyD
  have hyA : e y ∉ A.closedDisk := hyD
  exact hyA (by rwa [hy])

/-- Join two physically disjoint path interiors and their reversed endpoints
to form a genuine cycle with exactly the union of both original supports. -/
theorem graphCycle_of_two_paths {G : FiniteMultigraph} (P Q : GraphPath G)
    (hp : 0 < P.length) (hq : 0 < Q.length) (hne : P.start ≠ P.finish)
    (hs : Q.start = P.finish) (hf : Q.finish = P.start)
    (hv : P.vertexSet ∩ Q.vertexSet ⊆ {P.start,P.finish})
    (he : Disjoint P.edgeSet Q.edgeSet) :
    ∃ C : GraphCycle G, C.vertexSet = P.vertexSet ∪ Q.vertexSet ∧
      C.edgeSet = P.edgeSet ∪ Q.edgeSet := by
  let joints : Fin 2 → G.Vertex := ![P.start,P.finish]
  let paths : Fin 2 → GraphPath G := ![P,Q]
  have allends (a j : Fin 2) : j = a ∨ j = cycleNext 2 (by decide) a := by
    fin_cases a <;> fin_cases j <;> decide
  have hinj : Function.Injective joints := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  have hp' (i : Fin 2) : 0 < (paths i).length := by
    fin_cases i
    · exact hp
    · exact hq
  have hs' (i : Fin 2) : (paths i).start = joints i := by
    fin_cases i
    · rfl
    · exact hs
  have hf' (i : Fin 2) : (paths i).finish = joints (cycleNext 2 (by decide) i) := by
    fin_cases i
    · rfl
    · exact hf
  let F : GraphPathCycleFamily G 2 := {
    k_ge_two := le_rfl
    joint := joints
    joint_injective := hinj
    path := paths
    path_positive := hp'
    path_start := hs'
    path_finish := hf'
    only_endpoint_joints := fun i j _ => allends i j
    path_intersections := by
      intro i j hij v hvi hvj
      have h : v ∈ ({P.start,P.finish} : Set G.Vertex) := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hv ⟨hvi,hvj⟩
        · exact hv ⟨hvj,hvi⟩
        · exact (hij rfl).elim
      rcases h with h|h
      · exact ⟨0,h,allends i 0,allends j 0⟩
      · exact ⟨1,Set.mem_singleton_iff.mp h,allends i 1,allends j 1⟩
    path_edges_disjoint := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact he
      · exact he.symm
      · exact (hij rfl).elim }
  obtain ⟨C,hC,hE⟩ := graphCycle_of_path_cycle_family F
  refine ⟨C,?_ ,?_⟩
  · rw [hC]
    ext v
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
  · rw [hE]
    ext e
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩

private theorem arc_midpoint_in_edgeInterior {G : FiniteMultigraph}
    (d : LocalDrawing G) (e : G.Edge) (he : e ∈ d.localEdges) :
    ∃ z, z ∈ d.edgeImage e ∧ ∀ v, z ≠ d.vertexPoint v := by
  let t : UnitInterval := ⟨1/2,by norm_num⟩
  refine ⟨d.edgeArc e he t,Set.mem_iUnion.mpr ⟨he,t,rfl⟩,?_⟩
  apply d.arc_avoids_vertices _ _
  · intro h
    have eq := congrArg Subtype.val h
    norm_num [t,intervalZero] at eq
  · intro h
    have eq := congrArg Subtype.val h
    norm_num [t,intervalOne] at eq

/-- A true inner chord decreases the innermost disk with an actual graph
cycle; this does not require the full two-sided crosscut theorem. -/
theorem EmbeddedJordanCycle.smaller_of_inner_chord {G : FiniteMultigraph} {d : LocalDrawing G}
    (J : EmbeddedJordanCycle d) (P : GraphPath G) (hp : 0 < P.length) (hne : P.start ≠ P.finish)
    (hl : P.edgeSet ⊆ d.localEdges)
    (hstart : P.start ∈ J.cycle.vertexSet) (hfinish : P.finish ∈ J.cycle.vertexSet)
    (hin : d.pathInterior P ⊆ J.disk.openDisk) :
    ∃ K : EmbeddedJordanCycle d, K.disk.closedDisk ⊂ J.disk.closedDisk := by
  obtain ⟨a,ha⟩ := hfinish
  obtain ⟨b,hb⟩ := hstart
  have hab : a ≠ b := fun h => hne (hb.symm.trans (congrArg J.cycle.vertex h.symm) |>.trans ha)
  obtain ⟨Q,_,hq,hs,hf,hQV,hQE⟩ := graphCycle_forward_arc J.cycle a b hab
  have hV : Q.vertexSet ⊆ J.cycle.vertexSet := by
    rw [hQV]
    rintro _ ⟨k,rfl,_⟩
    exact ⟨k,rfl⟩
  have hE : Q.edgeSet ⊆ J.cycle.edgeSet := by
    rw [hQE]
    rintro _ ⟨k,rfl,_⟩
    exact ⟨k,rfl⟩
  have noB {z : Plane} (hz : z ∈ J.disk.openDisk) : z ∉ J.disk.boundary := by
    rw [J.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hz
  have hPV : P.vertexSet ∩ Q.vertexSet ⊆ {P.start,P.finish} := by
    rintro v ⟨hv,hw⟩
    by_contra hn
    have h1 : d.vertexPoint v ∈ d.pathInterior P := by
      refine ⟨Or.inl ⟨v,hv,rfl⟩,?_⟩
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,d.vertex_injective.eq_iff] using hn
    apply noB (hin h1)
    rw [← J.image_eq_boundary]
    exact Or.inl ⟨v,hV hw,rfl⟩
  have hPE : Disjoint P.edgeSet Q.edgeSet := by
    apply disjoint_left.mpr
    intro e heP heQ
    obtain ⟨z,hz,hv⟩ := arc_midpoint_in_edgeInterior d e (hl heP)
    apply noB (hin ⟨Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨heP,hz⟩⟩),?_⟩)
    · rw [← J.image_eq_boundary]
      exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hE heQ,hz⟩⟩)
    · simp only [mem_insert_iff,mem_singleton_iff,not_or]
      exact ⟨hv _,hv _⟩
  obtain ⟨C,hCV,hCE⟩ := graphCycle_of_two_paths P Q hp hq hne (hs.trans ha) (hf.trans hb) hPV hPE
  have hloc : C.edgeSet ⊆ d.localEdges := by
    rw [hCE]
    exact union_subset hl (hE.trans J.edges_local)
  obtain ⟨K,hK⟩ := d.exists_embeddedJordanCycle C hloc
  have hCp : d.cycleImage C = d.pathImage P ∪ d.pathImage Q := by
    unfold LocalDrawing.cycleImage LocalDrawing.pathImage LocalDrawing.graphImage
    rw [hCV,hCE,Set.image_union]
    ext p
    simp only [mem_union,Set.mem_iUnion]
    constructor
    · rintro ((h|h)|⟨e,he,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact he.imp (fun a => Or.inr ⟨e,a,h⟩) (fun b => Or.inr ⟨e,b,h⟩)
    · rintro ((h|⟨e,he,h⟩)|(h|⟨e,he,h⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨e,Or.inl he,h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨e,Or.inr he,h⟩
  have hg : K.disk.boundary = d.pathImage P ∪ d.pathImage Q := by
    rw [← K.image_eq_boundary,hK,hCp]
  have hbC : J.disk.boundary ⊆ J.disk.closedDisk := by
    rw [J.disk.boundary_eq_closed_sdiff_open]
    exact Set.sdiff_subset
  have hpJ : d.pathImage P ⊆ J.disk.closedDisk := by
    intro z hz
    by_cases he : z ∈ ({d.vertexPoint P.start,d.vertexPoint P.finish} : Set Plane)
    · apply hbC
      rw [← J.image_eq_boundary]
      rcases he with he|he
      · exact Or.inl ⟨P.start,⟨b,hb⟩,he.symm⟩
      · exact Or.inl ⟨P.finish,⟨a,ha⟩,(Set.mem_singleton_iff.mp he).symm⟩
    · obtain ⟨a,_,ha⟩ := hin ⟨hz,he⟩
      exact ⟨a,ha⟩
  have hqB : d.pathImage Q ⊆ J.disk.boundary := by
    rw [← J.image_eq_boundary]
    rintro z (⟨v,hv,rfl⟩|h)
    · exact Or.inl ⟨v,hV hv,rfl⟩
    · obtain ⟨e,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨he,h⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨hE he,h⟩⟩)
  have hSub : K.disk.closedDisk ⊆ J.disk.closedDisk :=
    K.disk.closedDisk_subset_of_boundary_subset J.disk (hg.symm ▸ union_subset hpJ (hqB.trans hbC))
  refine ⟨K,(Set.ssubset_iff_subset_ne.mpr ⟨hSub,?_⟩)⟩
  intro hEq
  have hOpen : K.disk.openDisk = J.disk.openDisk := by
    rw [← K.disk.interior_closedDisk_eq_openDisk,hEq,J.disk.interior_closedDisk_eq_openDisk]
  have hBound : K.disk.boundary = J.disk.boundary := by
    rw [K.disk.boundary_eq_closed_sdiff_open,J.disk.boundary_eq_closed_sdiff_open,hOpen,hEq]
  let e := P.edge ⟨0,hp⟩
  have he : e ∈ P.edgeSet := ⟨_,rfl⟩
  obtain ⟨z,hz,hv⟩ := arc_midpoint_in_edgeInterior d e (hl he)
  have hzP : z ∈ d.pathImage P :=
    Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he,hz⟩⟩)
  have hzInt : z ∈ d.pathInterior P := ⟨hzP,by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] using ⟨hv P.start,hv P.finish⟩⟩
  exact noB (hin hzInt) (hBound ▸ (hg.symm ▸ Or.inl hzP))

#print axioms JordanDisk.closedDisk_subset_of_boundary_subset
#print axioms graphCycle_of_two_paths
#print axioms EmbeddedJordanCycle.smaller_of_inner_chord

/-- A locally drawn family can be tightened without losing any layer and
without enlarging the initial window. This is the actual first step of
dry-well preparation and does not use the convexity theorem. -/
theorem nested_family_tighten {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {r : ℕ} (C : NestedJordanCycles D r) (B : Set Plane)
    (hB : ∀ i, (C.circle i).disk.closedDisk ⊆ B) :
    ∃ F : NestedJordanCycles D r, (∀ i, (F.circle i).disk.closedDisk ⊆ B) ∧ TightCycles F := by
  obtain ⟨F,hF,hmin⟩ := nested_family_minimal_under_replacement C B hB
  refine ⟨F,hF,?_,?_⟩
  · intro i hi p hl hp hne hs hf h
    obtain ⟨J,hJ⟩ := (F.circle i).smaller_of_inner_chord p hp hne hl hs hf h
    exact hmin i J hJ (fun k hk => False.elim (by omega))
  · intro i j hij J hTrace h₁ h₂
    have hInner : (F.circle i).disk.closedDisk ⊆ J.disk.openDisk := by
      intro z hz
      by_contra hn
      have hzB : z ∈ J.disk.boundary := by
        rw [J.disk.boundary_eq_closed_sdiff_open]
        exact ⟨h₁.le hz,hn⟩
      exact (hTrace (J.image_eq_boundary.symm ▸ hzB)).2 hz
    apply hmin j J h₂
    intro k hk
    by_cases h : k = i
    · simpa [h] using hInner
    · have hki : k.val < i.val := by
        have := fun h' : k.val = i.val => h (Fin.ext h')
        omega
      have hclosed : (F.circle i).disk.openDisk ⊆ (F.circle i).disk.closedDisk := by
        rintro z ⟨p,_,rfl⟩
        exact ⟨p,rfl⟩
      exact (F.nesting k i hki).trans (hclosed.trans hInner)

#print axioms nested_family_tighten
end Q23.Repair
