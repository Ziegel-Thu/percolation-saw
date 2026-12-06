import RepairNormalizationData
import RepairSchoenfliesInside
import RepairDrawnCycleJordan

namespace Q23.Repair
open Set

/-- The finite graph has only finitely many ordered simple cycles, not just
finitely many edge sets. Parametrizations of disk boundaries are deliberately
not assumed finite. -/
theorem GraphCycle.finite (G : FiniteMultigraph) : Finite (GraphCycle G) := by
  classical
  letI : Fintype G.Vertex := inferInstanceAs (Fintype (Fin G.vertexCount))
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  let Code := Σ n : Fin (G.vertexCount+1), (Fin n.val → G.Vertex) × (Fin n.val → G.Edge)
  have len (C : GraphCycle G) : C.length ≤ G.vertexCount := by
    have h := Fintype.card_le_of_injective C.vertex C.vertex_injective
    have h' : Fintype.card (Fin C.length) ≤ Fintype.card (Fin G.vertexCount) := h
    simpa only [Fintype.card_fin] using h'
  let f : GraphCycle G → Code := fun C => ⟨⟨C.length,by have := len C; omega⟩,C.vertex,C.edge⟩
  apply Finite.of_injective f
  intro P Q h
  have hlen : P.length = Q.length := congrArg (fun z : Code => z.1.val) h
  cases P with | mk n n₂ p a hp ha hpa =>
    cases Q with | mk m m₂ q b hq hb hqb =>
      change n = m at hlen
      subst m
      have heq : HEq (p,a) (q,b) := (Sigma.ext_iff.mp h).2
      have hh : (p,a) = (q,b) := eq_of_heq heq
      have he : p = q ∧ a = b := ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
      obtain ⟨rfl,rfl⟩ := he
      rfl

/-- Finite candidates give a strictly monotone inclusion rank, avoiding
any assumption about area or finite enumeration of geometric disk maps. -/
noncomputable def finiteSetInclusionRank {α : Type*} (K : Finset (Set α)) (S : Set α) : ℕ := by
  classical exact (K.filter fun T => T ⊆ S).card

theorem finiteSetInclusionRank_strict {α : Type*} (K : Finset (Set α))
    {A B : Set α} (hAB : A ⊂ B) (hBK : B ∈ K) :
    finiteSetInclusionRank K A < finiteSetInclusionRank K B := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_subset_ne).mpr
  refine ⟨?_,?_⟩
  · intro T hT
    obtain ⟨hT₁,hT₂⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hT₁,hT₂.trans hAB.le⟩
  · intro he
    have hb : B ∈ K.filter (fun T => T ⊆ B) := Finset.mem_filter.mpr ⟨hBK,subset_rfl⟩
    rw [← he] at hb
    exact hAB.not_ge (Finset.mem_filter.mp hb).2

#print axioms GraphCycle.finite
#print axioms finiteSetInclusionRank_strict

theorem JordanDisk.closedDisk_eq_of_boundary_eq (D E : JordanDisk)
    (h : D.boundary = E.boundary) : D.closedDisk = E.closedDisk := by
  have hD := D.schoenflies_inside_eq
  rw [h,E.schoenflies_inside_eq] at hD
  have hOpen : D.openDisk = E.openDisk :=
    (Set.preimage_injective.mpr Q23.External.planeHomeomorph.surjective) hD.symm
  rw [← D.closure_openDisk,← E.closure_openDisk,hOpen]

/-- All possible closed interiors of full locally drawn cycles lie in a
finite set. It is the physical sets that are finite, not their disk maps. -/
theorem LocalDrawing.finite_cycle_disks {G : FiniteMultigraph} (d : LocalDrawing G) :
    ∃ K : Finset (Set Plane), ∀ J : EmbeddedJordanCycle d, J.disk.closedDisk ∈ K := by
  classical
  letI := GraphCycle.finite G
  let C := {S : GraphCycle G // S.edgeSet ⊆ d.localEdges}
  letI : Fintype C := Fintype.ofFinite C
  have h (S : C) : ∃ J : JordanDisk, J.boundary = d.cycleImage S.val :=
    d.exists_cycleJordanDisk S.val S.property
  choose F hF using h
  refine ⟨Finset.univ.image (fun S : C => (F S).closedDisk),?_⟩
  intro J
  let s : C := ⟨J.cycle,J.edges_local⟩
  apply Finset.mem_image.mpr
  refine ⟨s,Finset.mem_univ _,?_⟩
  exact (F s).closedDisk_eq_of_boundary_eq J.disk ((hF s).trans J.image_eq_boundary)

private theorem open_subset_closed (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro z ⟨p,_,rfl⟩
  exact ⟨p,rfl⟩

/-- Strictly nested closed disk data already imply disjoint physical vertex
supports; no additional graph-based separation constraint is needed. -/
private theorem nested_vertex_disjoint {G : FiniteMultigraph} {d : LocalDrawing G}
    (A B : EmbeddedJordanCycle d) (h : B.disk.closedDisk ⊆ A.disk.openDisk) :
    Disjoint A.cycle.vertexSet B.cycle.vertexSet := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  have ha : d.vertexPoint v ∈ A.disk.boundary := by
    rw [← A.image_eq_boundary]
    exact Or.inl ⟨v,hv,rfl⟩
  have hb : d.vertexPoint v ∈ B.disk.boundary := by
    rw [← B.image_eq_boundary]
    exact Or.inl ⟨v,hw,rfl⟩
  rw [A.disk.boundary_eq_closed_sdiff_open] at ha
  rw [B.disk.boundary_eq_closed_sdiff_open] at hb
  exact ha.2 (h hb.1)

/-- Replace one disk by a smaller disc which still contains all preceding
disks strictly. This supplies a genuine nested cycle family. -/
def NestedJordanCycles.replace_smaller {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {r : ℕ}
    (C : NestedJordanCycles D r) (i : Fin r) (J : EmbeddedJordanCycle D.drawing)
    (hsub : J.disk.closedDisk ⊆ (C.circle i).disk.closedDisk)
    (hprev : ∀ j, j.val < i.val → (C.circle j).disk.closedDisk ⊆ J.disk.openDisk) :
    NestedJordanCycles D r := by
  classical
  let f := Function.update C.circle i J
  have hnest (a b : Fin r) (hab : a.val < b.val) :
      (f a).disk.closedDisk ⊆ (f b).disk.openDisk := by
    by_cases ha : a = i
    · subst a
      have hb : b ≠ i := fun h => by subst b; omega
      simp only [f,Function.update_self,Function.update_of_ne hb]
      exact hsub.trans (C.nesting i b hab)
    by_cases hb : b = i
    · subst b
      simp only [f,Function.update_self,Function.update_of_ne ha]
      exact hprev a hab
    · simpa only [f,Function.update_of_ne ha,Function.update_of_ne hb] using C.nesting a b hab
  refine ⟨f,?_,hnest,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simpa only [f,Function.update_self] using hsub.trans (C.disks_in_disk i)
    · simpa only [f,Function.update_of_ne h] using C.disks_in_disk j
  · intro a b h
    have h' : a.val ≠ b.val := fun he => h (Fin.ext he)
    rcases lt_or_gt_of_ne h' with hab|hab
    · exact (nested_vertex_disjoint _ _ (hnest a b hab)).symm
    · exact nested_vertex_disjoint _ _ (hnest b a hab)

/-- Minimize the finite inclusion-rank sum among all families of a given
depth in the prescribed physical window. Every legal strict replacement is
impossible at the selected minimum. -/
theorem nested_family_minimal_under_replacement {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {r : ℕ} (C : NestedJordanCycles D r) (B : Set Plane)
    (hB : ∀ i, (C.circle i).disk.closedDisk ⊆ B) :
    ∃ F : NestedJordanCycles D r, (∀ i, (F.circle i).disk.closedDisk ⊆ B) ∧
      ∀ j (J : EmbeddedJordanCycle D.drawing),
        J.disk.closedDisk ⊂ (F.circle j).disk.closedDisk →
        (∀ k, k.val < j.val → (F.circle k).disk.closedDisk ⊆ J.disk.openDisk) → False := by
  classical
  obtain ⟨K,hK⟩ := D.drawing.finite_cycle_disks
  let weight (F : NestedJordanCycles D r) :=
    ∑ i : Fin r, finiteSetInclusionRank K (F.circle i).disk.closedDisk
  let P (k : ℕ) := ∃ F : NestedJordanCycles D r,
    (∀ i, (F.circle i).disk.closedDisk ⊆ B) ∧ weight F = k
  have he : ∃ k, P k := ⟨weight C,C,hB,rfl⟩
  obtain ⟨F,hF,hW⟩ := Nat.find_spec he
  refine ⟨F,hF,?_⟩
  intro j J h₂ hp
  let F' := F.replace_smaller j J h₂.le hp
  have hF' : ∀ k, (F'.circle k).disk.closedDisk ⊆ B := by
    intro k
    change ((Function.update F.circle j J) k).disk.closedDisk ⊆ B
    by_cases h : k = j
    · subst k
      simpa only [Function.update_self] using h₂.le.trans (hF j)
    · simpa only [Function.update_of_ne h] using hF k
  have hlt : weight F' < weight F := by
    unfold weight
    apply Finset.sum_lt_sum
    · intro k _
      change finiteSetInclusionRank K ((Function.update F.circle j J) k).disk.closedDisk ≤ _
      by_cases h : k = j
      · subst k
        rw [Function.update_self]
        exact (finiteSetInclusionRank_strict K h₂ (hK (F.circle j))).le
      · rw [Function.update_of_ne h]
    · refine ⟨j,Finset.mem_univ _,?_⟩
      change finiteSetInclusionRank K ((Function.update F.circle j J) j).disk.closedDisk < _
      rw [Function.update_self]
      exact finiteSetInclusionRank_strict K h₂ (hK (F.circle j))
  exact (Nat.not_le_of_lt (hW ▸ hlt)) (Nat.find_min' he ⟨F',hF',rfl⟩)

/-- The manuscript's middle tightness clause follows from legal replacement. -/
theorem nested_family_minimal_no_middle {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {r : ℕ} (C : NestedJordanCycles D r) (B : Set Plane)
    (hB : ∀ i, (C.circle i).disk.closedDisk ⊆ B) :
    ∃ F : NestedJordanCycles D r, (∀ i, (F.circle i).disk.closedDisk ⊆ B) ∧
      (∀ (i j : Fin r), j.val = i.val+1 →
        ∀ J : EmbeddedJordanCycle D.drawing,
          D.drawing.cycleImage J.cycle ⊆ (F.circle j).disk.closedDisk \ (F.circle i).disk.closedDisk →
          (F.circle i).disk.closedDisk ⊂ J.disk.closedDisk →
          J.disk.closedDisk ⊂ (F.circle j).disk.closedDisk → False) := by
  obtain ⟨F,hF,hmin⟩ := nested_family_minimal_under_replacement C B hB
  refine ⟨F,hF,?_⟩
  intro i j hij J hTrace h₁ h₂
  have hInner : (F.circle i).disk.closedDisk ⊆ J.disk.openDisk := by
    intro z hz
    by_contra hn
    have hzB : z ∈ J.disk.boundary := by
      rw [J.disk.boundary_eq_closed_sdiff_open]
      exact ⟨h₁.le hz,hn⟩
    exact (hTrace (J.image_eq_boundary.symm ▸ hzB)).2 hz
  have hp (k : Fin r) (hk : k.val < j.val) :
      (F.circle k).disk.closedDisk ⊆ J.disk.openDisk := by
    by_cases h : k = i
    · simpa [h] using hInner
    · have hki : k.val < i.val := by
        have := fun h' : k.val = i.val => h (Fin.ext h')
        omega
      exact (F.nesting k i hki).trans ((open_subset_closed _).trans hInner)
  exact hmin j J h₂ hp

#print axioms nested_family_minimal_under_replacement
#print axioms JordanDisk.closedDisk_eq_of_boundary_eq
#print axioms LocalDrawing.finite_cycle_disks
#print axioms NestedJordanCycles.replace_smaller
#print axioms nested_family_minimal_no_middle
end Q23.Repair
