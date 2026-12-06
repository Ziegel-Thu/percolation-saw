import RepairDrawingIntersection
import RepairRailCircleSides

open Set
namespace Q23.Repair

theorem LocalDrawing.isCompact_graphImage {G : FiniteMultigraph} (d : LocalDrawing G)
    (V : Set G.Vertex) (E : Set G.Edge) : IsCompact (d.graphImage V E) := by
  letI : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
  letI : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
  unfold LocalDrawing.graphImage
  apply ((Set.toFinite V).image d.vertexPoint).isCompact.union
  apply isCompact_iUnion
  intro e
  apply isCompact_iUnion
  intro _
  unfold LocalDrawing.edgeImage
  apply isCompact_iUnion
  intro hl
  exact isCompact_range (d.arc_continuous e hl) 

private theorem rail_edge_inj {G : FiniteMultigraph} (P : GraphPath G) :
    Function.Injective P.edge := by
  intro i j h
  have hi := P.incidence i
  have hj := P.incidence j
  rw [← h] at hj
  rcases hi with ⟨a,b⟩|⟨a,b⟩ <;> rcases hj with ⟨c,d⟩|⟨c,d⟩
  · exact Fin.ext (congrArg (fun t : Fin (P.length+1) => t.val) (P.vertex_injective (a.symm.trans c)))
  · have h₁ := congrArg Fin.val (P.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (P.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h₁ := congrArg Fin.val (P.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (P.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · exact Fin.ext (congrArg (fun t : Fin (P.length+1) => t.val) (P.vertex_injective (b.symm.trans d)))

private theorem prefix_endpoints {G : FiniteMultigraph} (P : GraphPath G) (k : ℕ)
    (e : G.Edge) (he : ∃ j : Fin P.length, j.val < k ∧ P.edge j = e) :
    (∃ j : Fin (P.length+1), j.val ≤ k ∧ P.vertex j = G.src e) ∧
      (∃ j : Fin (P.length+1), j.val ≤ k ∧ P.vertex j = G.dst e) := by
  obtain ⟨j,hj,rfl⟩ := he
  rcases P.incidence j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨⟨j.castSucc,by simpa using hj.le,h₁.symm⟩,⟨j.succ,by simp; omega,h₂.symm⟩⟩
  · exact ⟨⟨j.succ,by simp; omega,h₁.symm⟩,⟨j.castSucc,by simpa using hj.le,h₂.symm⟩⟩

private theorem suffix_endpoints {G : FiniteMultigraph} (P : GraphPath G) (k : ℕ)
    (e : G.Edge) (he : ∃ j : Fin P.length, k ≤ j.val ∧ P.edge j = e) :
    (∃ j : Fin (P.length+1), k ≤ j.val ∧ P.vertex j = G.src e) ∧
      (∃ j : Fin (P.length+1), k ≤ j.val ∧ P.vertex j = G.dst e) := by
  obtain ⟨j,hj,rfl⟩ := he
  rcases P.incidence j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨⟨j.castSucc,by simpa using hj,h₁.symm⟩,⟨j.succ,by simp; omega,h₂.symm⟩⟩
  · exact ⟨⟨j.succ,by simp; omega,h₁.symm⟩,⟨j.castSucc,by simpa using hj,h₂.symm⟩⟩

/-- A connected subset of an embedded simple path contains each intervening
vertex. Split the actual image at an intervening vertex into closed halves. -/
theorem connected_subpath_contains_intervening_vertices {G : FiniteMultigraph}
    (d : LocalDrawing G) (P : GraphPath G) (K : Set Plane)
    (hK : IsPreconnected K) (hsub : K ⊆ d.pathImage P)
    (i j k : Fin (P.length + 1))
    (hi : i.val ≤ k.val) (hj : k.val ≤ j.val)
    (hki : d.vertexPoint (P.vertex i) ∈ K)
    (hkj : d.vertexPoint (P.vertex j) ∈ K) :
    d.vertexPoint (P.vertex k) ∈ K := by
  classical
  let VL : Set G.Vertex := {v | ∃ m : Fin (P.length+1), m.val ≤ k.val ∧ P.vertex m = v}
  let VR : Set G.Vertex := {v | ∃ m : Fin (P.length+1), k.val ≤ m.val ∧ P.vertex m = v}
  let EL : Set G.Edge := {e | ∃ m : Fin P.length, m.val < k.val ∧ P.edge m = e}
  let ER : Set G.Edge := {e | ∃ m : Fin P.length, k.val ≤ m.val ∧ P.edge m = e}
  let L := d.graphImage VL EL
  let R := d.graphImage VR ER
  have hLR : K ⊆ L ∪ R := by
    intro x hx
    rcases hsub hx with ⟨v,⟨m,rfl⟩,rfl⟩|h
    · by_cases hm : m.val ≤ k.val
      · exact Or.inl (Or.inl ⟨_,⟨m,hm,rfl⟩,rfl⟩)
      · exact Or.inr (Or.inl ⟨_,⟨m,by omega,rfl⟩,rfl⟩)
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
      obtain ⟨⟨m,rfl⟩,hx⟩ := Set.mem_iUnion.mp he
      by_cases hm : m.val < k.val
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨⟨m,hm,rfl⟩,hx⟩⟩))
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨⟨m,by omega,rfl⟩,hx⟩⟩))
  have hELR : Disjoint EL ER := by
    apply Set.disjoint_left.mpr
    rintro e ⟨i,hi,rfl⟩ ⟨j,hj,he⟩
    have hh := congrArg Fin.val (rail_edge_inj P he)
    omega
  have hCross : L ∩ R ⊆ {d.vertexPoint (P.vertex k)} := by
    change d.graphImage VL EL ∩ d.graphImage VR ER ⊆ _
    have hl : ∀ e ∈ EL, G.src e ∈ VL ∧ G.dst e ∈ VL := prefix_endpoints P k.val
    have hr : ∀ e ∈ ER, G.src e ∈ VR ∧ G.dst e ∈ VR := suffix_endpoints P k.val
    rw [drawing_graphImage_inter_of_edge_disjoint d VL VR EL ER hELR hl hr]
    rintro x ⟨v,⟨⟨a,ha,he⟩,⟨b,hb,he'⟩⟩,rfl⟩
    have hab : a = b := P.vertex_injective (he.trans he'.symm)
    have hak : a = k := by
      apply Fin.ext
      have hh := congrArg Fin.val hab
      omega
    rw [← he,hak]
    rfl
  by_contra hNo
  have hKL : IsClosed L := (d.isCompact_graphImage VL EL).isClosed
  have hKR : IsClosed R := (d.isCompact_graphImage VR ER).isClosed
  have hcover : K ⊆ Lᶜ ∪ Rᶜ := by
    intro x hx
    by_contra! hn
    have he : x = d.vertexPoint (P.vertex k) := hCross ⟨Classical.not_not.mp (fun h => hn (Or.inl h)),
      Classical.not_not.mp (fun h => hn (Or.inr h))⟩
    exact hNo (he ▸ hx)
  have hil : d.vertexPoint (P.vertex i) ∈ L := Or.inl ⟨_,⟨i,hi,rfl⟩,rfl⟩
  have hjr : d.vertexPoint (P.vertex j) ∈ R := Or.inl ⟨_,⟨j,hj,rfl⟩,rfl⟩
  have hLi : (K ∩ Rᶜ).Nonempty := by
    refine ⟨_,hki,?_⟩
    intro hir
    exact hNo ((hCross ⟨hil,hir⟩ : d.vertexPoint (P.vertex i) = _) ▸ hki)
  have hRj : (K ∩ Lᶜ).Nonempty := by
    refine ⟨_,hkj,?_⟩
    intro hjl
    exact hNo ((hCross ⟨hjl,hjr⟩ : d.vertexPoint (P.vertex j) = _) ▸ hkj)
  obtain ⟨z,hz,hzl,hzr⟩ := hK Lᶜ Rᶜ hKL.isOpen_compl hKR.isOpen_compl hcover hRj hLi
  rcases hLR hz with h | h
  · exact hzl h
  · exact hzr h

/-- Contact index sets of actual connected circle–rail intersections are
order-convex. No point-contact assumption is used. -/
theorem WeakRailedAnnulus.contact_indices_convex {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : WeakRailedAnnulus A a s)
    (c : Fin a) (r : Fin s) (i j k : Fin ((R.rail r).length+1))
    (hi : i.val ≤ k.val) (hj : k.val ≤ j.val)
    (hci : (R.rail r).vertex i ∈ (R.circle c).cycle.vertexSet)
    (hcj : (R.rail r).vertex j ∈ (R.circle c).cycle.vertexSet) :
    (R.rail r).vertex k ∈ (R.circle c).cycle.vertexSet := by
  have h := connected_subpath_contains_intervening_vertices A.drawing (R.rail r) _
    (R.circle_rail_connected c r).isPreconnected Set.inter_subset_right i j k hi hj
    ⟨Or.inl ⟨_,hci,rfl⟩,Or.inl ⟨_,⟨i,rfl⟩,rfl⟩⟩
    ⟨Or.inl ⟨_,hcj,rfl⟩,Or.inl ⟨_,⟨j,rfl⟩,rfl⟩⟩
  have hh := h.1
  rw [(R.circle c).image_eq_boundary] at hh
  exact ((R.circle c).mem_boundary_iff_vertex _).mp hh

/-- Every contact with an earlier circle precedes every contact with a later
circle. The given marked positions alone would not prove this without convexity. -/
theorem WeakRailedAnnulus.contact_indices_lt {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : WeakRailedAnnulus A a s)
    (c d : Fin a) (hcd : c.val < d.val) (r : Fin s)
    (i j : Fin ((R.rail r).length+1))
    (hi : (R.rail r).vertex i ∈ (R.circle c).cycle.vertexSet)
    (hj : (R.rail r).vertex j ∈ (R.circle d).cycle.vertexSet) :
    i.val < j.val := by
  obtain ⟨p, hp, horder⟩ := R.circles_met_in_order r
  have hDis := Set.disjoint_left.mp
    (R.circle_vertices_disjoint c d (fun h => by subst d; omega))
  have hp' := horder c d hcd
  by_contra! hji
  by_cases hpi : j.val ≤ (p c).val
  · have h := R.contact_indices_convex d r j (p d) (p c) hpi hp'.le hj (hp d)
    exact hDis (hp c) h
  · have h := R.contact_indices_convex c r (p c) i j (by omega) hji (hp c) hi
    exact hDis h hj

#print axioms WeakRailedAnnulus.contact_indices_lt
#print axioms connected_subpath_contains_intervening_vertices
#print axioms WeakRailedAnnulus.contact_indices_convex
end Q23.Repair

namespace Q23.Repair
open Set

private theorem open_le_closed (D : JordanDisk) : D.openDisk ⊆ D.closedDisk := by
  rintro x ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

private theorem closed_of_boundary (D : JordanDisk) : D.boundary ⊆ D.closedDisk := by
  rw [D.boundary_eq_closed_sdiff_open]
  exact Set.sdiff_subset

theorem WeakRailedAnnulus.prefix_before_circle {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : WeakRailedAnnulus A a s)
    (c d : Fin a) (hcd : c.val < d.val) (r : Fin s)
    (i : Fin ((R.rail r).length+1))
    (hi : (R.rail r).vertex i ∈ (R.circle c).cycle.vertexSet) :
    (∀ j : Fin ((R.rail r).length+1), j.val ≤ i.val →
      A.drawing.vertexPoint ((R.rail r).vertex j) ∉ (R.circle d).disk.closedDisk) ∧
    (∀ (j : Fin (R.rail r).length) (hl : (R.rail r).edge j ∈ A.drawing.localEdges),
      j.val < i.val → Set.range (A.drawing.edgeArc ((R.rail r).edge j) hl) ⊆
        (R.circle d).disk.closedDiskᶜ) := by
  let P := R.rail r
  have hP (j : Fin (P.length+1)) (_ : (0 : Fin (P.length+1)).val ≤ j.val)
      (hj : j.val ≤ i.val) : P.vertex j ∉ (R.circle d).cycle.vertexSet := by
    intro hd
    exact (Nat.not_lt_of_ge hj) (R.contact_indices_lt c d hcd r i j hi hd)
  have hl (j : Fin P.length) (_ : (0 : Fin (P.length+1)).val ≤ j.val)
      (_ : j.val < i.val) := R.rail_edges_local r ⟨j,rfl⟩
  have hi' := ((R.circle c).mem_boundary_iff_vertex _).mpr hi
  rcases (R.circle d).path_interval_one_side P 0 i hP hl with h | h
  · have hci := R.nested c d hcd (open_le_closed _ (h.1 i (Nat.zero_le _) le_rfl))
    rw [(R.circle c).disk.boundary_eq_closed_sdiff_open] at hi'
    exact (hi'.2 hci).elim
  · exact ⟨fun j hj => h.1 j (Nat.zero_le _) hj,
      fun j _ hj => h.2 j (Nat.zero_le _) hj⟩

theorem WeakRailedAnnulus.suffix_after_circle {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : WeakRailedAnnulus A a s)
    (c d : Fin a) (hcd : c.val < d.val) (r : Fin s)
    (i : Fin ((R.rail r).length+1))
    (hi : (R.rail r).vertex i ∈ (R.circle d).cycle.vertexSet) :
    (∀ j : Fin ((R.rail r).length+1), i.val ≤ j.val →
      A.drawing.vertexPoint ((R.rail r).vertex j) ∈ (R.circle c).disk.openDisk) ∧
    (∀ (j : Fin (R.rail r).length) (hl : (R.rail r).edge j ∈ A.drawing.localEdges),
      i.val ≤ j.val → Set.range (A.drawing.edgeArc ((R.rail r).edge j) hl) ⊆
        (R.circle c).disk.openDisk) := by
  let P := R.rail r
  have hP (j : Fin (P.length+1)) (hj : i.val ≤ j.val)
      (_ : j.val ≤ (Fin.last P.length).val) : P.vertex j ∉ (R.circle c).cycle.vertexSet := by
    intro hc
    exact (Nat.not_lt_of_ge hj) (R.contact_indices_lt c d hcd r j i hc hi)
  have hl (j : Fin P.length) (_ : i.val ≤ j.val) (_ : j.val < (Fin.last P.length).val) :=
    R.rail_edges_local r ⟨j,rfl⟩
  have hi' := R.nested c d hcd
    (closed_of_boundary _ (((R.circle d).mem_boundary_iff_vertex _).mpr hi))
  rcases (R.circle c).path_interval_one_side P i (Fin.last P.length) hP hl with h | h
  · exact ⟨fun j hj => h.1 j hj (Nat.le_of_lt_succ j.isLt),
      fun j _ hj => h.2 j hj j.isLt⟩
  · exact (h.1 i le_rfl (Nat.le_of_lt_succ i.isLt)
      (open_le_closed _ hi')).elim

#print axioms WeakRailedAnnulus.prefix_before_circle
#print axioms WeakRailedAnnulus.suffix_after_circle
end Q23.Repair
