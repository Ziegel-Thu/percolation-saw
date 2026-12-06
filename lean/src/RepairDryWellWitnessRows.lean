import RepairDryWellLowRows
import RepairDryWellLaminar

open Set
namespace Q23.Repair

theorem DryWell.circle_row_preconnected {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i : Fin W.legCount) (k : Fin w) :
    IsPreconnected ((W.cycles.circle k).disk.boundary ∩ W.ordinarySide i) := by
  by_cases hk : (W.level i).val < k.val
  · obtain ⟨_,_,_,_,p,_,hp,_,_,he,_,_,himg⟩ := W.circle_row_of_above_level i k hk
    have hl : p.edgeSet ⊆ D.drawing.localEdges :=
      fun _ he' => (W.cycles.circle k).edges_local (he ▸ Or.inl he')
    obtain ⟨f,_,hfr⟩ := D.drawing.drawn_path_arc p hp hl
    rw [himg,← hfr]
    exact isPreconnected_range f.continuous
  · rw [W.low_circle_row_eq_contacts i k (by omega),inter_comm,
      ← (W.cycles.circle k).image_eq_boundary,
      drawing_path_cycle_inter_of_edge_disjoint D.drawing _ _
        ((W.circle_edges_unused k).symm.mono_left (W.leg_edges_in_spanning i))]
    have hsub : (pathCycleVertices (W.leg i) (W.cycles.circle k).cycle).Subsingleton := by
      by_cases h : k = W.level i
      · subst k
        obtain ⟨v,hv⟩ := Set.ncard_eq_one.mp (W.top_contact i)
        rw [hv]
        exact subsingleton_singleton
      · have h' : k.val < (W.level i).val := by
          have hh : k.val ≠ (W.level i).val := fun e => h (Fin.ext e)
          omega
        rw [W.no_inner_contact i k h']
        exact subsingleton_empty
    exact (hsub.image D.drawing.vertexPoint).isPreconnected

theorem DryWell.interior_of_side_point_off_leg {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i : Fin W.legCount) {x : Plane} (hx : x ∈ D.disk.openDisk)
    (hS : x ∈ W.ordinarySide i) (hL : x ∉ D.drawing.pathImage (W.leg i)) :
    x ∈ interior (W.ordinarySide i) := by
  obtain ⟨A,_,arc,hA,hAB,hArc,_,_⟩ := W.ordinarySide_eq_crosscut_disk i
  rw [hA,A.interior_closedDisk_eq_openDisk]
  by_contra hn
  have hB : x ∈ A.boundary := by
    rw [A.boundary_eq_closed_sdiff_open]
    exact ⟨hA ▸ hS,hn⟩
  have hOut : x ∉ D.disk.boundary := by
    rw [D.disk.boundary_eq_closed_sdiff_open]
    exact fun h => h.2 hx
  rw [hAB] at hB
  exact hB.elim (fun h => hOut (hArc h)) hL

private theorem contains_middle_on_simple_arc {x y : Plane}
    (f : Path x y) (hf : Function.Injective f) {U : Set Plane}
    (hU : IsPreconnected U) (hsub : U ⊆ range f)
    {a b c : UnitInterval} (ha : a ≤ b) (hc : b ≤ c)
    (h₁ : f a ∈ U) (h₂ : f c ∈ U) : f b ∈ U := by
  have hpr := hU.preimage_of_isClosedMap hf f.continuous.isClosedMap hsub
  exact (isPreconnected_iff_ordConnected.mp hpr).out h₁ h₂ ⟨ha,hc⟩

/-- Independence of the two lateral witnesses once their actual arm contacts
have been transported to opposite sides of a central point on one common
row. Handles a witness whose top is the row, rather than assuming two
contacts on every witness leg. -/
theorem DryWell.witness_independence_of_ordered_row {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i k u v : Fin W.legCount) (j : Fin w)
    (hu : W.ordinarySide u ⊆ W.ordinarySide i) (hv : W.ordinarySide v ⊆ W.ordinarySide i)
    (hku : Disjoint (interior (W.ordinarySide u)) (interior (W.ordinarySide k)))
    (hkv : Disjoint (interior (W.ordinarySide v)) (interior (W.ordinarySide k)))
    {x y : Plane} (f : Path x y) (hf : Function.Injective f)
    (himg : range f = (W.cycles.circle j).disk.boundary ∩ W.ordinarySide i)
    (a b c : UnitInterval) (ha : a ≤ b) (hc : b ≤ c)
    (hau : f a ∈ W.ordinarySide u) (hcv : f c ∈ W.ordinarySide v)
    (hmid : f b ∈ interior (W.ordinarySide k))
    (hbu : f b ∉ D.drawing.pathImage (W.leg u))
    (hbv : f b ∉ D.drawing.pathImage (W.leg v)) :
    Disjoint (interior (W.ordinarySide u)) (interior (W.ordinarySide v)) := by
  have hfJ (t : UnitInterval) : f t ∈ (W.cycles.circle j).disk.boundary :=
    (show f t ∈ (W.cycles.circle j).disk.boundary ∩ W.ordinarySide i from himg ▸ ⟨t,rfl⟩).1
  have hx : f b ∈ D.disk.openDisk := by
    apply W.cycles_strictly_inside j
    have h := hfJ b
    rw [(W.cycles.circle j).disk.boundary_eq_closed_sdiff_open] at h
    exact h.1
  have impossible (z : Fin W.legCount) (hz : W.ordinarySide z ⊆ W.ordinarySide i)
      (hl : f a ∈ W.ordinarySide z) (hr : f c ∈ W.ordinarySide z)
      (hbl : f b ∉ D.drawing.pathImage (W.leg z))
      (hd : Disjoint (interior (W.ordinarySide z)) (interior (W.ordinarySide k))) : False := by
    have hsub : (W.cycles.circle j).disk.boundary ∩ W.ordinarySide z ⊆ range f := by
      rw [himg]
      exact inter_subset_inter_right _ hz
    have hm := contains_middle_on_simple_arc f hf (W.circle_row_preconnected z j)
      hsub ha hc ⟨hfJ a,hl⟩ ⟨hfJ c,hr⟩
    exact disjoint_left.mp hd (W.interior_of_side_point_off_leg z hx hm.2 hbl) hmid
  by_cases he : u = v
  · subst v
    exact (impossible u hu hau hcv hbu hku).elim
  · rcases W.ordinary_side_laminar_from_components u v he with hd|h'|h'
    · exact hd
    · exact (impossible v hv (h'.le hau) hcv hbv hkv).elim
    · exact (impossible u hu hau (h'.le hcv) hbu hku).elim

#print axioms DryWell.circle_row_preconnected
#print axioms DryWell.interior_of_side_point_off_leg
#print axioms DryWell.witness_independence_of_ordered_row
end Q23.Repair
