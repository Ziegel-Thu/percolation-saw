import RepairAnnularContactPrefixes
import RepairRailOrderedContacts
import RepairLinkageClip

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph} {D : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : WeakRailedAnnulus D a s)

private theorem draw_edge_in_cycle_of_interior (d : LocalDrawing G) (C : GraphCycle G)
    (e : G.Edge) (he : e ∈ d.localEdges) (u : UnitInterval)
    (u0 : u ≠ intervalZero) (u1 : u ≠ intervalOne)
    (h : d.edgeArc e he u ∈ d.cycleImage C) : e ∈ C.edgeSet := by
  rcases h with ⟨v,_,hv⟩ | hz
  · exact (d.arc_avoids_vertices e he u u0 u1 v hv.symm).elim
  · obtain ⟨f,hf⟩ := mem_iUnion.mp hz
    obtain ⟨hfc,hz⟩ := mem_iUnion.mp hf
    obtain ⟨hfl,hz⟩ := mem_iUnion.mp hz
    obtain ⟨v,hv⟩ := hz
    by_contra h
    have hef : e ≠ f := fun h' => h (h'.symm ▸ hfc)
    exact (d.arcs_intersect_at_ends e f he hfl hef u v hv.symm).1.elim u0 u1

private theorem interval_closed_images_disjoint (d : LocalDrawing G)
    {P : GraphPath G} {l m n k : Fin (P.length+1)}
    (L : AnnularRailInterval P l m) (U : AnnularRailInterval P n k)
    (hlt : m.val < n.val) : Disjoint (d.pathImage L.path) (d.pathImage U.path) := by
  let W : PathLinkage G := ⟨2,fun i => if i = 0 then L.path else U.path,by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa using L.disjoint_of_intervals U hlt
    · simpa using (L.disjoint_of_intervals U hlt).symm
    · exact (hij rfl).elim⟩
  simpa [W] using W.pathImage_disjoint d (i := 0) (j := 1) (show (0 : Fin 2) ≠ 1 by decide)

/-- Every original edge between two circle-contact indices belongs to that
actual circle, not just both adjacent vertices. This rules out a spurious
chord through the connected contact interval. -/
theorem WeakRailedAnnulus.contact_edges_between (r : Fin a) (t : Fin s)
    (i j : Fin ((R.rail t).length+1)) (e : Fin (R.rail t).length)
    (hi : i.val ≤ e.val) (hj : e.val < j.val)
    (hri : (R.rail t).vertex i ∈ (R.circle r).cycle.vertexSet)
    (hrj : (R.rail t).vertex j ∈ (R.circle r).cycle.vertexSet) :
    (R.rail t).edge e ∈ (R.circle r).cycle.edgeSet := by
  let P := R.rail t
  let C := (R.circle r).cycle
  let d := D.drawing
  let K := d.cycleImage C ∩ d.pathImage P
  obtain ⟨L⟩ := AnnularRailInterval.exists_of_le (P := P) (lo := 0) (hi := e.castSucc) (by simp)
  obtain ⟨U⟩ := AnnularRailInterval.exists_of_le (P := P) (lo := e.succ)
    (hi := Fin.last P.length) (by simpa only [Fin.val_succ,Fin.val_last] using (Nat.succ_le_of_lt e.isLt))
  let l := d.pathImage L.path
  let u := d.pathImage U.path
  have hd : Disjoint l u := interval_closed_images_disjoint d L U (by simp)
  have hL : IsClosed l := d.pathImage_isClosed _ (L.edge_subset.trans (R.rail_edges_local t))
  have hU : IsClosed u := d.pathImage_isClosed _ (U.edge_subset.trans (R.rail_edges_local t))
  have va (x : Fin (P.length+1)) :
      d.vertexPoint (P.vertex x) ∈ l ∪ u := by
    by_cases hx : x.val ≤ e.val
    · exact Or.inl (Or.inl ⟨_,L.vertex_of_index x (by simp) hx,rfl⟩)
    · exact Or.inr (Or.inl ⟨_,U.vertex_of_index x (by simp; omega) (by simp; omega),rfl⟩)
  by_contra he
  have hcov : K ⊆ l ∪ u := by
    rintro z ⟨hz,hzp⟩
    rcases hzp with ⟨v,⟨k,rfl⟩,rfl⟩ | hza
    · exact va k
    · obtain ⟨f,hf⟩ := mem_iUnion.mp hza
      obtain ⟨⟨k,rfl⟩,hf⟩ := mem_iUnion.mp hf
      by_cases hke : k.val < e.val
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr
          ⟨L.edges.symm ▸ ⟨k,by simp,hke,rfl⟩,hf⟩⟩))
      · by_cases hek : e.val < k.val
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr
            ⟨U.edges.symm ▸ ⟨k,by simp; omega,by simp, rfl⟩,hf⟩⟩))
        · have hk : k = e := Fin.ext (by omega)
          subst k
          obtain ⟨he',hfa⟩ := mem_iUnion.mp hf
          obtain ⟨q,rfl⟩ := hfa
          by_cases hq0 : q = intervalZero
          · rw [hq0,d.arc_start]
            rcases P.incidence e with h | h
            · rw [h.1]; exact va e.castSucc
            · rw [h.1]; exact va e.succ
          · by_cases hq1 : q = intervalOne
            · rw [hq1,d.arc_end]
              rcases P.incidence e with h | h
              · rw [h.2]; exact va e.succ
              · rw [h.2]; exact va e.castSucc
            · exact (he (draw_edge_in_cycle_of_interior d C _ he' q hq0 hq1 hz)).elim
  have hk' := (R.circle_rail_connected r t).isPreconnected
  have hiK : d.vertexPoint (P.vertex i) ∈ K :=
    ⟨Or.inl ⟨_,hri,rfl⟩,Or.inl ⟨_,⟨i,rfl⟩,rfl⟩⟩
  have hjK : d.vertexPoint (P.vertex j) ∈ K :=
    ⟨Or.inl ⟨_,hrj,rfl⟩,Or.inl ⟨_,⟨j,rfl⟩,rfl⟩⟩
  have hil : d.vertexPoint (P.vertex i) ∈ l :=
    Or.inl ⟨_,L.vertex_of_index i (by simp) hi,rfl⟩
  have hju : d.vertexPoint (P.vertex j) ∈ u :=
    Or.inl ⟨_,U.vertex_of_index j (by simpa using hj) (by simpa only [Fin.val_last] using Nat.le_of_lt_succ j.isLt),rfl⟩
  have hcl : K ⊆ lᶜ ∪ uᶜ := by
    intro x hx
    by_cases hlx : x ∈ l
    · exact Or.inr (Set.disjoint_left.mp hd hlx)
    · exact Or.inl hlx
  obtain ⟨z,hz,hzl,hzu⟩ := hk' lᶜ uᶜ hL.isOpen_compl hU.isOpen_compl hcl
      ⟨_,hjK,fun h => Set.disjoint_left.mp hd h hju⟩
      ⟨_,hiK,Set.disjoint_left.mp hd hil⟩
  exact (hcov hz).elim hzl hzu

/-- A single circle/rail contact is an actual common original subpath;
both the original vertex and edge identities are exactly recorded. -/
structure AnnularPhysicalContact (r : Fin a) (t : Fin s) where
  lo : Fin ((R.rail t).length+1)
  hi : Fin ((R.rail t).length+1)
  arc : AnnularRailInterval (R.rail t) lo hi
  lo_row : (R.rail t).vertex lo ∈ (R.circle r).cycle.vertexSet
  hi_row : (R.rail t).vertex hi ∈ (R.circle r).cycle.vertexSet
  vertices : arc.path.vertexSet = (R.rail t).vertexSet ∩ (R.circle r).cycle.vertexSet
  edges : arc.path.edgeSet = (R.rail t).edgeSet ∩ (R.circle r).cycle.edgeSet

theorem WeakRailedAnnulus.physical_contact_exists (r : Fin a) (t : Fin s) :
    Nonempty (AnnularPhysicalContact R r t) := by
  classical
  let P := R.rail t
  let C := (R.circle r).cycle
  let F := Finset.univ.filter (fun i : Fin (P.length+1) => P.vertex i ∈ C.vertexSet)
  obtain ⟨pos,hpos,_⟩ := R.circles_met_in_order t
  have hF : F.Nonempty := ⟨pos r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos r⟩⟩
  let lo := F.min' hF
  let hi := F.max' hF
  have hlo := (Finset.mem_filter.mp (F.min'_mem hF)).2
  have hhi := (Finset.mem_filter.mp (F.max'_mem hF)).2
  have hb (k : Fin (P.length+1)) (hk : P.vertex k ∈ C.vertexSet) : lo ≤ k ∧ k ≤ hi := by
    have h : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
    exact ⟨F.min'_le k h,F.le_max' k h⟩
  obtain ⟨Q⟩ := AnnularRailInterval.exists_of_le (P := P) (lo := lo) (hi := hi)
    (F.min'_le hi (F.max'_mem hF))
  refine ⟨⟨lo,hi,Q,hlo,hhi,?_,?_⟩⟩
  · rw [Q.vertices]
    ext v
    constructor
    · rintro ⟨k,hlo',hhi',rfl⟩
      exact ⟨⟨k,rfl⟩,R.contact_indices_convex r t lo hi k hlo' hhi' hlo hhi⟩
    · rintro ⟨⟨k,rfl⟩,hk⟩
      exact ⟨k,(hb k hk).1,(hb k hk).2,rfl⟩
  · rw [Q.edges]
    ext e
    constructor
    · rintro ⟨k,hlo',hhi',rfl⟩
      exact ⟨⟨k,rfl⟩,R.contact_edges_between r t lo hi k hlo' hhi' hlo hhi⟩
    · rintro ⟨⟨k,rfl⟩,hk⟩
      have hends : G.src (P.edge k) ∈ C.vertexSet ∧ G.dst (P.edge k) ∈ C.vertexSet := by
        obtain ⟨i,hei⟩ := hk
        rw [← hei]
        rcases C.incidence i with h | h
        · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
        · exact ⟨⟨_,h.1.symm⟩,⟨_,h.2.symm⟩⟩
      rcases P.incidence k with h | h
      · exact ⟨k,(hb _ (h.1 ▸ hends.1)).1,(hb _ (h.2 ▸ hends.2)).2,rfl⟩
      · exact ⟨k,(hb _ (h.2 ▸ hends.2)).1,(hb _ (h.1 ▸ hends.1)).2,rfl⟩

/-- Two different physical contact runs have disjoint original vertices. -/
theorem AnnularPhysicalContact.disjoint {r r' : Fin a} {t t' : Fin s}
    (X : AnnularPhysicalContact R r t) (Y : AnnularPhysicalContact R r' t')
    (hne : (r,t) ≠ (r',t')) : Disjoint X.arc.path.vertexSet Y.arc.path.vertexSet := by
  rw [X.vertices,Y.vertices]
  by_cases h : r = r'
  · have ht : t ≠ t' := fun ht => hne (Prod.ext h ht)
    exact (R.rails_disjoint t t' ht).mono inter_subset_left inter_subset_left
  · exact (R.circle_vertices_disjoint r r' h).mono inter_subset_right inter_subset_right

#print axioms WeakRailedAnnulus.physical_contact_exists
#print axioms AnnularPhysicalContact.disjoint
#print axioms WeakRailedAnnulus.contact_edges_between
end Q23.Repair
