import RepairCombingCutCapIteration

open Set
namespace Q23.Repair

private theorem cap_path_shared_edge_has_common_vertex {G : FiniteMultigraph}
    (P : GraphPath G) (C : GraphCycle G) {e : G.Edge}
    (hP : e ∈ P.edgeSet) (hC : e ∈ C.edgeSet) : (P.vertexSet ∩ C.vertexSet).Nonempty := by
  have h₁ : G.src e ∈ P.vertexSet := by
    obtain ⟨i,rfl⟩ := hP
    rcases P.incidence i with h | h
    · exact ⟨_,h.1.symm⟩
    · exact ⟨_,h.1.symm⟩
  have h₂ : G.src e ∈ C.vertexSet := by
    obtain ⟨i,rfl⟩ := hC
    rcases C.incidence i with h | h
    · exact ⟨_,h.1.symm⟩
    · exact ⟨_,h.1.symm⟩
  exact ⟨G.src e,h₁,h₂⟩

theorem AnnularOuterSide.meets_own_deep_row
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    (P : AnnularOuterSide R hw S)
    (b : ℕ) (hb : 2*b+2 ≤ a) (hbl : 1 < b)
    (hit : (A.drawing.pathInterior (P.piece.val.path S) ∩ R.toWeakRailedAnnulus.trimClosed b hb).Nonempty) :
    ((P.piece.val.path S).vertexSet ∩
      (R.circle (R.toWeakRailedAnnulus.trimOuterIndex b hb)).cycle.vertexSet).Nonempty := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
  let J := R.toWeakRailedAnnulus.trimOuterIndex b hb
  let Q := P.piece.val.path S
  let d := A.drawing
  obtain ⟨x,hx,hW⟩ := hit
  by_cases h : x ∈ (R.circle J).disk.openDisk
  · have hs := ((R.circle O).mem_boundary_iff_vertex Q.start).mpr P.start_outer
    rw [(R.circle O).disk.boundary_eq_closed_sdiff_open] at hs
    exact (R.circle J).path_has_contact_of_points_opposite Q (P.piece.geometry R hw S).1 hx.1
      (Or.inl ⟨Q.start,⟨0,rfl⟩,rfl⟩) h (fun h' => hs.2 (R.nested O J hbl h'))
  · have hB : x ∈ (R.circle J).disk.boundary :=
      (R.circle J).disk.boundary_eq_closed_sdiff_open.symm ▸ ⟨hW.1,h⟩
    by_cases he : Disjoint Q.edgeSet (R.circle J).cycle.edgeSet
    · have H : x ∈ d.pathImage Q ∩ d.cycleImage (R.circle J).cycle :=
        ⟨hx.1,(R.circle J).image_eq_boundary.symm ▸ hB⟩
      rw [drawing_path_cycle_inter_of_edge_disjoint d Q (R.circle J).cycle he] at H
      obtain ⟨v,hv,_⟩ := H
      exact ⟨v,hv⟩
    · obtain ⟨e,he₁,he₂⟩ := Set.not_disjoint_iff.mp he
      exact cap_path_shared_edge_has_common_vertex Q (R.circle J).cycle he₁ he₂

private theorem cap_member_has_edge_incident
    {G : FiniteMultigraph} (P : GraphPath G) (hp : 0 < P.length)
    (v : G.Vertex) (hv : v ∈ P.vertexSet) :
    ∃ e ∈ P.edgeSet, G.IncidentAt e v := by
  obtain ⟨i,rfl⟩ := hv
  by_cases hi : i.val < P.length
  · let j : Fin P.length := ⟨i.val,hi⟩
    have he : j.castSucc = i := Fin.ext rfl
    refine ⟨P.edge j,⟨j,rfl⟩,?_⟩
    have h := P.incidence j
    rw [he] at h
    exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  · let j : Fin P.length := ⟨P.length-1,by omega⟩
    have he : j.succ = i := Fin.ext (by have := i.isLt; change P.length-1+1=i.val; omega)
    refine ⟨P.edge j,⟨j,rfl⟩,?_⟩
    have h := P.incidence j
    rw [he] at h
    exact h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

private theorem cap_count_at_most_two {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s : ℕ} {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    (p q r : AnnularOuterSide R hw S)
    (hpq : p.piece ≠ q.piece) (hpr : p.piece ≠ r.piece) (hqr : q.piece ≠ r.piece)
    (v : G.Vertex) (hp : v ∈ (p.piece.val.path S).vertexSet)
    (hq : v ∈ (q.piece.val.path S).vertexSet) (hr : v ∈ (r.piece.val.path S).vertexSet) : False := by
  have noEdge (P Q : AnnularActivePiece R hw S) (hne : P ≠ Q) :
      Disjoint (P.val.path S).edgeSet (Q.val.path S).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he₁ he₂
    rw [(P.val.path_spec S).2.2.2.2.2] at he₁
    rw [(Q.val.path_spec S).2.2.2.2.2] at he₂
    obtain ⟨i,rfl,hi⟩ := he₁
    obtain ⟨j,hij,hj⟩ := he₂
    have he := S.edge_injective hij
    subst j
    exact hne (Subtype.ext (P.val.edge_unique Q.val hi hj))
  obtain ⟨e,he,hei⟩ := cap_member_has_edge_incident (p.piece.val.path S) (p.piece.val.path_spec S).2.1 v hp
  obtain ⟨f,hf,hfj⟩ := cap_member_has_edge_incident (q.piece.val.path S) (q.piece.val.path_spec S).2.1 v hq
  obtain ⟨g,hg,hgq⟩ := cap_member_has_edge_incident (r.piece.val.path S) (r.piece.val.path_spec S).2.1 v hr
  have hef : e ≠ f := fun hh => Set.disjoint_left.mp (noEdge p.piece q.piece hpq) he (hh.symm ▸ hf)
  have heg : e ≠ g := fun hh => Set.disjoint_left.mp (noEdge p.piece r.piece hpr) he (hh.symm ▸ hg)
  have hfg : f ≠ g := fun hh => Set.disjoint_left.mp (noEdge q.piece r.piece hqr) hf (hh.symm ▸ hg)
  obtain ⟨i,rfl⟩ := p.piece.val.path_vertexSet_subset S hp
  have h₁ := graphCycle_incident_edge_is_prev_or_next S i e (p.piece.val.path_edgeSet_subset S he) hei
  have h₂ := graphCycle_incident_edge_is_prev_or_next S i f (q.piece.val.path_edgeSet_subset S hf) hfj
  have h₃ := graphCycle_incident_edge_is_prev_or_next S i g (r.piece.val.path_edgeSet_subset S hg) hgq
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    first | exact hef (h₁.trans h₂.symm) | exact heg (h₁.trans h₃.symm) | exact hfg (h₂.trans h₃.symm)

/-- The nested original mountains yield the actual bramble lower bound
against bags of the physical supports, with no more than two members
incident to a vertex. This does not assert that normalizing preserves bag
capacity; that transport is independent. -/
theorem AnnularOuterSide.no_deep_outer_cap_of_bags
    {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
    {R : RailedAnnulus A a s} {hw : 4 ≤ a} {S : GraphCycle G}
    {N : Type*} [PartialOrder N] {k : ℕ} (D : AnnularSectionBags G k N)
    (T : Set G.Vertex) (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hTout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hmin : ∀ C : GraphCycle G, TerminalCycle G T C →
      annularPaidEdgeCount (annularWorkZeroEdges R) S ≤ annularPaidEdgeCount (annularWorkZeroEdges R) C)
    (hfit : 2*(2*k+2)+2 ≤ a) (P : AnnularOuterSide R hw S) :
    Disjoint (A.drawing.pathInterior (P.piece.val.path S))
      (R.toWeakRailedAnnulus.trimClosed (2*k+2) hfit) := by
  by_contra hn
  have hdeep := Set.not_disjoint_iff_nonempty_inter.mp hn
  obtain ⟨F,_,hF,_,hFinj⟩ := AnnularOuterSide.descent_family T hT hST hTout hmin (2*k) hfit P hdeep
  let m := 2*k+1
  let row : Fin m → Fin a := fun i => ⟨i.val+2,by have := i.isLt; dsimp [m] at *; omega⟩
  have hrow : Function.Injective row := fun i j h =>
    Fin.ext (by have he := congrArg Fin.val h; change i.val+2=j.val+2 at he; omega)
  let L (i : Fin m) := (F i).piece.val.path S
  let J (i : Fin m) := (R.circle (row i)).cycle
  let B (i : Fin m) := (L i).vertexSet ∪ (J i).vertexSet
  have htouch (i j : Fin m) (hij : i.val ≤ j.val) :
      ((L j).vertexSet ∩ (J i).vertexSet).Nonempty := by
    have hb : 2*(j.val+2)+2 ≤ a := by have := j.isLt; dsimp [m] at *; omega
    rcases lt_or_eq_of_le hij with hlt | he
    · exact (F j).piece.outer_cap_meets_row_of_deep_hit R hw S (F j).start_outer
        (j.val+2) hb (row i) (by change 1 < i.val+2; omega)
        (by change i.val+2 < j.val+2; omega) (hF j)
    · have hi : i = j := Fin.ext he
      subst i
      exact (F j).meets_own_deep_row (j.val+2) hb (by omega) (hF j)
  have htrace (i : Fin m) : RootedBagSubtree (D.trace (B i)) := by
    rw [show B i = _ from rfl,D.trace_union]
    exact (D.trace_path (L i)).union_of_inter D.ancestors (D.trace_cycle (J i))
      (D.trace_nonempty_inter (htouch i i le_rfl))
  have hpair (i j : Fin m) : (B i ∩ B j).Nonempty := by
    rcases le_total i.val j.val with h | h
    · obtain ⟨v,hv,hw⟩ := htouch i j h
      exact ⟨v,Or.inr hw,Or.inl hv⟩
    · obtain ⟨v,hv,hw⟩ := htouch j i h
      exact ⟨v,Or.inl hv,Or.inr hw⟩
  have hin (v : G.Vertex) (i j q : Fin m)
      (hi : v ∈ B i) (hj : v ∈ B j) (hq : v ∈ B q) : i = j ∨ i = q ∨ j = q := by
    have hRR (x y z : Fin m) (h₁ : v ∈ (L x).vertexSet)
        (h₂ : v ∈ (L y).vertexSet) (hz : v ∈ (J z).vertexSet) : x = y := by
      by_contra hn'
      have hne : (F x).piece.val ≠ (F y).piece.val :=
        fun h => hn' (hFinj (Subtype.ext h))
      have hnot : v ∉ ({(L x).start,(L x).finish} : Set G.Vertex) := by
        let O := R.toWeakRailedAnnulus.trimOuterIndex 1 hw
        have he : O ≠ row z := by
          intro h
          have h' := congrArg Fin.val h
          change 1 = z.val+2 at h'
          omega
        rintro (h | h)
        · exact Set.disjoint_left.mp (R.circle_vertices_disjoint O (row z) he)
            ((F x).start_outer) (h ▸ hz)
        · exact Set.disjoint_left.mp (R.circle_vertices_disjoint O (row z) he)
            ((F x).finish_outer) ((mem_singleton_iff.mp h) ▸ hz)
      exact Set.disjoint_left.mp ((F x).piece.val.interiors_disjoint S (F y).piece.val hne)
        ⟨h₁,hnot⟩ h₂
    have hCC (x y : Fin m) (h₁ : v ∈ (J x).vertexSet)
        (h₂ : v ∈ (J y).vertexSet) : x = y := by
      by_contra hn'
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint _ _ (fun h => hn' (hrow h))) h₁ h₂
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hq with hq | hq
    · by_contra! hn'
      exact cap_count_at_most_two (F i) (F j) (F q)
        (fun h => hn'.1 (hFinj h)) (fun h => hn'.2.1 (hFinj h))
        (fun h => hn'.2.2 (hFinj h)) v hi hj hq
    · exact Or.inl (hRR i j q hi hj hq)
    · exact Or.inr (Or.inl (hRR i q j hi hq hj))
    · exact Or.inr (Or.inr (hCC j q hj hq))
    · exact Or.inr (Or.inr (hRR j q i hj hq hi))
    · exact Or.inr (Or.inl (hCC i q hi hq))
    · exact Or.inl (hCC i j hi hj)
    · exact Or.inl (hCC i j hi hj)
  exact Nat.not_succ_le_self _ (annular_bramble_member_count_le_double_bag D B htrace hpair hin)

#print axioms AnnularOuterSide.meets_own_deep_row
#print axioms AnnularOuterSide.no_deep_outer_cap_of_bags
end Q23.Repair
