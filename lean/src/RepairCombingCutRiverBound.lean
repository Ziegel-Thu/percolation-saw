import RepairCombingCutRiverCounting

open Set
namespace Q23.Repair

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {S : GraphCycle G}

/-- Each original drawn river meets every strictly intermediate work row
at an original graph vertex, not just in its planar image. -/
theorem AnnularOriginalRivers.meets_strict_work_row (P : AnnularOriginalRivers R S) (i : Fin P.count)
    (j : Fin a) (ho : 1 < j.val) (hi : j.val < a-2) :
    (((P.river i).vertexSet) ∩ (R.circle j).cycle.vertexSet).Nonempty := by
  let O := R.toWeakRailedAnnulus.trimOuterIndex 1 P.work_fit
  let I := R.toWeakRailedAnnulus.trimInnerIndex 1 P.work_fit
  have hO : O.val < j.val := ho
  have hI : j.val < I.val := by
    dsimp [I,WeakRailedAnnulus.trimInnerIndex]
    have h := P.work_fit
    omega
  let Q := P.river i
  have hs : A.drawing.vertexPoint Q.start ∉ (R.circle j).disk.closedDisk := by
    have h := ((R.circle O).mem_boundary_iff_vertex Q.start).mpr (P.outer_end i)
    rw [(R.circle O).disk.boundary_eq_closed_sdiff_open] at h
    exact fun h' => h.2 (R.nested O j hO h')
  have hf : A.drawing.vertexPoint Q.finish ∈ (R.circle j).disk.openDisk := by
    have h := ((R.circle I).mem_boundary_iff_vertex Q.finish).mpr (P.inner_end i)
    rw [(R.circle I).disk.boundary_eq_closed_sdiff_open] at h
    exact R.nested j I hI h.1
  by_contra hn
  have ha (k : Fin (Q.length+1)) : Q.vertex k ∉ (R.circle j).cycle.vertexSet := by
    intro hv
    exact hn ⟨Q.vertex k,⟨k,rfl⟩,hv⟩
  have hside := (R.circle j).circle_inside_iff_path_interval Q 0 (Fin.last Q.length)
    (fun k _ _ => ha k) (fun e _ _ => P.local_edges i ⟨e,rfl⟩)
    (Fin.last Q.length) (Nat.zero_le _) le_rfl
  exact hs (combing_openDisk_subset_closedDisk _ (hside.mpr hf))

private theorem path_positive_has_incident {G : FiniteMultigraph} (P : GraphPath G) (hp : 0 < P.length)
    (v : G.Vertex) (hv : v ∈ P.vertexSet) :
    ∃ e ∈ P.edgeSet, G.IncidentAt e v := by
  obtain ⟨i,rfl⟩ := hv
  by_cases hi : i.val < P.length
  · let j : Fin P.length := ⟨i.val,hi⟩
    have hh : j.castSucc = i := Fin.ext rfl
    refine ⟨P.edge j,⟨j,rfl⟩,?_⟩
    have h := P.incidence j
    rw [hh] at h
    exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  · let j : Fin P.length := ⟨P.length-1,by omega⟩
    have hh : j.succ = i := Fin.ext (by have := i.isLt; change P.length-1+1=i.val; omega)
    refine ⟨P.edge j,⟨j,rfl⟩,?_⟩
    have h := P.incidence j
    rw [hh] at h
    exact h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)

/-- At most two different edge-disjoint original rivers can touch a vertex
of the source cycle, because there are exactly two physical source
incidences there. -/
theorem AnnularOriginalRivers.at_most_two_at_vertex (P : AnnularOriginalRivers R S)
    (hE : ∀ i j : Fin P.count, i ≠ j → Disjoint (P.river i).edgeSet (P.river j).edgeSet)
    (v : G.Vertex) (i j q : Fin P.count)
    (hi : v ∈ (P.river i).vertexSet) (hj : v ∈ (P.river j).vertexSet)
    (hq : v ∈ (P.river q).vertexSet) : i = j ∨ i = q ∨ j = q := by
  by_contra! h
  obtain ⟨e,he,hei⟩ := path_positive_has_incident (P.river i) (P.positive i) v hi
  obtain ⟨f,hf,hfj⟩ := path_positive_has_incident (P.river j) (P.positive j) v hj
  obtain ⟨g,hg,hgq⟩ := path_positive_has_incident (P.river q) (P.positive q) v hq
  have hef : e ≠ f := fun hh => Set.disjoint_left.mp (hE i j h.1) he (hh.symm ▸ hf)
  have heg : e ≠ g := fun hh => Set.disjoint_left.mp (hE i q h.2.1) he (hh.symm ▸ hg)
  have hfg : f ≠ g := fun hh => Set.disjoint_left.mp (hE j q h.2.2) hf (hh.symm ▸ hg)
  obtain ⟨p,rfl⟩ := P.vertices_in_source i hi
  have h₁ := graphCycle_incident_edge_is_prev_or_next S p e (P.edges_in_source i he) hei
  have h₂ := graphCycle_incident_edge_is_prev_or_next S p f (P.edges_in_source j hf) hfj
  have h₃ := graphCycle_incident_edge_is_prev_or_next S p g (P.edges_in_source q hg) hgq
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    first | exact hef (h₁.trans h₂.symm) | exact heg (h₁.trans h₃.symm) | exact hfg (h₂.trans h₃.symm)

/-- A vertex of any strict work row belongs to at most one river. -/
theorem AnnularOriginalRivers.at_most_one_at_row_vertex (P : AnnularOriginalRivers R S)
    (i j : Fin P.count) (p : Fin a) (ho : 1 < p.val) (hi : p.val < a-2)
    (v : G.Vertex) (h : v ∈ (R.circle p).cycle.vertexSet)
    (h₁ : v ∈ (P.river i).vertexSet) (h₂ : v ∈ (P.river j).vertexSet) : i = j := by
  by_contra hne
  have hnot (v : G.Vertex) (hv : v ∈ (R.circle p).cycle.vertexSet) :
      v ∉ ({(P.river i).start,(P.river i).finish} : Set G.Vertex) := by
    rintro (h | h)
    · have he : p ≠ R.toWeakRailedAnnulus.trimOuterIndex 1 P.work_fit := by
        intro h'
        have hh := congrArg Fin.val h'
        change p.val = 1 at hh
        omega
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint _ _ he) hv (h.symm ▸ P.outer_end i)
    · have he : p ≠ R.toWeakRailedAnnulus.trimInnerIndex 1 P.work_fit := by
        intro h'
        have hh := congrArg Fin.val h'
        change p.val = a-1-1 at hh
        omega
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint _ _ he) hv (h.symm ▸ P.inner_end i)
  exact Set.disjoint_left.mp (P.disjoint i j hne) ⟨h₁,hnot v h⟩ h₂

/-- Concrete bramble count on the original local supports. The assumption of
small bags belongs to the input graph of this version; applying the same
count to normalized supports uses the corresponding transported contacts. -/
theorem AnnularOriginalRivers.count_le_double_of_bags
    {N : Type*} [PartialOrder N] {k : ℕ} (P : AnnularOriginalRivers R S)
    (D : AnnularSectionBags G k N) (ha : 2*k+5 ≤ a)
    (hE : ∀ i j : Fin P.count, i ≠ j → Disjoint (P.river i).edgeSet (P.river j).edgeSet) :
    P.count ≤ 2*k := by
  by_contra! h
  let m := 2*k+1
  let selected : Fin m → Fin P.count := fun i => ⟨i.val,by have := i.isLt; dsimp [m] at *; omega⟩
  let row : Fin m → Fin a := fun i => ⟨i.val+2,by have := i.isLt; dsimp [m] at *; omega⟩
  have hsel : Function.Injective selected := fun _ _ h => Fin.ext (congrArg (fun j : Fin P.count => j.val) h)
  have hrow : Function.Injective row := fun i j h =>
    Fin.ext (by have he := congrArg Fin.val h; change i.val+2=j.val+2 at he; omega)
  have hlo (i : Fin m) : 1 < (row i).val := by change 1 < i.val+2; omega
  have hhi (i : Fin m) : (row i).val < a-2 := by
    have := i.isLt
    change i.val+2 < a-2
    dsimp [m] at *
    omega
  have hr (i j : Fin m) : ((P.river (selected i)).vertexSet ∩ (R.circle (row j)).cycle.vertexSet).Nonempty :=
    P.meets_strict_work_row (selected i) (row j) (hlo j) (hhi j)
  have hm (v : G.Vertex) (i j q : Fin m)
      (hi : v ∈ (P.river (selected i)).vertexSet ∪ (R.circle (row i)).cycle.vertexSet)
      (hj : v ∈ (P.river (selected j)).vertexSet ∪ (R.circle (row j)).cycle.vertexSet)
      (hq : v ∈ (P.river (selected q)).vertexSet ∪ (R.circle (row q)).cycle.vertexSet) :
      i = j ∨ i = q ∨ j = q := by
    have hRR (x y z : Fin m) (h₁ : v ∈ (P.river (selected x)).vertexSet)
        (h₂ : v ∈ (P.river (selected y)).vertexSet) (hz : v ∈ (R.circle (row z)).cycle.vertexSet) :
        x = y := hsel (P.at_most_one_at_row_vertex (selected x) (selected y) (row z)
          (hlo z) (hhi z) v hz h₁ h₂)
    have hCC (x y : Fin m) (h₁ : v ∈ (R.circle (row x)).cycle.vertexSet)
        (h₂ : v ∈ (R.circle (row y)).cycle.vertexSet) : x = y := by
      by_contra hn
      exact Set.disjoint_left.mp (R.circle_vertices_disjoint _ _ (fun h => hn (hrow h))) h₁ h₂
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hq with hq | hq
    · exact (P.at_most_two_at_vertex hE v _ _ _ hi hj hq).imp (fun h => hsel h) (fun h => h.imp (fun h => hsel h) (fun h => hsel h))
    · exact Or.inl (hRR i j q hi hj hq)
    · exact Or.inr (Or.inl (hRR i q j hi hq hj))
    · exact Or.inr (Or.inr (hCC j q hj hq))
    · exact Or.inr (Or.inr (hRR j q i hj hq hi))
    · exact Or.inr (Or.inl (hCC i q hi hq))
    · exact Or.inl (hCC i j hi hj)
    · exact Or.inl (hCC i j hi hj)
  have hbad := annular_row_river_count_le_double_bag D
    (fun i => P.river (selected i)) (fun j => (R.circle (row j)).cycle) hr hm
  exact (Nat.not_succ_le_self _) hbad

#print axioms AnnularOriginalRivers.meets_strict_work_row
#print axioms AnnularOriginalRivers.at_most_two_at_vertex
#print axioms AnnularOriginalRivers.count_le_double_of_bags
end Q23.Repair
