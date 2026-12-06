import RepairNestedRowOrder

open Set
namespace Q23.Repair

private theorem row_graphPath_edge_injective {G : FiniteMultigraph} (p : GraphPath G) :
    Function.Injective p.edge := by
  intro a b hab
  have ha := p.incidence a
  have hb := p.incidence b
  rw [← hab] at hb
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h


/-- Actual pair of pieces of a row extending from the outer leg through
the middle leg to the inner leg (or the opposite orientation). -/
structure DryWellRowHalf {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {T : Set G.Vertex} {w : ℕ} (W : DryWell D T w)
    (i j k : Fin W.legCount) (o : Fin w) (left : Bool) where
  first : GraphPath G
  second : GraphPath G
  first_pos : 0 < first.length
  second_pos : 0 < second.length
  joint : first.finish = second.start
  first_circle : first.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet
  second_circle : second.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet
  edges_disjoint : Disjoint first.edgeSet second.edgeSet
  meet_only_joint : first.vertexSet ∩ second.vertexSet ⊆ {first.finish}
  contact_first : first.start ∈ (W.leg (if left then i else k)).vertexSet
  contact_middle : first.finish ∈ (W.leg j).vertexSet
  contact_last : second.finish ∈ (W.leg (if left then k else i)).vertexSet
  extra : ∀ v ∈ first.vertexSet ∪ second.vertexSet,
    v ∉ ({first.start,first.finish,second.finish} : Set G.Vertex) →
    v ∈ (W.cycles.circle o).cycle.vertexSet ∧
    v ∉ (W.leg i).vertexSet ∧ v ∉ (W.leg j).vertexSet ∧ v ∉ (W.leg k).vertexSet ∧
    D.drawing.vertexPoint v ∈ W.ordinarySide i ∧
    D.drawing.vertexPoint v ∉ W.ordinarySide k

/-- A single real circle realizes both horizontal row halves, including
the exclusion properties needed by the seven-layer rerouting argument. -/
theorem DryWell.horizontal_row_halves {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i j k : Fin W.legCount) (o : Fin w)
    (hi : (W.level i).val < o.val) (hj : (W.level j).val < o.val) (hk : (W.level k).val < o.val)
    (hij : i ≠ j) (hjk : j ≠ k)
    (hSj : W.ordinarySide j ⊆ W.ordinarySide i)
    (hSk : W.ordinarySide k ⊆ W.ordinarySide j) :
    Nonempty (DryWellRowHalf W i j k o true × DryWellRowHalf W i j k o false) := by
  obtain ⟨p,hp,himg,a,b,c,d,h₀,hab,hbc,hcd,hd,hI,hJ,hK,_,hOrd⟩ :=
    W.nested_three_row_contact_order i j k o hi hj hk hij hjk hSj hSk
  let z : Fin (p.length+1) := 0
  let l : Fin (p.length+1) := Fin.last p.length
  have vertexProps (t : Fin (p.length+1)) :
      p.vertex t ∈ (W.cycles.circle o).cycle.vertexSet ∧
        D.drawing.vertexPoint (p.vertex t) ∈ W.ordinarySide i := by
    have hm := (D.drawing.vertex_mem_pathImage_iff p _).mpr ⟨t,rfl⟩
    rw [himg] at hm
    exact ⟨((W.cycles.circle o).mem_boundary_iff_vertex _).mp hm.1,hm.2⟩
  have rowContact (l : Fin W.legCount) (s t : Fin (p.length+1))
      (he : pathCycleVertices (W.leg l) (W.cycles.circle o).cycle = {p.vertex s,p.vertex t})
      (u : Fin (p.length+1)) :
      p.vertex u ∈ (W.leg l).vertexSet ↔ u = s ∨ u = t := by
    constructor
    · intro h
      have hh : p.vertex u ∈ pathCycleVertices (W.leg l) (W.cycles.circle o).cycle :=
        ⟨h,(vertexProps u).1⟩
      rw [he,mem_insert_iff,mem_singleton_iff] at hh
      exact hh.imp (fun h => p.vertex_injective h) (fun h => p.vertex_injective h)
    · rintro (hu|hu)
      · rw [hu]
        exact (show p.vertex s ∈ pathCycleVertices (W.leg l) (W.cycles.circle o).cycle from
          he.symm ▸ Or.inl rfl).1
      · rw [hu]
        exact (show p.vertex t ∈ pathCycleVertices (W.leg l) (W.cycles.circle o).cycle from
          he.symm ▸ Or.inr rfl).1
  have cI := rowContact i z l
    (show pathCycleVertices (W.leg i) (W.cycles.circle o).cycle = {p.vertex z,p.vertex l} from hI)
  have cJ := rowContact j a d hJ
  have cK := rowContact k b c hK
  have piece (s t u : Fin (p.length+1)) (hst : s.val < t.val) (htu : t.val < u.val) :
      ∃ P Q : GraphPath G, 0 < P.length ∧ 0 < Q.length ∧
        P.start = p.vertex s ∧ P.finish = p.vertex t ∧
        Q.start = p.vertex t ∧ Q.finish = p.vertex u ∧
        P.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet ∧
        Q.edgeSet ⊆ (W.cycles.circle o).cycle.edgeSet ∧
        Disjoint P.edgeSet Q.edgeSet ∧ P.vertexSet ∩ Q.vertexSet ⊆ {P.finish} ∧
        ∀ v ∈ P.vertexSet ∪ Q.vertexSet,
          ∃ n : Fin (p.length+1), s.val ≤ n.val ∧ n.val ≤ u.val ∧ p.vertex n = v := by
    obtain ⟨P,hP,hPs,hPf,hPv,hPe⟩ := p.interval_exact s t hst.le
    obtain ⟨Q,hQ,hQs,hQf,hQv,hQe⟩ := p.interval_exact t u htu.le
    refine ⟨P,Q,by omega,by omega,hPs,hPf,hQs,hQf,?_,?_,?_,?_,?_⟩
    · rw [hPe]
      rintro _ ⟨n,_,_,hn⟩
      exact hp ⟨n,hn⟩
    · rw [hQe]
      rintro _ ⟨n,_,_,hn⟩
      exact hp ⟨n,hn⟩
    · rw [hPe,hQe]
      apply disjoint_left.mpr
      rintro e ⟨n,_,hn,he⟩ ⟨m,hm,_,hme⟩
      have heq := (row_graphPath_edge_injective p (he.trans hme.symm))
      subst m
      omega
    · rw [hPv,hQv]
      rintro v ⟨⟨n,_,hn,hne⟩,⟨m,hm,_,hme⟩⟩
      have heq := p.vertex_injective (hne.trans hme.symm)
      subst m
      have hnt : n = t := Fin.ext (by omega)
      exact mem_singleton_iff.mpr (hne.symm.trans ((congrArg p.vertex hnt).trans hPf.symm))
    · rw [hPv,hQv]
      rintro v (⟨n,h₁,h₂,h₃⟩|⟨n,h₁,h₂,h₃⟩)
      · exact ⟨n,h₁,h₂.trans htu.le,h₃⟩
      · exact ⟨n,hst.le.trans h₁,h₂,h₃⟩
  obtain ⟨P,Q,hP,hQ,hPz,hPa,hQa,hQb,hPe,hQe,hPQe,hPQv,hPQu⟩ := piece z a b h₀ hab
  obtain ⟨R,S,hR,hS,hRc,hRd,hSd,hSl,hRe,hSe,hRSe,hRSv,hRSu⟩ := piece c d l hcd hd
  refine ⟨⟨?_,?_⟩⟩
  · refine ⟨P,Q,hP,hQ,hPa.trans hQa.symm,hPe,hQe,hPQe,hPQv,?_,?_,?_,?_⟩
    · simpa only [if_true,hPz] using (cI z).mpr (Or.inl rfl)
    · rw [hPa]; exact (cJ a).mpr (Or.inl rfl)
    · simpa only [if_true,hQb] using (cK b).mpr (Or.inl rfl)
    · intro v hv hnot
      obtain ⟨n,hn₀,hn₁,rfl⟩ := hPQu v hv
      have hnz : n ≠ z := by rintro rfl; exact hnot (Or.inl hPz.symm)
      have hna : n ≠ a := by rintro rfl; exact hnot (Or.inr (Or.inl hPa.symm))
      have hnb : n ≠ b := by rintro rfl; exact hnot (Or.inr (Or.inr hQb.symm))
      have hnl : n ≠ l := fun h => by rw [h] at hn₁; change p.length ≤ b.val at hn₁; omega
      have hnd : n ≠ d := fun h => by rw [h] at hn₁; omega
      have hnc : n ≠ c := fun h => by rw [h] at hn₁; omega
      refine ⟨(vertexProps n).1,fun h => ((cI n).mp h).elim hnz hnl,
        fun h => ((cJ n).mp h).elim hna hnd,fun h => ((cK n).mp h).elim hnb hnc,
        (vertexProps n).2,?_⟩
      intro h
      have hh := ((hOrd n).mp h).1
      exact hnb (Fin.ext (by omega))
  · refine ⟨R,S,hR,hS,hRd.trans hSd.symm,hRe,hSe,hRSe,hRSv,?_,?_,?_,?_⟩
    · simpa only [Bool.false_eq_true,if_false,hRc] using (cK c).mpr (Or.inr rfl)
    · rw [hRd]; exact (cJ d).mpr (Or.inr rfl)
    · simpa only [Bool.false_eq_true,if_false,hSl] using (cI l).mpr (Or.inr rfl)
    · intro v hv hnot
      obtain ⟨n,hn₀,hn₁,rfl⟩ := hRSu v hv
      have hnc : n ≠ c := by rintro rfl; exact hnot (Or.inl hRc.symm)
      have hnd : n ≠ d := by rintro rfl; exact hnot (Or.inr (Or.inl hRd.symm))
      have hnl : n ≠ l := by rintro rfl; exact hnot (Or.inr (Or.inr hSl.symm))
      have hnz : n ≠ z := fun h => by rw [h] at hn₀; change c.val ≤ 0 at hn₀; omega
      have hna : n ≠ a := fun h => by rw [h] at hn₀; omega
      have hnb : n ≠ b := fun h => by rw [h] at hn₀; omega
      refine ⟨(vertexProps n).1,fun h => ((cI n).mp h).elim hnz hnl,
        fun h => ((cJ n).mp h).elim hna hnd,fun h => ((cK n).mp h).elim hnb hnc,
        (vertexProps n).2,?_⟩
      intro h
      have hh := ((hOrd n).mp h).2
      exact hnc (Fin.ext (by omega))

#print axioms DryWell.horizontal_row_halves
end Q23.Repair
