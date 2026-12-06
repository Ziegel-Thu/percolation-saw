import RepairAnnularPointCharts
import RepairAnnularReflection

open Set
namespace Q23.Repair.AnnularSlit
variable {G : FiniteMultigraph} {n : ℕ} {D : LocalAnnulusEmbedding G}
variable {R : WeakRailedAnnulus D (2*n+2) (2*n+2)} (H : AnnularPointContact R)

private structure PhysicalRowChart (e : Fin (2*n+2) ≃ Fin (2*n+2)) (r : Fin (2*n+2)) where
  C : GraphCycle G
  idx : Fin (2*n+2) → Fin C.length
  hV : C.vertexSet = (R.circle r).cycle.vertexSet
  hE : C.edgeSet = (R.circle r).cycle.edgeSet
  strict : StrictMono idx
  zero : (idx 0).val = 0
  contact : ∀ i, C.vertex (idx i) = (R.rail (e i)).vertex (R.pointPositions (e i) r)

include H in
private theorem exists_physicalRowChart (e : Fin (2*n+2) ≃ Fin (2*n+2))
    (houter : StrictMono (pointChartIndex (R := R) (e 0) 0 ∘ e)) (r : Fin (2*n+2)) :
    Nonempty (PhysicalRowChart (R := R) e r) := by
  let C := pointChart (R := R) (e 0) r
  let f := pointChartIndex (R := R) (e 0) r ∘ e
  letI : NeZero C.length := ⟨by have := C.length_ge_two; omega⟩
  letI : NeZero (R.circle r).cycle.length := ⟨by have := (R.circle r).cycle.length_ge_two; omega⟩
  have hV : C.vertexSet = (R.circle r).cycle.vertexSet := rotateCircle_vertexSet _ _
  have hE : C.edgeSet = (R.circle r).cycle.edgeSet := rotateCircle_edgeSet _ _
  have h0 : f 0 = 0 := pointChart_index_zero _ _
  have hc : ∀ i, C.vertex (f i) = (R.rail (e i)).vertex (R.pointPositions (e i) r) :=
    fun i => pointChart_index_spec _ _ _
  rcases actual_point_chart_order H e houter r with hm | ha
  · exact ⟨⟨C,f,hV,hE,hm,congrArg Fin.val h0,hc⟩⟩
  · let g := reflectCol ∘ f
    have g0 : g 0 = 0 := by change reflectCol (f 0) = 0; rw [h0,reflectCol_zero]
    have hf : Function.Injective f := (pointChart_index_inj (e 0) r).comp e.injective
    have pos (i : Fin (2*n+1)) : 0 < (f i.succ).val := by
      apply Fin.pos_iff_ne_zero.mpr
      exact fun h => Fin.succ_ne_zero _ (hf (h.trans h0.symm))
    have hg : StrictMono g := by
      intro i j hij
      refine Fin.cases ?_ (fun i' => ?_) i hij
      · intro hij
        refine Fin.cases ?_ (fun j' => ?_) j hij
        · exact fun h => (lt_irrefl _ h).elim
        · intro _
          change g 0 < reflectCol (f j'.succ)
          rw [g0]
          exact reflectCol_positive _ (pos j')
      · intro hij
        refine Fin.cases ?_ (fun j' => ?_) j hij
        · exact fun h => (Fin.not_lt_zero _ h).elim
        · intro h
          exact reflectCol_antitone_positive (pos j') (ha (Fin.succ_lt_succ_iff.mp h))
    refine ⟨⟨reverseCircle C,g,(reverseCircle_vertexSet C).trans hV,
      (reverseCircle_edgeSet C).trans hE,hg,congrArg Fin.val g0,?_⟩⟩
    intro i
    change C.vertex (reflectCol (reflectCol (f i))) = _
    rw [reflectCol_involutive,hc]

/-- Construct the coherent point grid from the actual drawing: the
enumerations may change, but all original rows, rails, edges and
contact vertices are literally preserved. -/
theorem actual_point_contact_coherent_grid :
    ∃ (e : Fin (2*n+2) ≃ Fin (2*n+2)) (A : AnnularPointGrid G n),
      Nonempty (AnnularGridCoordinates A) ∧
      (∀ r, (A.row r).vertexSet = (R.circle r).cycle.vertexSet) ∧
      (∀ r, (A.row r).edgeSet = (R.circle r).cycle.edgeSet) ∧
      (∀ t, A.rail t = R.rail (e t)) ∧
      (∀ r t, A.point r t = (R.rail (e t)).vertex (R.pointPositions (e t) r)) ∧
      A.edgeSupport = (H.toPointGrid).edgeSupport := by
  obtain ⟨e,he⟩ := exists_outer_sorted_rails (R := R)
  let F (r : Fin (2*n+2)) := Classical.choice (exists_physicalRowChart H e he r)
  let A : AnnularPointGrid G n :=
    { row := fun r => (F r).C
      rail := fun t => R.rail (e t)
      contact := fun r t => R.pointPositions (e t) r
      contact_exact := by
        intro r t
        rw [(F r).hV]
        exact (H.toPointGrid).contact_exact r (e t)
      contact_order := fun r s t h => R.pointPositions_order r s (e t) h
      rows_disjoint := by
        intro r s h
        rw [(F r).hV,(F s).hV]
        exact R.circle_vertices_disjoint r s h
      rails_disjoint := fun t u h => R.rails_disjoint (e t) (e u) (e.injective.ne h) }
  have hSupp : A.edgeSupport = (H.toPointGrid).edgeSupport := by
    unfold AnnularPointGrid.edgeSupport
    congr 1
    · exact Set.iUnion_congr (fun r => (F r).hE)
    · ext edge
      constructor
      · intro h
        obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨e t,ht⟩
      · intro h
        obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
        change edge ∈ (R.rail t).edgeSet at ht
        exact Set.mem_iUnion.mpr ⟨e.symm t,by simpa [A] using ht⟩
  refine ⟨e,A,⟨⟨(fun r => (F r).idx),(fun r => (F r).contact),(fun r => (F r).zero),
    (fun r => (F r).strict),?_,?_⟩⟩,(fun r => (F r).hV),(fun r => (F r).hE),
    (fun t => rfl),(fun r t => rfl),hSupp⟩
  · intro t
    exact AnnularPointContact.outer_position R H (e t)
  · intro t
    exact AnnularPointContact.inner_position R H (e t)

#print axioms actual_point_contact_coherent_grid
end Q23.Repair.AnnularSlit
