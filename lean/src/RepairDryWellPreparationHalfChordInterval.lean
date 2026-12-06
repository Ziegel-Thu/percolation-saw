import RepairAdlerEarTopology
import RepairDrawnPathArc

open Set Metric
namespace Q23.Repair

private theorem interval_positive_near_zero {U : Set UnitInterval} (hU : IsOpen U)
    (hz : intervalZero ∈ U) {s : UnitInterval} (hs : 0 < s.val) :
    ∃ a : UnitInterval, a ∈ U ∧ 0 < a.val ∧ a.val < s.val := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU intervalZero hz
  let c : ℝ := min ε s.val / 2
  have hc : 0 < c := half_pos (lt_min hε hs)
  have hcs : c < s.val := by dsimp [c]; have := min_le_right ε s.val; linarith
  have hcε : c < ε := by dsimp [c]; have := min_le_left ε s.val; linarith
  let a : UnitInterval := ⟨c,⟨hc.le,hcs.le.trans s.property.2⟩⟩
  refine ⟨a,hsub ?_,hc,hcs⟩
  change dist c 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_pos hc]
  exact hcε

private theorem interval_less_near_one {U : Set UnitInterval} (hU : IsOpen U)
    (hz : intervalOne ∈ U) {s : UnitInterval} (hs : s.val < 1) :
    ∃ a : UnitInterval, a ∈ U ∧ s.val < a.val ∧ a.val < 1 := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU intervalOne hz
  let c : ℝ := min ε (1-s.val) / 2
  have hc : 0 < c := half_pos (lt_min hε (by linarith))
  have hcs : c < 1-s.val := by dsimp [c]; have := min_le_right ε (1-s.val); linarith
  have hcε : c < ε := by dsimp [c]; have := min_le_left ε (1-s.val); linarith
  let a : UnitInterval := ⟨1-c,⟨by linarith [s.property.1],by linarith⟩⟩
  refine ⟨a,hsub ?_,by dsimp [a]; linarith,by dsimp [a]; linarith⟩
  change dist (1-c) 1 < ε
  rw [Real.dist_eq,show (1-c)-1 = -c by ring, abs_neg,abs_of_pos hc]
  exact hcε

/-- Exact half-chord parameter conclusion. A nonempty compact set strictly
inside a proper simple arc cannot be disconnected if the open arc minus
that set has exactly two components. -/
theorem preimage_eq_closedInterval_of_two_halfChords {u v : Plane} (f : Path u v)
    (hf : Function.Injective f) (B : Set Plane) (hB : IsClosed B)
    (hu : u ∉ B) (hv : v ∉ B) (hin : (range f ∩ B).Nonempty)
    (h2 : ∃ L R : Set Plane, L ≠ R ∧
      components ((range f \ {u,v}) \ B) = {L,R}) :
    ∃ s t : UnitInterval, 0 < s.val ∧ s ≤ t ∧ t.val < 1 ∧
      f ⁻¹' B = Icc s t := by
  let K := f ⁻¹' B
  have hKc : IsCompact K := (hB.preimage f.continuous).isCompact
  have hKn : K.Nonempty := by
    obtain ⟨z,⟨w,hw⟩,hz⟩ := hin
    refine ⟨w,?_⟩
    change f w ∈ B
    rwa [hw]
  obtain ⟨s,hs⟩ := hKc.exists_isLeast hKn
  obtain ⟨t,ht⟩ := hKc.exists_isGreatest hKn
  have h₀ : f intervalZero = u := f.source
  have h₁ : f intervalOne = v := f.target
  have hs₀ : 0 < s.val := by
    refine lt_of_le_of_ne s.property.1 ?_
    intro he
    have hh : s = intervalZero := Subtype.ext he.symm
    exact hu (h₀ ▸ (hh ▸ hs.1))
  have ht₁ : t.val < 1 := by
    refine lt_of_le_of_ne t.property.2 ?_
    intro he
    have hh : t = intervalOne := Subtype.ext he
    exact hv (h₁ ▸ (hh ▸ ht.1))
  have hst := hs.2 ht.1
  refine ⟨s,t,hs₀,hst,ht₁,Subset.antisymm (fun _ hz => ⟨hs.2 hz,ht.2 hz⟩) ?_⟩
  intro w hw
  by_contra hmiss
  let U := f ⁻¹' Bᶜ
  have hU : IsOpen U := hB.isOpen_compl.preimage f.continuous
  obtain ⟨a,ha,ha₀,has⟩ := interval_positive_near_zero hU (fun hh => hu (h₀ ▸ hh)) hs₀
  obtain ⟨b,hb,htb,hb₁⟩ := interval_less_near_one hU (fun hh => hv (h₁ ▸ hh)) ht₁
  let E := (range f \ {u,v}) \ B
  have hsub : E ⊆ range f := fun _ h => h.1.1
  have hE (x : UnitInterval) (hx₀ : 0 < x.val) (hx₁ : x.val < 1) (hx : f x ∉ B) : f x ∈ E := by
    refine ⟨⟨⟨x,rfl⟩,?_⟩,hx⟩
    rintro (he|he)
    · have hh := congrArg Subtype.val (hf ((show f x = u from he).trans h₀.symm))
      change x.val = 0 at hh
      linarith
    · have hh := congrArg Subtype.val (hf ((show f x = v from he).trans h₁.symm))
      change x.val = 1 at hh
      linarith
  have ha' : f a ∈ E := hE a ha₀ (has.trans_le s.property.2) ha
  have hw' : f w ∈ E := hE w (hs₀.trans_le hw.1) ((show w.val ≤ t.val from hw.2).trans_lt ht₁) hmiss
  have hb' : f b ∈ E := hE b (t.property.1.trans_lt htb) hb₁ hb
  have hmissS : f s ∉ E := fun h => h.2 hs.1
  have hmissT : f t ∉ E := fun h => h.2 ht.1
  have hab := adler_arc_component_ne_of_missing_middle f hf hsub a s b
    has.le (hst.trans htb.le) ha' hb' hmissS
  have haw := adler_arc_component_ne_of_missing_middle f hf hsub a s w
    has.le hw.1 ha' hw' hmissS
  have hwb := adler_arc_component_ne_of_missing_middle f hf hsub w t b
    hw.2 htb.le hw' hb' hmissT
  obtain ⟨L,R,_,heq'⟩ := h2
  have hsets {x : Plane} (hx : x ∈ E) :
      connectedComponentIn E x = L ∨ connectedComponentIn E x = R := by
    have hp : connectedComponentIn E x ∈ components E := ⟨x,hx,rfl⟩
    change components E = {L,R} at heq'
    simpa only [heq',mem_insert_iff,mem_singleton_iff] using hp
  rcases hsets ha' with haL|haR
  · rcases hsets hb' with hbL|hbR
    · exact hab (haL.trans hbL.symm)
    · rcases hsets hw' with hwL|hwR
      · exact haw (haL.trans hwL.symm)
      · exact hwb (hwR.trans hbR.symm)
  · rcases hsets hb' with hbL|hbR
    · rcases hsets hw' with hwL|hwR
      · exact hwb (hwL.trans hbL.symm)
      · exact haw (haR.trans hwR.symm)
    · exact hab (haR.trans hbR.symm)

#print axioms preimage_eq_closedInterval_of_two_halfChords
end Q23.Repair
