import RepairHarrisCommonExitRayBound
import Mathlib.Topology.Order.Compact

open Set Filter
open scoped Topology
namespace Q23.RepairPercolation.Harris
noncomputable section

/-- The final point of a straight step in the closed disc is a true
boundary contact, even if the step grazes the disk from outside. -/
theorem segment_last_circle_contact (n : ℕ) (d : Bool) (a b : Vertex)
    (h : (segment ℝ (exitPoint d a) (exitPoint d b) ∩ commonClosedDisc n).Nonempty)
    (hout : exitPoint d b ∉ commonClosedDisc n) :
    ∃ p ∈ commonBoundary n, p ∈ openSegment ℝ (exitPoint d a) (exitPoint d b) ∧
      segment ℝ p (exitPoint d b) \ {p} ⊆ (commonClosedDisc n)ᶜ := by
  let x := exitPoint d a
  let y := exitPoint d b
  let f : ℝ → ExitPlane := fun t => (1-t) • x + t • y
  let E : ℝ → ℝ := fun t => (f t).1^2 + (f t).2^2
  let R := (exitRadius n)^2
  let K := Icc (0:ℝ) 1 ∩ E ⁻¹' Iic R
  have Ef : Continuous E := by unfold E f; fun_prop
  have Kc : IsCompact K := isCompact_Icc.inter_right (isClosed_Iic.preimage Ef)
  have Kn : K.Nonempty := by
    obtain ⟨p,hp,hd⟩ := h
    rw [segment_eq_image] at hp
    obtain ⟨t,ht,rfl⟩ := hp
    exact ⟨t,ht,hd⟩
  obtain ⟨t,ht,tm⟩ := Kc.exists_isMaxOn Kn continuous_id.continuousOn
  have ht01 : t ∈ Icc (0:ℝ) 1 := ht.1
  have htE : E t ≤ R := ht.2
  have ht₁ : t < 1 := lt_of_le_of_ne ht01.2 (by
    intro e
    apply hout
    rw [e] at htE
    simpa [E,f,y,R,commonClosedDisc] using htE)
  have heq : E t = R := by
    by_contra! h
    have hop : IsOpen (E ⁻¹' Iio R) := isOpen_Iio.preimage Ef
    have hh : E ⁻¹' Iio R ∈ 𝓝 t := hop.mem_nhds (lt_of_le_of_ne htE h)
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
    obtain ⟨u,hu₀,hu₁⟩ := exists_between (lt_min hab.2 ht₁)
    have huK : u ∈ K := ⟨⟨ht01.1.trans hu₀.le,hu₁.le.trans (min_le_right _ _)⟩,
      (show E u < R from hsub ⟨hab.1.trans hu₀,hu₁.trans_le (min_le_left _ _)⟩).le⟩
    have htmax : u ≤ t := tm huK
    exact (not_le_of_gt hu₀) htmax
  have ht₀ : 0 < t := lt_of_le_of_ne ht01.1 (by
    intro e
    apply physical_vertices_off_commonBoundary n d a
    rw [← e] at heq
    simpa [E,f,x,R,commonBoundary] using heq)
  refine ⟨f t,heq,?_,?_⟩
  · rw [openSegment_eq_image]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  · intro p hp
    have hs := hp.1
    rw [segment_eq_image] at hs
    obtain ⟨u,hu,he⟩ := hs
    have hu₀ : 0 < u := lt_of_le_of_ne hu.1 (by
      intro hz
      rw [← hz] at he
      exact hp.2 (by simpa using he.symm))
    let v := t+(1-t)*u
    have hv₀ : t < v := by
      dsimp [v]
      linarith [mul_pos (sub_pos.mpr ht₁) hu₀]
    have hv₁ : v ≤ 1 := by
      dsimp [v]
      linarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht01.2)]
    have hfv : f v = p := by
      rw [← he]
      unfold f v
      module
    exact fun h => (not_le_of_gt hv₀) (tm (show v ∈ K from
      ⟨⟨ht01.1.trans hv₀.le,hv₁⟩,by change E v ≤ R; unfold E; rw [hfv]; exact h⟩))

/-- Select the last lattice segment meeting the common disk, and then
the last point on that very segment. This gives the actual CommonExit
witness, including a whole-segment exterior infinite tail. -/
theorem actual_last_exit_covers_box : LastExitCoversBox := by
  intro m n d ω fit hv
  obtain ⟨v,hv,hi⟩ := hv
  obtain ⟨f,hf,hinj,hop⟩ := rooted_infinite_open_ray ω v hi
  let r := exitRadius n
  have hr : 0 < r := by unfold r exitRadius; positivity
  obtain ⟨N,hN⟩ := injective_lattice_ray_eventually_avoids_disc d f hinj
    (fun k => (hop k).choose) r hr
  let S (k : ℕ) := segment ℝ (exitPoint d (f k)) (exitPoint d (f (k+1)))
  let P (k : ℕ) := (S k ∩ commonClosedDisc n).Nonempty
  have hzero : P 0 := ⟨exitPoint d v, by rw [← hf]; exact left_mem_segment ℝ _ _,(fit d v hv).1⟩
  classical
  let k := Nat.findGreatest P N
  have hk : P k := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hzero
  have after (j : ℕ) (hj : k < j) : S j ⊆ (commonClosedDisc n)ᶜ := by
    by_cases h : j ≤ N
    · exact fun p hp hp' => not_le_of_gt hj (Nat.le_findGreatest h (show P j from ⟨p,hp,hp'⟩))
    · intro p hp hp'
      have hb : r^2 < p.1^2+p.2^2 := hN j (by omega) hp
      exact (not_le_of_gt hb) (show p.1^2+p.2^2 ≤ r^2 from hp')
  have hout : exitPoint d (f (k+1)) ∉ commonClosedDisc n :=
    after (k+1) (by omega) (left_mem_segment ℝ _ _)
  obtain ⟨p,hpb,hpe,hpc⟩ := segment_last_circle_contact n d (f k) (f (k+1)) hk hout
  obtain ⟨s,hs⟩ := boundary_edge_exit_some_arc n d (f k) (f (k+1))
    (hop k).choose p (openSegment_subset_segment ℝ _ _ hpe) hpb
  let g (j : ℕ) := f (k+1+j)
  have hg : Function.Injective g := fun a b eq => Nat.add_left_cancel (hinj eq)
  refine ⟨s,f k,f (k+1),p,hop k,hs,hpe,hpc,g,hg,by simp [g],?_⟩
  intro j
  exact ⟨by simpa only [g,Nat.add_assoc] using hop (k+1+j),
    by simpa only [g,S,Nat.add_assoc] using after (k+1+j) (by omega)⟩

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.segment_last_circle_contact
#print axioms Q23.RepairPercolation.Harris.actual_last_exit_covers_box
