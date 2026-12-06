import RepairCombingCutRadialParityTransfer

open Set SimpleGraph Schoenflies
namespace Q23.Repair

local notation "GeoPlane" => Schoenflies.Plane

private theorem frontier_mem_cover_iff {x : GeoPlane} {l : List Piece} :
    x ∈ cover l ↔ ∃ p ∈ l, x ∈ p.seg := by
  simp [cover,Set.mem_iUnion]

private theorem frontier_cover_mono {A B : List Piece} (h : A ⊆ B) :
    cover A ⊆ cover B := by
  intro z hz
  obtain ⟨P,hP,hzP⟩ := frontier_mem_cover_iff.mp hz
  exact mem_cover (h hP) hzP

/-- A transverse window on one atomic edge of the full overlay. The two
real neighboring faces are the complementary components of the negative
and positive sample; vertices and other pieces are out of this window. -/
structure EdgeSideWindow (full : List Piece) (dir : GeoPlane) where
  a : GeoPlane
  b : GeoPlane
  p : GeoPlane
  piece_mem : (a,b) ∈ full
  dir_unit : Schoenflies.Plane.IsDirection dir
  nonlevel : hgt dir a ≠ hgt dir b
  on_edge : p ∈ openSegment ℝ a b
  unique : ∀ P ∈ full, P ≠ (a,b) → p ∉ P.seg
  t₀ : ℝ
  tpos : 0 < t₀
  avoid : ∀ t : ℝ, -t₀ ≤ t → t ≤ t₀ → t ≠ 0 → p + t • dir ∉ cover full

/-- A nonlevel ray through an isolated interior point of an atomic
segment always yields a transverse window. -/
theorem exists_edgeSideWindow
    (full : List Piece) (dir a b p : GeoPlane)
    (hd : Schoenflies.Plane.IsDirection dir)
    (hlev : ∀ q ∈ full, hgt dir q.1 ≠ hgt dir q.2)
    (hn : full.Nodup) (ha : (a,b) ∈ full)
    (hp : p ∈ openSegment ℝ a b)
    (hu : ∀ q ∈ full, q ≠ (a,b) → p ∉ q.seg) :
    ∃ W : EdgeSideWindow full dir, W.a = a ∧ W.b = b ∧ W.p = p := by
  obtain ⟨l₁,l₂,hEq⟩ := List.append_of_mem ha
  have hn' := List.nodup_append.mp (hEq ▸ hn)
  have h₁ : (a,b) ∉ l₁ := fun h => hn'.2.2 _ h _ (by simp) rfl
  have h₂ : (a,b) ∉ l₂ := (List.nodup_cons.mp hn'.2.1).1
  have ha₁ : p ∉ cover l₁ := by
    intro h
    obtain ⟨q,hq,hx⟩ := frontier_mem_cover_iff.mp h
    exact hu q (hEq.symm ▸ List.mem_append_left _ hq) (fun h => h₁ (h ▸ hq)) hx
  have ha₂ : p ∉ cover l₂ := by
    intro h
    obtain ⟨q,hq,hx⟩ := frontier_mem_cover_iff.mp h
    exact hu q (hEq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq)) (fun h => h₂ (h ▸ hq)) hx
  obtain ⟨δ,hδ,hflip⟩ := parity_flip hd (hEq ▸ hlev) hp ha₁ ha₂
  refine ⟨⟨a,b,p,ha,hd,hlev _ ha,hp,hu,δ/2,half_pos hδ,?_⟩,rfl,rfl,rfl⟩
  intro t ht₁ ht₂ ht
  rw [hEq]
  by_cases h : 0 < t
  · exact (hflip t h (by linarith)).2.1
  · have ht' : 0 < -t := by rcases lt_or_gt_of_ne ht with hh|hh <;> linarith
    have eq : p+t • dir = p-(-t) • dir := by rw [neg_smul,sub_neg_eq_add]
    rw [eq]
    exact (hflip (-t) ht' (by linarith)).1

namespace EdgeSideWindow
variable {full : List Piece} {dir : GeoPlane} (W : EdgeSideWindow full dir)

def minusFace : Set GeoPlane := connectedComponentIn (cover full)ᶜ (W.p-W.t₀ • dir)
def plusFace : Set GeoPlane := connectedComponentIn (cover full)ᶜ (W.p+W.t₀ • dir)

private theorem minus_sample : W.p-W.t₀ • dir ∈ W.minusFace := by
  apply mem_connectedComponentIn
  change W.p-W.t₀ • dir ∉ cover full
  rw [sub_eq_add_neg,← neg_smul]
  exact W.avoid _ le_rfl (by linarith [W.tpos]) (by linarith [W.tpos])

private theorem plus_sample : W.p+W.t₀ • dir ∈ W.plusFace := by
  apply mem_connectedComponentIn
  exact W.avoid _ (by linarith [W.tpos]) le_rfl (by linarith [W.tpos])

theorem nearby_minus {t : ℝ} (ht : 0 < t) (hT : t ≤ W.t₀) :
    W.p-t • dir ∈ W.minusFace := by
  let ray : ℝ → GeoPlane := fun r => W.p-r • dir
  have hcont : Continuous ray := continuous_const.sub (continuous_id.smul continuous_const)
  let K : Set GeoPlane := ray '' Icc t W.t₀
  have hK : IsPreconnected K := isPreconnected_Icc.image ray hcont.continuousOn
  have hsub : K ⊆ (cover full)ᶜ := by
    rintro y ⟨r,hr,rfl⟩
    have hr0 : 0 < r := ht.trans_le hr.1
    change W.p-r • dir ∉ cover full
    rw [sub_eq_add_neg,← neg_smul]
    exact W.avoid _ (by linarith [hr.2]) (by linarith [W.tpos]) (by linarith)
  apply (hK.subset_connectedComponentIn (⟨W.t₀,⟨hT,le_rfl⟩,rfl⟩ : W.p-W.t₀ • dir ∈ K) hsub)
  exact ⟨t,⟨le_rfl,hT⟩,rfl⟩

theorem nearby_plus {t : ℝ} (ht : 0 < t) (hT : t ≤ W.t₀) :
    W.p+t • dir ∈ W.plusFace := by
  let ray : ℝ → GeoPlane := fun r => W.p+r • dir
  have hcont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  let K : Set GeoPlane := ray '' Icc t W.t₀
  have hK : IsPreconnected K := isPreconnected_Icc.image ray hcont.continuousOn
  have hsub : K ⊆ (cover full)ᶜ := by
    rintro y ⟨r,hr,rfl⟩
    have hr0 : 0 < r := ht.trans_le hr.1
    exact W.avoid _ (by linarith [W.tpos]) hr.2 (by linarith)
  apply (hK.subset_connectedComponentIn (⟨W.t₀,⟨hT,le_rfl⟩,rfl⟩ : W.p+W.t₀ • dir ∈ K) hsub)
  exact ⟨t,⟨le_rfl,hT⟩,rfl⟩

/-- Every sub-frontier of the overlay has the correct transition across
one true dual edge: if the crossed piece was kept, it contributes
exactly one; if not, its two full faces become connected locally.
The face samples need not be near the edge. -/
theorem frontier_step {L : List Piece} (hL : L ⊆ full) (hnodup : L.Nodup)
    {z w : GeoPlane} (hz : z ∈ W.minusFace) (hw : w ∈ W.plusFace) :
    FrontierDualStep dir L z w (decide ((W.a,W.b) ∈ L)) := by
  classical
  have hcom : (cover full)ᶜ ⊆ (cover L)ᶜ := compl_subset_compl.mpr (frontier_cover_mono hL)
  have hLeft : W.minusFace ⊆ (cover L)ᶜ :=
    (connectedComponentIn_subset _ _).trans hcom
  have hRight : W.plusFace ⊆ (cover L)ᶜ :=
    (connectedComponentIn_subset _ _).trans hcom
  by_cases hp : (W.a,W.b) ∈ L
  · rw [decide_eq_true hp]
    obtain ⟨l₁,l₂,hEq⟩ := List.append_of_mem hp
    have hP₁ : (W.a,W.b) ∉ l₁ := by
      have hn := hEq ▸ hnodup
      exact fun hp₁ => (List.nodup_append.mp hn).2.2 _ hp₁ _ (by simp) rfl
    have hP₂ : (W.a,W.b) ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp (hEq ▸ hnodup)).2.1).1
    have ex₁ : W.p ∉ cover l₁ := by
      intro hh
      obtain ⟨p,hp,hp'⟩ := frontier_mem_cover_iff.mp hh
      have hf := hL (hEq.symm ▸ List.mem_append_left _ hp)
      exact W.unique p hf (fun h => hP₁ (h ▸ hp)) hp'
    have ex₂ : W.p ∉ cover l₂ := by
      intro hh
      obtain ⟨p,hp,hp'⟩ := frontier_mem_cover_iff.mp hh
      have hf := hL (hEq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      exact W.unique p hf (fun h => hP₂ (h ▸ hp)) hp'
    refine FrontierDualStep.crossing l₁ l₂ W.a W.b W.p hEq W.on_edge ex₁ ex₂ ?_
    intro ε hε
    let t := min ε W.t₀ / 2
    have ht : 0 < t := half_pos (lt_min hε W.tpos)
    have htε : t < ε := by have := min_le_left ε W.t₀; dsimp [t]; linarith
    have ht₀ : t ≤ W.t₀ := by have := min_le_right ε W.t₀; dsimp [t]; linarith [W.tpos]
    exact ⟨t,ht,htε,W.minusFace,W.plusFace,isPreconnected_connectedComponentIn,
      isPreconnected_connectedComponentIn,hLeft,hRight,hz,W.nearby_minus ht ht₀,hw,W.nearby_plus ht ht₀⟩
  · rw [decide_eq_false hp]
    let ray : ℝ → GeoPlane := fun r => W.p+r • dir
    have hcont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
    let K : Set GeoPlane := ray '' Icc (-W.t₀) W.t₀
    have hK : IsPreconnected K := isPreconnected_Icc.image ray hcont.continuousOn
    have hsub : K ⊆ (cover L)ᶜ := by
      rintro y ⟨r,hr,rfl⟩
      by_cases he : r = 0
      · subst r
        change W.p + (0:ℝ) • dir ∉ cover L
        rw [zero_smul,add_zero]
        intro hh
        obtain ⟨p,hp',hz'⟩ := frontier_mem_cover_iff.mp hh
        exact W.unique p (hL hp') (fun h => hp (h ▸ hp')) hz'
      · exact hcom (W.avoid _ hr.1 hr.2 he)
    have hM : W.p-W.t₀ • dir ∈ K := by
      refine ⟨-W.t₀,⟨le_rfl,by linarith [W.tpos]⟩,?_⟩
      simp [ray,sub_eq_add_neg]
    have hP : W.p+W.t₀ • dir ∈ K := ⟨W.t₀,⟨by linarith [W.tpos],le_rfl⟩,rfl⟩
    have hSK : IsPreconnected (W.minusFace ∪ K) :=
      IsPreconnected.union _ W.minus_sample hM isPreconnected_connectedComponentIn hK
    have hSKT : IsPreconnected ((W.minusFace ∪ K) ∪ W.plusFace) :=
      IsPreconnected.union _ (Or.inr hP) W.plus_sample hSK isPreconnected_connectedComponentIn
    exact FrontierDualStep.same _ hSKT (union_subset (union_subset hLeft hsub) hRight)
      (Or.inl (Or.inl hz)) (Or.inr hw)

end EdgeSideWindow
end Q23.Repair
#print axioms Q23.Repair.EdgeSideWindow.frontier_step
