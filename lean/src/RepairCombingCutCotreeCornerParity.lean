import RepairCombingCutActualAtomicCotree

open Set Metric SimpleGraph Schoenflies Schoenflies.Plane
namespace Q23.Repair
local notation "GeoPlane" => Schoenflies.Plane

/-- Away from the separator, a genuine boundary corner has the same
ray side as the interior of any incident face. The corner need not be
inside the face or accessible through a given chart. -/
theorem OverlayFace.corner_ray_parity_of_closure
    {full E : List Piece} (hsub : E ⊆ full)
    {u : GeoPlane} (hu : IsDirection u)
    (hlev : ∀ P ∈ E, hgt u P.1 ≠ hgt u P.2)
    (hC : IsClosedChain E)
    (F : OverlayFace full) {x y : GeoPlane}
    (hx : x ∈ closure F.val) (hxo : x ∉ cover E)
    (hy : y ∈ F.val) :
    parity u E x = parity u E y := by
  obtain ⟨ε,hε,hball⟩ := exists_ball_avoiding hxo
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hdist : z ∈ ball x ε := by rw [Metric.mem_ball,_root_.dist_comm]; exact hd
  have eq := parity_eq_of_mem_ball hu hlev hC hdist hball
  have eq₂ := parity_eq_of_isPreconnected hu hlev hC F.isPreconnected_face
    (fun q h hqc => F.subset_clear h (cover_subset_of_piece_subset hsub hqc)) hz hy
  exact eq.symm.trans eq₂

private theorem atom_point_is_end_or_open {P : Piece} {x : GeoPlane} (h : x ∈ P.seg) :
    x = P.1 ∨ x = P.2 ∨ x ∈ openSegment ℝ P.1 P.2 := by
  obtain ⟨t,h0,h1,rfl,_⟩ := exists_param_of_mem_segment h
  rcases eq_or_lt_of_le h0 with h|h
  · exact Or.inl (by rw [← h,AffineMap.lineMap_apply_zero])
  · rcases eq_or_lt_of_le h1 with h'|h'
    · exact Or.inr (Or.inl (by rw [h',AffineMap.lineMap_apply_one]))
    · exact Or.inr (Or.inr (by rw [openSegment_eq_image_lineMap]; exact ⟨t,⟨h,h'⟩,rfl⟩))

/-- An actual primal atom with its two endpoints off a closed separator
stays off it, and therefore preserves the geometric ray side. -/
theorem atomic_endpoints_preserve_ray_parity {full E : List Piece}
    (clean : CleanAtomicOverlay full) (hsub : E ⊆ full)
    {u : GeoPlane} (hu : IsDirection u)
    (hlev : ∀ P ∈ E, hgt u P.1 ≠ hgt u P.2)
    (hC : IsClosedChain E) {P : Piece} (hp : P ∈ full)
    (ha : P.1 ∉ cover E) (hb : P.2 ∉ cover E) :
    parity u E P.1 = parity u E P.2 := by
  have hsafe : P.seg ⊆ (cover E)ᶜ := by
    intro z hz hbad
    obtain ⟨Q,hQ,hzQ⟩ : ∃ Q ∈ E, z ∈ Q.seg := by simpa [cover,Set.mem_iUnion] using hbad
    have he : P ≠ Q := fun h => ha (mem_cover (h.symm ▸ hQ) (left_mem_segment ℝ _ _))
    rcases atom_point_is_end_or_open hz with h|h|h
    · exact ha (h ▸ hbad)
    · exact hb (h ▸ hbad)
    · exact Set.disjoint_left.mp (clean.interiors_avoid P hp Q (hsub hQ) he) h hzQ
  exact parity_eq_of_isPreconnected hu hlev hC ((convex_segment (𝕜 := ℝ) _ _).isPreconnected)
    (fun _ h => hsafe h) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

end Q23.Repair
#print axioms Q23.Repair.OverlayFace.corner_ray_parity_of_closure
#print axioms Q23.Repair.atomic_endpoints_preserve_ray_parity
