import RepairPositiveRiverClippedRailed
import RepairPositiveRiverInnerShoulder

open Set
namespace Q23.Repair
set_option maxRecDepth 12000

/-- Select named original rails without changing a single physical path or row. -/
def RailedAnnulus.selectOriginalRails {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {a s k : ℕ} (R : RailedAnnulus A a s) (e : Fin k ↪ Fin s) :
    RailedAnnulus A a k where
  toWeakRailedAnnulus :=
    { circles_at_least_two := R.circles_at_least_two
      circle := R.circle
      outer_boundary := R.outer_boundary
      inner_boundary := R.inner_boundary
      nested := R.nested
      circle_vertices_disjoint := R.circle_vertices_disjoint
      circles_in_annulus := R.circles_in_annulus
      rail := fun j => R.rail (e j)
      rail_nontrivial := fun j => R.rail_nontrivial (e j)
      rail_edges_local := fun j => R.rail_edges_local (e j)
      rail_in_annulus := fun j => R.rail_in_annulus (e j)
      rails_disjoint := fun i j h => R.rails_disjoint (e i) (e j) (e.injective.ne h)
      start_on_outer := fun j => R.start_on_outer (e j)
      finish_on_inner := fun j => R.finish_on_inner (e j)
      circle_rail_connected := fun i j => R.circle_rail_connected i (e j)
      circles_met_in_order := fun j => R.circles_met_in_order (e j) }
  outer_contact_endpoint := fun i j => R.outer_contact_endpoint i (e j)
  inner_contact_endpoint := fun i j => R.inner_contact_endpoint i (e j)

theorem fin_embedding_enlarge_range {r k s : ℕ} (e : Fin r ↪ Fin s)
    (hr : r ≤ k) (hk : k ≤ s) :
    ∃ (E : Fin k ↪ Fin s) (u : Fin r ↪ Fin k), ∀ i, E (u i) = e i := by
  classical
  let B := Finset.univ.image e
  have hb : B.card = r := by simp [B,Finset.card_image_of_injective _ e.injective]
  have hB : B ⊆ (Finset.univ : Finset (Fin s)) := fun _ _ => Finset.mem_univ _
  have hlow : B.card ≤ k := hb ▸ hr
  have hhigh : k ≤ (Finset.univ : Finset (Fin s)).card := by simpa using hk
  obtain ⟨C,hBC,hCU,hC⟩ := Finset.exists_subsuperset_card_eq hB hlow hhigh
  let g : Fin k ≃ {j : Fin s // j ∈ C} :=
    Fintype.equivFinOfCardEq (by simpa using hC) |>.symm
  let E : Fin k ↪ Fin s := g.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let u : Fin r ↪ Fin k := ⟨fun i => g.symm ⟨e i,hBC (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩,by
    intro i j h
    exact e.injective (congrArg Subtype.val (g.symm.injective h))⟩
  refine ⟨E,u,fun i => ?_⟩
  exact congrArg Subtype.val (g.apply_symm_apply _)

theorem WeakRailedAnnulus.row_disk_subset_outer {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : WeakRailedAnnulus A a s) (i : Fin a) :
    (R.circle i).disk.closedDisk ⊆ A.outer.closedDisk := by
  have ha := R.circles_at_least_two
  let j : Fin a := ⟨0,by omega⟩
  rw [← R.outer_boundary j rfl]
  by_cases h : i = j
  · rw [h]
  · exact (R.nested j i (by dsimp [j]; have : i.val ≠ 0 := fun h0 => h (Fin.ext h0); omega)).trans
      (combing_openDisk_subset_closedDisk _)

theorem WeakRailedAnnulus.inner_subset_row_disk {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {a s : ℕ} (R : WeakRailedAnnulus A a s) (i : Fin a) :
    A.inner.closedDisk ⊆ (R.circle i).disk.closedDisk := by
  have ha := R.circles_at_least_two
  let j : Fin a := ⟨a-1,by omega⟩
  rw [← R.inner_boundary j (by dsimp [j]; omega)]
  by_cases h : i = j
  · rw [h]
  · have hh : i.val ≠ a-1 := fun h0 => h (Fin.ext h0)
    have hj : i.val < j.val := by dsimp [j]; have := i.isLt; omega
    exact (R.nested i j hj).trans (combing_openDisk_subset_closedDisk _)

def RailedAnnulus.castRowCount {G : FiniteMultigraph} {A₀ : LocalAnnulusEmbedding G}
    {a₀ b₀ k : ℕ} (Q : RailedAnnulus A₀ a₀ k) (h : a₀ = b₀) :
    RailedAnnulus A₀ b₀ k := h ▸ Q

theorem RailedAnnulus.castRowCount_rail {G : FiniteMultigraph} {A₀ : LocalAnnulusEmbedding G}
    {a₀ b₀ k : ℕ} (Q : RailedAnnulus A₀ a₀ k) (h : a₀ = b₀) (j : Fin k) :
    (Q.castRowCount h).rail j = Q.rail j := by cases h; rfl

/-- Exactly two spare rows relative to the full required rail width, with the
literal clipped paths and the entire selected Menger outlet family intact. -/
theorem PositiveRiverBilateral.inner_shoulder_grid_exists {N a s : ℕ} {G : FiniteMultigraph}
    {A : LocalAnnulusEmbedding G} {R : RailedAnnulus A a s} {S : GraphCycle G}
    {ha : 22*tau N+36 ≤ a}
    {cut : AnnularRiverCut R S (2*tau N+4) (combing_cut_fit N a ha)}
    (B : PositiveRiverBilateral ha cut) (hs : 4*tau N+4 ≤ s) (hr : cut.count ≤ 2*tau N+2) :
    let f := R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha)
    let d : Fin a := ⟨a-4*tau N-6,by omega⟩
    let A' := A.between_cycles (R.circle f) (R.circle d)
      (R.nested f d (by dsimp [f,d,WeakRailedAnnulus.trimInnerIndex]; omega))
      (R.toWeakRailedAnnulus.row_disk_subset_outer f) (R.toWeakRailedAnnulus.inner_subset_row_disk d)
    ∃ (E : Fin (4*tau N+4) ↪ Fin s) (u : Fin cut.count ↪ Fin (4*tau N+4))
      (Q : RailedAnnulus A' (4*tau N+6) (4*tau N+4)),
      (∀ i, E (u i) = B.chosen i) ∧
      (∀ j, ∃ X : PositiveRiverClippedRail R (E j) f d, Q.rail j = X.P) := by
  dsimp only
  let f := R.toWeakRailedAnnulus.trimInnerIndex (8*tau N+10) (combing_route_fit N a ha)
  let d : Fin a := ⟨a-4*tau N-6,by omega⟩
  have hfd : f.val < d.val := by dsimp [f,d,WeakRailedAnnulus.trimInnerIndex]; omega
  have hdim : d.val-f.val+1 = 4*tau N+6 := by
    dsimp [f,d,WeakRailedAnnulus.trimInnerIndex]; omega
  obtain ⟨E,u,hu⟩ := fin_embedding_enlarge_range B.chosen (by omega) hs
  obtain ⟨W,_,hW⟩ := positiveRiver_clipped_railed_exists R f d hfd
    (R.toWeakRailedAnnulus.row_disk_subset_outer f) (R.toWeakRailedAnnulus.inner_subset_row_disk d)
  let Q := (W.selectOriginalRails E).castRowCount hdim
  refine ⟨E,u,Q,hu,?_⟩
  intro j
  obtain ⟨X,hX⟩ := hW (E j)
  exact ⟨X, ((W.selectOriginalRails E).castRowCount_rail hdim j).trans hX⟩

end Q23.Repair
#print axioms Q23.Repair.fin_embedding_enlarge_range

#print axioms Q23.Repair.PositiveRiverBilateral.inner_shoulder_grid_exists
