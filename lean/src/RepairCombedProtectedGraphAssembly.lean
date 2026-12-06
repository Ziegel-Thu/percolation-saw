import RepairCombedProtectedGraphGeometry

open Set
namespace Q23.Repair
namespace ProtectedBuild
noncomputable section
variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
variable (C : CombedBandChoice ω A n v P e)
local notation "K" => G ω A n P e
local notation "T" => ExteriorWalkStep A n P e

theorem repair_length_positive (he : e ∈ defectEdges ω P.2) : 0 < P.1 := by
  have hw := (Finset.mem_filter.mp he).1
  obtain ⟨i,_,_⟩ := Finset.mem_image.mp hw
  exact Nat.zero_lt_of_lt i.isLt

theorem terminals_eq (hpos : 0 < P.1) :
    (enc (ω := ω) (A := A) (n := n) (e := e) hpos).terminals =
      insert (gV zV) (range (fun k : T => gV (mV k))) := by
  ext x
  obtain ⟨y,rfl⟩ := vcases x
  rcases y with w|⟨k|u⟩
  · constructor
    · exact fun h => (h (orig_plain w)).elim
    · intro h
      rcases (Set.mem_insert_iff.mp h) with h|⟨j,h⟩
      · exact (Sum.inl_ne_inr (vFin.injective h)).elim
      · exact (Sum.inr_ne_inl (vFin.injective h)).elim
  · exact ⟨fun _ => Set.mem_insert_of_mem _ ⟨k,rfl⟩,fun _ => orig_mid k⟩
  · cases u
    exact ⟨fun _ => Set.mem_insert _ _,fun _ => orig_ghost⟩

/-- The named encoding, cardinality and physical placement assemble as soon
as the marked original closure is supplied. This stage assumes neither the
protected combing theorem nor contraction. -/
def assemble (hpos : 0 < P.1)
    (initial : ∃ s : GraphCycle K, (∀ k : T, gV (mV k) ∈ s.vertexSet) ∧ gV zV ∈ s.vertexSet) :
    CombedProtectedGraph C := by
  refine {
    G := K
    encoding := enc hpos
    budget := graph_budget
    initial := ?_
    mid := ⟨fun k => gV (mV k),fun i j h => Sum.inl.inj (Sum.inr.inj (vFin.injective h))⟩
    mid_terminal := orig_mid
    mid_ne_ghost := fun k h => Sum.inl_ne_inr (Sum.inr.inj (vFin.injective h))
    terminals_exact := terminals_eq hpos
    mid_label := ?_
    mid_owner_point := ?_
    ordinary := plainE
    ordinary_exact := plain_sym
    ordinary_label := ?_
    ordinary_label_inj := ?_
    ordinary_source := ?_
    all_open_inner := ?_
    paid_source := ?_
    physical_complete := ?_
    realizes := realizeG C
    realizes_injective := realizeG_injective C
    physical_realizes := ?_
    mid_realizes := fun k => realize_gV C (mV k)
    terminal_owner_outside := terminal_owner_closed_outside C hpos
    terminal_outside := terminal_closed_outside C hpos
    nonordinary_outside := ?_ }
  · obtain ⟨s,hm,hg⟩ := initial
    refine ⟨s,?_⟩
    show (enc (ω := ω) (A := A) (n := n) (e := e) hpos).terminals ⊆ _
    rw [terminals_eq]
    rintro _ (he|⟨k,rfl⟩)
    · exact he ▸ hg
    · exact hm k
  · intro k
    change labelL (Edecode (gE (halfL (Vdecode (ω := ω) (gV (mV k))) true))) = _
    simp [halfL,mV,mE,labelL]
  · intro k
    change pointL (Vdecode (ω := ω) (gV (mV k))) = _
    rw [Vdecode_gV]
    rfl
  · rintro f ⟨j,rfl⟩
    exact ⟨j.val,by change labelL (Edecode (gE (pE j))) = _; rw [Edecode_gE]; rfl⟩
  · rintro f ⟨i,rfl⟩ g ⟨j,rfl⟩ h
    change labelL (Edecode (gE (pE i))) = labelL (Edecode (gE (pE j))) at h
    simp only [Edecode_gE,pE,labelL,Option.some.injEq] at h
    exact congrArg (fun x => gE (pE x)) (Subtype.ext h)
  · rintro f ⟨j,rfl⟩ g hg
    change labelL (Edecode (gE (pE j))) = some g at hg
    simp only [Edecode_gE,pE,labelL,Option.some.injEq] at hg
    subst g
    exact ⟨j.property.2,j.property.1⟩
  · intro f hf ho
    let j : ordinary ω A n P e := ⟨f,hf,Or.inr ho⟩
    exact ⟨gE (pE j),⟨j,rfl⟩,by change labelL (Edecode (gE (pE j))) = _; rw [Edecode_gE]; rfl⟩
  · intro f g hg
    obtain ⟨y,rfl⟩ := ecases f
    change labelL (Edecode (gE y)) = _ at hg
    rw [Edecode_gE] at hg
    rcases y with w|⟨⟨k,b⟩|b⟩
    · have he : w.val = g := Option.some.inj hg
      subst g
      exact w.property.2.elim Or.inl (fun h => Or.inr ⟨w.property.1,h⟩)
    · cases b
      · contradiction
      · have he : protectedWalkBond P k.val = g := Option.some.inj hg
        subst g
        exact Or.inl (step_in_walk k.val)
    · cases b <;> contradiction
  · intro w h
    let x : phys A n P e := ⟨w,h⟩
    exact ⟨gV (.inl x),orig_plain x,by
      change pointL (Vdecode (ω := ω) (gV (.inl x))) = _
      rw [Vdecode_gV]
      rfl⟩
  · rintro x ⟨w,rfl⟩
    rw [realize_gV]
    change latticePoint w.val = latticePoint (pointL (Vdecode (ω := ω) (gV (.inl w))))
    rw [Vdecode_gV]
    rfl
  · intro f hf
    have H := all_nonordinary_closed_outside C f hf
    have hs : C.B.annulus.openRegion ⊆ C.B.annulus.closedRegion :=
      fun _ h => ⟨combing_openDisk_subset_closedDisk _ h.1,fun hl => h.2 (combing_openDisk_subset_closedDisk _ hl)⟩
    exact ⟨fun h => H.1 (hs h),fun h => H.2 (hs h)⟩

end
end ProtectedBuild
end Q23.Repair

#print axioms Q23.Repair.ProtectedBuild.assemble
