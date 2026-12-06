import RepairCombedProtectedGraphEncoding
import RepairUniformSupplyDrawing

open Set
namespace Q23.Repair
namespace ProtectedBuild
noncomputable section
variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
variable (C : CombedBandChoice ω A n v P e)
local notation "K" => G ω A n P e

theorem step_in_walk (k : Fin P.1) : protectedWalkBond P k ∈ walkEdges P.2 :=
  Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩

private theorem latticePoint_inj : Function.Injective latticePoint := by
  intro u w h
  have h1 : (u.1 : ℝ) = (w.1 : ℝ) := congrArg Prod.fst h
  have h2 : (u.2 : ℝ) = (w.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

private theorem adj_ne {u w : Vertex} (h : latticeAdj u w) : latticePoint u ≠ latticePoint w := by
  intro H
  have eq := latticePoint_inj H
  simp [latticeAdj,eq] at h

def midPoint (k : ExteriorWalkStep A n P e) : Plane :=
  midpoint ℝ (latticePoint (P.2.vertices k.val.castSucc)) (latticePoint (P.2.vertices k.val.succ))

theorem mid_open (k : ExteriorWalkStep A n P e) :
    midPoint k ∈ openSegment ℝ (latticePoint (P.2.vertices k.val.castSucc))
      (latticePoint (P.2.vertices k.val.succ)) :=
  midpoint_mem_openSegment _ _

theorem mid_not_vertex (k : ExteriorWalkStep A n P e) (w : Vertex) : midPoint k ≠ latticePoint w := by
  intro he
  have hp := openSegment_subset_segment ℝ _ _ (mid_open k)
  rw [he] at hp
  obtain (H|H) := lattice_vertex_on_segment_endpoint w _ _ (P.2.adjacent k.val) hp
  · exact adj_ne (P.2.adjacent k.val) (left_mem_openSegment_iff.mp ((he.trans (congrArg latticePoint H)) ▸ mid_open k))
  · exact adj_ne (P.2.adjacent k.val) (right_mem_openSegment_iff.mp ((he.trans (congrArg latticePoint H)) ▸ mid_open k))

theorem midPoint_injective : Function.Injective (midPoint (A := A) (n := n) (P := P) (e := e)) := by
  intro k j hh
  by_contra he
  have ne : protectedWalkBond P k.val ≠ protectedWalkBond P j.val :=
    fun eq => he (Subtype.ext (foundationP1_walkStepEdge_injective P.2 eq))
  have p := openSegment_subset_segment ℝ _ _ (mid_open j)
  rw [← hh] at p
  have H := (uniformSupply_lattice_segments_meet_at_ends (P.2.adjacent k.val)
    (P.2.adjacent j.val) ne (openSegment_subset_segment ℝ _ _ (mid_open k)) p).1
  exact H.elim (mid_not_vertex k _) (mid_not_vertex k _)

theorem exterior_bond_avoids_closed (k : ExteriorWalkStep A n P e) :
    Disjoint (segment ℝ (latticePoint (P.2.vertices k.val.castSucc))
      (latticePoint (P.2.vertices k.val.succ))) C.B.annulus.closedRegion := by
  have na : ¬(P.2.vertices k.val.castSucc ∈ protectedBox A n e ∧
      P.2.vertices k.val.succ ∈ protectedBox A n e) := by
    intro H
    apply k.property
    intro x hx
    change x ∈ s(P.2.vertices k.val.castSucc,P.2.vertices k.val.succ) at hx
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact H.1
    · exact H.2
  have S : C.B.annulus.closedRegion ⊆ geometricBox (latticePoint (edgeAnchor e)) ((repairRadius A n : ℝ)-1) :=
    fun _ h => C.outerBox h.1
  by_cases h : P.2.vertices k.val.castSucc ∈ protectedBox A n e
  · have h' := P.2.adjacent k.val
    have hs : latticeAdj (P.2.vertices k.val.succ) (P.2.vertices k.val.castSucc) := by
      simpa only [latticeAdj, ← neg_sub (P.2.vertices k.val.castSucc).1 (P.2.vertices k.val.succ).1,
        ← neg_sub (P.2.vertices k.val.castSucc).2 (P.2.vertices k.val.succ).2, Int.natAbs_neg] using h'
    rw [segment_symm]
    exact (combed_outside_step_avoids_support hs (fun H => na ⟨h,H⟩)).mono_right S
  · exact (combed_outside_step_avoids_support (P.2.adjacent k.val) h).mono_right S

private theorem exterior_pts (k : ExteriorWalkStep A n P e) :
    latticePoint (P.2.vertices k.val.castSucc) ∉ C.B.annulus.closedRegion ∧
    midPoint k ∉ C.B.annulus.closedRegion ∧
    latticePoint (P.2.vertices k.val.succ) ∉ C.B.annulus.closedRegion := by
  have H := Set.disjoint_left.mp (exterior_bond_avoids_closed C k)
  exact ⟨H (left_mem_segment _ _ _),
    H (openSegment_subset_segment ℝ _ _ (mid_open k)),
    H (right_mem_segment _ _ _)⟩

private def normalPoint : VL A n P e → Plane
  | .inl x => latticePoint x.val
  | .inr (.inl k) => midPoint k
  | .inr (.inr _) => (0,0)

private theorem exists_ghost_position :
    ∃ x : Plane, x ∉ Set.range (normalPoint (A := A) (n := n) (P := P) (e := e)) ∧
      x ∉ C.B.annulus.closedRegion := by
  haveI : Finite (VL A n P e) :=
    Finite.of_injective (vFin (A := A) (n := n) (P := P) (e := e)) vFin.injective
  let I : Set ℝ := range (fun y : VL A n P e => (normalPoint y).1)
  have f : I.Finite := Set.finite_range _
  let R : ℝ := (edgeAnchor e).1 + (repairRadius A n : ℝ)
  obtain ⟨B,hB⟩ := f.bddAbove
  let a := max R B + 1
  have ha₀ : R < a := by
    dsimp [a]; linarith [le_max_left R B]
  have ha₁ : a ∉ I := by
    intro h
    have H := hB h
    dsimp [a] at H
    linarith [le_max_right R B]
  refine ⟨(a,0),?_,?_⟩
  · rintro ⟨y,hy⟩
    exact ha₁ ⟨y,congrArg Prod.fst hy⟩
  · intro h
    have HH := C.outerBox h.1
    change |a-(edgeAnchor e).1| ≤ (repairRadius A n : ℝ)-1 ∧ _ at HH
    have hu := (abs_le.mp HH.1).2
    have hL : R < a := ha₀
    change (edgeAnchor e).1 + (repairRadius A n : ℝ) < a at hL
    linarith

def ghostPosition : Plane := (exists_ghost_position C).choose

theorem ghost_outside : ghostPosition C ∉ C.B.annulus.closedRegion :=
  (exists_ghost_position C).choose_spec.2

def realizeL : VL A n P e → Plane
  | .inl x => latticePoint x.val
  | .inr (.inl k) => midPoint k
  | .inr (.inr _) => ghostPosition C

def realizeG (x : (K).Vertex) : Plane := realizeL C (Vdecode x)

@[simp] theorem realize_gV (x : VL A n P e) :
    realizeG C (gV x) = realizeL C x := by simp [realizeG]

theorem realizeG_injective : Function.Injective (realizeG C) := by
  intro x y he
  obtain ⟨u,rfl⟩ := vcases x
  obtain ⟨w,rfl⟩ := vcases y
  apply congrArg gV
  simp only [realize_gV] at he
  have hn := (exists_ghost_position C).choose_spec.1
  rcases u with u|⟨u|u⟩ <;> rcases w with w|⟨w|w⟩
  · exact congrArg Sum.inl (Subtype.ext (latticePoint_inj he))
  · exact (mid_not_vertex w _ he.symm).elim
  · exact (hn ⟨.inl u,he⟩).elim
  · exact (mid_not_vertex u _ he).elim
  · exact congrArg (fun k => Sum.inr (Sum.inl k)) (midPoint_injective he)
  · exact (hn ⟨mV u,he⟩).elim
  · exact (hn ⟨.inl w,he.symm⟩).elim
  · exact (hn ⟨mV w,he.symm⟩).elim
  · cases u; cases w; rfl

theorem all_nonordinary_closed_outside (f : (K).Edge) (hf : f ∉ (plainE : Set (K).Edge)) :
    realizeG C ((K).src f) ∉ C.B.annulus.closedRegion ∧
    realizeG C ((K).dst f) ∉ C.B.annulus.closedRegion := by
  obtain ⟨y,rfl⟩ := ecases f
  rcases y with w|⟨⟨k,b⟩|b⟩
  · exact (hf ⟨w,rfl⟩).elim
  · have H := exterior_pts C k
    cases b
    · simpa [sL,dL,realizeL,mV,pV] using And.intro H.1 H.2.1
    · simpa [sL,dL,realizeL,mV,pV] using And.intro H.2.1 H.2.2
  · cases b
    · simpa [sL,dL,realizeL,zV,pV] using And.intro C.finishOutside (ghost_outside C)
    · simpa [sL,dL,realizeL,zV,pV] using And.intro (ghost_outside C) C.startOutside

theorem terminal_closed_outside (hpos : 0 < P.1) (x : (K).Vertex)
    (hx : x ∈ (enc (ω := ω) (A := A) (n := n) (e := e) hpos).terminals) :
    realizeG C x ∉ C.B.annulus.closedRegion := by
  obtain ⟨y,rfl⟩ := vcases x
  rcases y with w|⟨k|z⟩
  · exact (hx (orig_plain w)).elim
  · simpa [mV,realizeL] using (exterior_pts C k).2.1
  · simpa [zV,realizeL] using ghost_outside C

theorem terminal_owner_closed_outside (hpos : 0 < P.1) (x : (K).Vertex)
    (hx : x ∈ (enc (ω := ω) (A := A) (n := n) (e := e) hpos).terminals) :
    latticePoint ((enc (ω := ω) (A := A) (n := n) (e := e) hpos).point x) ∉ C.B.annulus.closedRegion := by
  obtain ⟨y,rfl⟩ := vcases x
  rcases y with w|⟨k|z⟩
  · exact (hx (orig_plain w)).elim
  · change latticePoint (pointL (Vdecode (ω := ω) (gV (.inr (.inl k))))) ∉ _
    simpa [mV,pointL] using (exterior_pts C k).1
  · change latticePoint (pointL (Vdecode (ω := ω) (gV (.inr (.inr z))))) ∉ _
    simpa [zV,pointL] using C.finishOutside

end
end ProtectedBuild
end Q23.Repair

#print axioms Q23.Repair.ProtectedBuild.realizeG_injective
#print axioms Q23.Repair.ProtectedBuild.all_nonordinary_closed_outside
