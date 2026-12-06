import RepairHarrisCommonExitRayBound

open Set
namespace Q23.RepairPercolation.Harris
noncomputable section

def ExteriorOpenStep (n : ℕ) (d : Bool) (ω : Environment) (x y : Vertex) : Prop :=
  openAdj ω x y ∧ segment ℝ (exitPoint d x) (exitPoint d y) ⊆ (commonClosedDisc n)ᶜ

/-- The initial oriented edge is a finite label; its geometric point
is an existential witness and is not sampled as a probability coordinate. -/
@[ext] structure GeometricExitPortal (n : ℕ) (d : Bool) (s : Fin 4) where
  source : Vertex
  tip : Vertex
  adj : latticeAdj source tip
  geometry : ∃ p ∈ exitArc n s, p ∈ openSegment ℝ (exitPoint d source) (exitPoint d tip) ∧
    segment ℝ p (exitPoint d tip) \ {p} ⊆ (commonClosedDisc n)ᶜ

namespace GeometricExitPortal
variable {n : ℕ} {d : Bool} {s : Fin 4}

def bond (p : GeometricExitPortal n d s) : Edge := edgeOfAdjacent p.source p.tip p.adj

private theorem endpoint_mem (p : GeometricExitPortal n d s) :
    p.source ∈ originBoxVertices (n+3) ∧ p.tip ∈ originBoxVertices (n+3) := by
  obtain ⟨x,hx,hs,_⟩ := p.geometry
  have hX : x.1^2+x.2^2 ≤ (exitRadius n)^2 :=
    (show x.1^2+x.2^2 = (exitRadius n)^2 from hx.1).le
  have hr : 0 < exitRadius n := by unfold exitRadius; positivity
  have hbig : exitRadius n+2 < ((n+3 : ℕ) : ℝ) := by simp [exitRadius]; linarith
  have hs' := openSegment_subset_segment ℝ _ _ hs
  have rev : latticeAdj p.tip p.source := by
    have hh := p.adj
    unfold latticeAdj at hh ⊢
    rw [show p.tip.1-p.source.1 = -(p.source.1-p.tip.1) by ring,
      show p.tip.2-p.source.2 = -(p.source.2-p.tip.2) by ring, Int.natAbs_neg,Int.natAbs_neg]
    exact hh
  exact ⟨endpoint_label_in_box_of_near_segment d _ hr (n+3) hbig p.adj hs' hX,
    endpoint_label_in_box_of_near_segment d _ hr (n+3) hbig rev (by rwa [segment_symm]) hX⟩

instance : Finite (GeometricExitPortal n d s) := by
  let f (p : GeometricExitPortal n d s) : (originBoxVertices (n+3)) × (originBoxVertices (n+3)) :=
    (⟨p.source,p.endpoint_mem.1⟩,⟨p.tip,p.endpoint_mem.2⟩)
  apply Finite.of_injective f
  intro p q h
  apply GeometricExitPortal.ext
  · exact congrArg (fun x => x.1.val) h
  · exact congrArg (fun x => x.2.val) h

end GeometricExitPortal

abbrev OpenExitPortal (n : ℕ) (d : Bool) (s : Fin 4) (ω : Environment) :=
  {p : GeometricExitPortal n d s // ω p.bond = true}

theorem commonExit_iff_open_portal_ray (n : ℕ) (d : Bool) (s : Fin 4) (ω : Environment) :
    ω ∈ CommonExit n d s ↔
    ∃ (p : OpenExitPortal n d s ω) (f : ℕ → Vertex), f 0 = p.val.tip ∧ Function.Injective f ∧
      ∀ i, ExteriorOpenStep n d ω (f i) (f (i+1)) := by
  constructor
  · rintro ⟨x,y,p,⟨adj,h⟩,hs,he,hp,f,inj,start,hf⟩
    exact ⟨⟨⟨x,y,adj,⟨p,hs,he,hp⟩⟩,h⟩,f,start,inj,hf⟩
  · rintro ⟨⟨p,ph⟩,f,st,inj,hf⟩
    obtain ⟨q,hq,he,hc⟩ := p.geometry
    exact ⟨p.source,p.tip,q,⟨p.adj,ph⟩,hq,he,hc,f,inj,st,hf⟩

theorem commonExitCutoff_iff_open_portal_prefix (n : ℕ) (d : Bool) (s : Fin 4)
    (ω : Environment) (m : ℕ) :
    ω ∈ CommonExitCutoff n d s m ↔
    Nonempty (SeededExitPrefix (fun p : OpenExitPortal n d s ω => p.val.tip) (ExteriorOpenStep n d ω) m) := by
  constructor
  · rintro ⟨x,y,p,⟨adj,h⟩,hs,he,hp,f,inj,start,hf⟩
    exact ⟨⟨⟨⟨x,y,adj,⟨p,hs,he,hp⟩⟩ ,h⟩,f,start,inj,hf⟩⟩
  · rintro ⟨⟨⟨p,ph⟩,f,st,inj,hf⟩⟩
    obtain ⟨q,hq,he,hc⟩ := p.geometry
    exact ⟨p.source,p.tip,q,⟨p.adj,ph⟩,hq,he,hc,f,inj,st,hf⟩

theorem commonExitCutoff_antitone (n : ℕ) (d : Bool) (s : Fin 4) :
    Antitone (CommonExitCutoff n d s) := by
  intro m M h ω hω
  rw [commonExitCutoff_iff_open_portal_prefix] at hω ⊢
  obtain ⟨w⟩ := hω
  exact ⟨w.restrict h⟩

/-- The cutoff limit retains the same actual oriented exit-edge label,
so it yields a true infinite ray at the same physical portal. -/
theorem commonExit_eq_iInter_cutoff (n : ℕ) (d : Bool) (s : Fin 4) :
    CommonExit n d s = ⋂ m : ℕ, CommonExitCutoff n d s m := by
  ext ω
  rw [commonExit_iff_open_portal_ray,mem_iInter]
  simp_rw [commonExitCutoff_iff_open_portal_prefix]
  constructor
  · rintro ⟨p,f,st,inj,hf⟩ m
    exact ⟨⟨p,fun i => f i.val,st,fun i j h => Fin.ext (inj h),fun i => hf i.val⟩⟩
  · exact SeededExitPrefix.exists_infinite (fun _ _ h => h.1.choose)

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.commonExit_eq_iInter_cutoff
