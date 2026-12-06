import RepairHarrisCommonExitPortals

open Set
namespace Q23.RepairPercolation.Harris
noncomputable section

def ExteriorLatticeStep (n : ℕ) (d : Bool) (x y : Vertex) : Prop :=
  latticeAdj x y ∧ segment ℝ (exitPoint d x) (exitPoint d y) ⊆ (commonClosedDisc n)ᶜ

abbrev GeometricExitPrefix (n : ℕ) (d : Bool) (s : Fin 4) (m : ℕ) :=
  SeededExitPrefix (GeometricExitPortal.tip (n := n) (d := d) (s := s)) (ExteriorLatticeStep n d) m

instance (n : ℕ) (d : Bool) (s : Fin 4) (m : ℕ) : Finite (GeometricExitPrefix n d s m) :=
  SeededExitPrefix.finite_level (fun _ _ h => h.1) m

def GeometricExitPrefix.bondAt {n : ℕ} {d : Bool} {s : Fin 4} {m : ℕ}
    (p : GeometricExitPrefix n d s m) (i : Fin m) : Edge :=
  edgeOfAdjacent (p.vertices i.castSucc) (p.vertices i.succ) (p.edge i).1

def GeometricExitPrefix.bonds {n : ℕ} {d : Bool} {s : Fin 4} {m : ℕ}
    (p : GeometricExitPrefix n d s m) : Finset Edge := by
  classical
  exact insert p.seed.bond (Finset.univ.image p.bondAt)

private theorem geometric_prefix_initial_mem {n : ℕ} {d : Bool} {s : Fin 4} {m : ℕ}
    (p : GeometricExitPrefix n d s m) : p.seed.bond ∈ p.bonds := by
  classical
  exact Finset.mem_insert_self _ _

private theorem geometric_prefix_step_mem {n : ℕ} {d : Bool} {s : Fin 4} {m : ℕ}
    (p : GeometricExitPrefix n d s m) (i : Fin m) : p.bondAt i ∈ p.bonds := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

/-- The finite cutoff is a union over true geometric prefixes, each
requiring exactly the finitely many designated coordinates to be open. -/
theorem cutoff_iff_geometric_prefix_open (n : ℕ) (d : Bool) (s : Fin 4)
    (ω : Environment) (m : ℕ) :
    ω ∈ CommonExitCutoff n d s m ↔
      ∃ p : GeometricExitPrefix n d s m, ∀ b ∈ p.bonds, ω b = true := by
  classical
  rw [commonExitCutoff_iff_open_portal_prefix]
  constructor
  · rintro ⟨p⟩
    let w : GeometricExitPrefix n d s m := ⟨p.seed.val,p.vertices,p.start,p.simple,
      fun i => ⟨(p.edge i).1.choose,(p.edge i).2⟩⟩
    refine ⟨w,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      exact p.seed.property
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (p.edge i).1.choose_spec
  · rintro ⟨p,hp⟩
    exact ⟨⟨⟨p.seed,hp _ (geometric_prefix_initial_mem p)⟩,p.vertices,p.start,p.simple,
      fun i => ⟨⟨(p.edge i).1,hp _ (geometric_prefix_step_mem p i)⟩,(p.edge i).2⟩⟩⟩

/-- All four sector complements are lower events in one genuine
finite family of bond coordinates. -/
theorem actual_common_exit_finite_cylinder : CommonExitFiniteCylinder := by
  classical
  intro n d m
  letI FT (s : Fin 4) : Fintype (GeometricExitPrefix n d s m) := Fintype.ofFinite _
  let I : Finset Edge := Finset.univ.biUnion (fun s : Fin 4 =>
    (Finset.univ : Finset (GeometricExitPrefix n d s m)).biUnion GeometricExitPrefix.bonds)
  have hI {s : Fin 4} (p : GeometricExitPrefix n d s m) (b : Edge) (hb : b ∈ p.bonds) :
      b ∈ I := Finset.mem_biUnion.mpr
    ⟨s,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hb⟩⟩
  let B (s : Fin 4) : Set (I → Bool) :=
    {x | ¬ ∃ p : GeometricExitPrefix n d s m, ∀ (b : Edge) (hb : b ∈ p.bonds),
      x ⟨b,hI p b hb⟩ = true}
  refine ⟨I,B,?_,?_⟩
  · intro s x y hxy hy
    change ¬ ∃ p : GeometricExitPrefix n d s m, ∀ (b : Edge) (hb : b ∈ p.bonds),
      x ⟨b,hI p b hb⟩ = true at hy
    intro H
    apply hy
    obtain ⟨p,hp⟩ := H
    refine ⟨p,fun b hb => ?_⟩
    have h := hxy ⟨b,hI p b hb⟩
    rw [hp b hb] at h
    exact le_antisymm (by simp) h
  · intro s
    ext ω
    rw [mem_compl_iff,cutoff_iff_geometric_prefix_open]
    rfl

end
end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.cutoff_iff_geometric_prefix_open
#print axioms Q23.RepairPercolation.Harris.actual_common_exit_finite_cylinder
