import RepairHarrisTrifurcationBoundarySpec
import RepairHarrisSquareSupport

open Set
namespace Q23.RepairPercolation.Harris

private theorem deleted_root_branch_not_infinite (ω : Environment) (v : Vertex) :
    ¬ (deletedCluster ω v v).Infinite := by
  intro h
  apply h.not_finite
  apply (Set.finite_singleton v).subset
  intro y hy
  change Relation.ReflTransGen (deletedAdj ω v) v y at hy
  have eq : y = v := by
    induction hy with
    | refl => rfl
    | tail _ step ih => exact (step.2.1 ih).elim
  exact eq

private theorem open_reaches_via_deleted_neighbor {ω : Environment} {v a : Vertex}
    (h : a ∈ openCluster ω v) (hn : a ≠ v) :
    ∃ u, openAdj ω v u ∧ a ∈ deletedCluster ω v u := by
  change Relation.ReflTransGen (openAdj ω) v a at h
  induction h with
  | refl => exact (hn rfl).elim
  | @tail y z hpre hz ih =>
    by_cases hy : y = v
    · subst y
      exact ⟨z,hz,Relation.ReflTransGen.refl⟩
    · obtain ⟨u,hu,hpath⟩ := ih hy
      exact ⟨u,hu,(show Relation.ReflTransGen (deletedAdj ω v) u y from hpath).tail ⟨hz,hy,hn⟩⟩

/-- The first shell contact of a walk preserves its prefix within the actual
one-step larger square. It works also when the starting neighbour already
lies on the shell. -/
private theorem restricted_walk_hits_shell {r : Vertex → Vertex → Prop} {n : ℕ}
    (lattice : ∀ {x y}, r x y → latticeAdj x y)
    (a : TrifurcationBox n) {z : Vertex} (h : Relation.ReflTransGen r a.val z)
    (hz : z ∉ originBoxVertices n) :
    ∃ b : TrifurcationBox n, b ∈ trifurcationShell n ∧
      Relation.ReflTransGen (fun x y : TrifurcationBox n => r x.val y.val) a b := by
  have hpref :
      (∃ hz : z ∈ originBoxVertices (n+1), z ∈ originBoxVertices n ∧
        Relation.ReflTransGen (fun x y : TrifurcationBox n => r x.val y.val) a ⟨z,hz⟩) ∨
      (∃ b : TrifurcationBox n, b ∈ trifurcationShell n ∧
        Relation.ReflTransGen (fun x y : TrifurcationBox n => r x.val y.val) a b) := by
    clear hz
    induction h with
    | refl =>
      by_cases h₀ : a.val ∈ originBoxVertices n
      · exact Or.inl ⟨a.property,h₀,Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩,Relation.ReflTransGen.refl⟩
    | @tail x y hpre step ih =>
      rcases ih with ⟨hxO,hxI,hx⟩|hit
      · have hyO := square_cutoff_neighbor_box n x y hxI (lattice step)
        let yO : TrifurcationBox n := ⟨y,hyO⟩
        have py := hx.tail (b := ⟨x,hxO⟩) (c := yO) step
        by_cases hyI : y ∈ originBoxVertices n
        · exact Or.inl ⟨hyO,hyI,py⟩
        · exact Or.inr ⟨yO,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyI⟩,py⟩
      · exact Or.inr hit
  exact hpref.resolve_left (fun h => hz h.choose_spec.1)

theorem actual_finite_boundary_ports : FiniteBoundaryPorts := by
  classical
  intro n ω v hv hvtri
  let V := TrifurcationBox n
  let v' : V := ⟨v,trifurcation_originBox_subset n hv⟩
  let r := deletedAdj ω v
  let r' : V → V → Prop := fun x y => r x.val y.val
  haveI : Std.Symm r := ⟨fun _ _ h => ⟨openAdj_symmetric ω h.1,h.2.2,h.2.1⟩⟩
  obtain ⟨a, ha, hdis⟩ := hvtri
  have nea (i : Fin 3) : a i ≠ v := by
    intro eq
    exact deleted_root_branch_not_infinite ω v (eq ▸ (ha i).2)
  choose u hu up using (fun i => open_reaches_via_deleted_neighbor (ha i).1 (nea i))
  let u' (i : Fin 3) : V :=
    ⟨u i, square_cutoff_neighbor_box n v (u i) hv (hu i).choose⟩
  have escape (i : Fin 3) :
      ∃ z : Vertex, z ∉ originBoxVertices n ∧ Relation.ReflTransGen r (u i) z := by
    by_contra hnone
    have hinf := (ha i).2
    apply hinf.not_finite
    apply (originBoxVertices n).finite_toSet.subset
    intro x hx
    by_contra hn
    exact hnone ⟨x,hn,(show Relation.ReflTransGen r (u i) (a i) from up i).trans hx⟩
  choose z zOut zr using escape
  choose b bb bp using fun i => restricted_walk_hits_shell (r := r) (n := n)
    (fun {_ _} h => h.1.choose) (u' i) (zr i) (zOut i)
  have liftRel {x y : V} (h : Relation.ReflTransGen r' x y) :
      Relation.ReflTransGen r x.val y.val :=
    Relation.ReflTransGen.lift Subtype.val (fun _ _ h => h) _ _ h
  refine ⟨(fun h => ((Finset.mem_filter.mp h).2) hv),b,fun i => ⟨bb i,?_⟩,?_⟩
  · have hfirst : (trifurcationBoxGraph n ω).Adj v' (u' i) := hu i
    have tailpath : Relation.ReflTransGen (trifurcationBoxGraph n ω).Adj (u' i) (b i) :=
      Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ (bp i)
    exact tailpath.head hfirst
  · intro i j hij h
    apply hdis i j hij
    have h' : Relation.ReflTransGen r' (b i) (b j) := by
      apply Relation.ReflTransGen.mono _ _ _ h
      intro x y hxy
      exact ⟨hxy.1,fun e => hxy.2.1 (Subtype.ext e),fun e => hxy.2.2 (Subtype.ext e)⟩
    exact (symm (up i)).trans ((liftRel (bp i)).trans
      ((liftRel h').trans ((symm (liftRel (bp j))).trans (up j))))

theorem actual_trifurcation_shell_size : TrifurcationShellSize := by
  classical
  intro n
  let T := originBoxVertices (n+1) \ originBoxVertices n
  let f (x : trifurcationShell n) : T := ⟨x.val.val,Finset.mem_sdiff.mpr
    ⟨x.val.property,(Finset.mem_filter.mp x.property).2⟩⟩
  have hc : (trifurcationShell n).card ≤ T.card :=
    Finset.card_le_card_of_injective (f := f) (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) h)))
  apply hc.trans
  have he : T.card + (originBoxVertices n).card = (originBoxVertices (n+1)).card :=
    Finset.card_sdiff_add_card_eq_card (trifurcation_originBox_subset n)
  have hre : (T.card : ℝ) + ((originBoxVertices n).card : ℝ) =
      ((originBoxVertices (n+1)).card : ℝ) := by exact_mod_cast he
  have hr : (T.card : ℝ) ≤ 8*((n : ℝ)+1) := by
    rw [trifurcation_originBox_card,trifurcation_originBox_card] at hre
    push_cast at hre
    nlinarith
  exact_mod_cast hr

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.actual_finite_boundary_ports
#print axioms Q23.RepairPercolation.Harris.actual_trifurcation_shell_size
