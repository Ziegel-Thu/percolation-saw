import RepairCombingCutPhysicalBlockLift

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

theorem LocalDrawing.physical_block_leaf_solver
    {G : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (D r : ℕ) (hr : 4 ≤ r)
    (mark : Q23.Repair.Plane) (off : mark ∉ d.graphImage univ d.localEdges)
    (tight : TightTwoConnectedMarkedAlternative)
    (noNest : ¬ Nonempty (AnnularMarkedNestedFamily d r mark)) :
    RootedScopedBags.LeafSolver G (18*(r+1)+1) D (fun _ => True) := by
  classical
  intro U _ emb H a b touch edges conn rad noCut
  by_cases small : Nat.card U ≤ 2
  · exact ⟨RootedScopedBags.smallScope emb touch (small.trans (by omega))
      (fun _ => True) (fun _ _ => trivial)⟩
  let S := d.fullArcSystem simple full
  let e := Equiv.ofInjective emb emb.injective
  let I := S.induced (range emb)
  letI : Finite (range emb) := Finite.of_equiv U e
  let M := I.finiteModel
  let labels := M.vertexLabel.trans e.symm
  have lbl (x : M.G.Vertex) : emb (labels x) = (M.vertexLabel x).val :=
    congrArg Subtype.val (e.apply_symm_apply (M.vertexLabel x))
  have hAdj (u v : U) : I.support.Adj (e u) (e v) ↔ H.Adj u v := by
    change (S.induced (range emb)).support.Adj _ _ ↔ _
    rw [S.induced_support]
    change S.support.Adj (emb u) (emb v) ↔ _
    rw [show S.support = LocalDrawing.support G from d.fullArcSystem_support simple full,edges]
    constructor
    · rintro ⟨j,hj,_⟩
      exact ⟨j,hj⟩
    · rintro ⟨j,hj⟩
      refine ⟨j,hj,?_⟩
      rintro h
      rcases hj with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact simple.1 j (h1.trans (h.trans h2.symm))
      · exact simple.1 j (h1.trans (h.symm.trans h2.symm))
  let iso : H ≃g I.support := ⟨e,fun {a b} => hAdj a b⟩
  have ic : I.support.Connected := iso.connected_iff.mp conn
  have ino (x : range emb) : (I.support.induce ({x}ᶜ : Set (range emb))).Preconnected := by
    let w := e.symm x
    have ex : e w = x := e.apply_symm_apply x
    have bij : Set.BijOn iso ({w}ᶜ : Set U) ({x}ᶜ : Set (range emb)) := by
      refine ⟨?_,iso.injective.injOn,?_⟩
      · intro u hu he
        exact hu (e.injective ((show e u = x from he).trans ex.symm))
      · intro y hy
        refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
        intro eq
        exact hy ((e.apply_symm_apply y).symm.trans ((congrArg e eq).trans ex))
    let isoDel := iso.induce bij
    exact isoDel.preconnected_iff.mp (noCut w)
  have ithree : 3 ≤ Nat.card (range emb) := by
    rw [← Nat.card_congr e]
    omega
  have hTwo := M.planeGraph_twoConnected (I.twoConnected_of_leaf ithree ic ino)
  have simM : SimpleFiniteGraph M.G := by
    apply M.is_simple
    · intro j h
      have eq := congrArg Subtype.val h
      exact simple.1 j.val eq
    · intro j k h
      apply Subtype.ext
      rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact simple.2 _ _ (Or.inl ⟨congrArg Subtype.val hl,congrArg Subtype.val hr⟩)
      · exact simple.2 _ _ (Or.inr ⟨congrArg Subtype.val hl,congrArg Subtype.val hr⟩)
  have offM : mark ∉ M.localDraw.graphImage univ M.localDraw.localEdges :=
    fun h => off (LocalDrawing.physicalBlock_image_subset M h)
  obtain ⟨K,pK,⟨A⟩⟩ | ⟨nest⟩ := tight M.G M.localDraw simM M.full hTwo r hr mark offM
  · letI := pK
    obtain ⟨J,o,Y,hs,root⟩ := finite_anchored_placed_of_slack A (labels.symm touch)
    letI := o
    have preserve (j : G.Edge) (hj : j ∈ scopeEdges G (range emb)) :
        ∃ f : M.G.Edge,
          (emb (labels (M.G.src f)) = G.src j ∧ emb (labels (M.G.dst f)) = G.dst j) ∨
          (emb (labels (M.G.dst f)) = G.src j ∧ emb (labels (M.G.src f)) = G.dst j) := by
      let f := M.edgeLabel.symm ⟨j,hj⟩
      have eF : M.edgeLabel f = ⟨j,hj⟩ := M.edgeLabel.apply_symm_apply _
      have sF := congrArg Subtype.val (M.source f)
      have tF := congrArg Subtype.val (M.target f)
      rw [eF] at sF tF
      exact ⟨f,Or.inl ⟨(lbl _).trans sF,(lbl _).trans tF⟩⟩
    exact ⟨RootedScopedBags.ofLocalBags emb labels touch Y preserve hs root
      (fun _ => True) (fun _ => trivial)⟩
  · obtain ⟨F⟩ := nest
    exact (noNest ⟨LocalDrawing.physicalBlock_liftMarkedFamily M F⟩).elim
end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.physical_block_leaf_solver
