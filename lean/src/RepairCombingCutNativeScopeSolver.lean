import RepairCombingCutLocalNativeCapacity
import RepairCombingCutInducedPlaneTwoConn
import RepairCombingCutLiftScopeBags

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local instance (G : FiniteMultigraph) : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))

namespace LocalDrawing
variable {G : FiniteMultigraph} (d : LocalDrawing G)

noncomputable def fullArcSystem (simple : SimpleFiniteGraph G) (full : d.localEdges = univ) :
    ArcGraphSystem G.Vertex G.Edge := by
  let A := d.isDrawing_asPlaneGraph simple
  have link (e : G.Edge) : d.asPlaneGraph.IsLink e (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
    ⟨full.symm ▸ mem_univ _,Or.inl ⟨rfl,rfl⟩⟩
  exact {
    point := d.planeVertex
    injective := d.planeVertex_injective
    src := G.src
    dst := G.dst
    curve := Graph.edgeArc d.asPlaneArc
    arc := fun e => A.edge_isArcBetween (link e)
    only_vertices := fun e v h =>
      (A.vertex_mem_edgeArc (link e) (mem_range_self v) h).imp (fun h => d.planeVertex_injective h) (fun h => d.planeVertex_injective h)
    crossing := by
      intro e f ne x hx hy
      obtain ⟨⟨v,rfl⟩,he,hf⟩ := A.edge_inter (link e).edge_mem (link f).edge_mem ne hx hy
      exact ⟨v,rfl,(he.eq_or_eq_of_isLink (link e)).imp (fun h => d.planeVertex_injective h) (fun h => d.planeVertex_injective h),
        (hf.eq_or_eq_of_isLink (link f)).imp (fun h => d.planeVertex_injective h) (fun h => d.planeVertex_injective h)⟩ }

theorem fullArcSystem_support (simple : SimpleFiniteGraph G) (full : d.localEdges = univ) :
    (d.fullArcSystem simple full).support = LocalDrawing.support G := by
  ext x y
  change (x ≠ y ∧ ∃ e, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)) ↔
    ∃ e, G.Incident e x y ∧ x ≠ y
  constructor
  · rintro ⟨hn,e,he⟩
    exact ⟨e,he,hn⟩
  · rintro ⟨e,he,hn⟩
    exact ⟨hn,e,he⟩

end LocalDrawing

namespace ArcGraphSystem.FiniteModel
variable {V B : Type*} {S : ArcGraphSystem V B} (M : S.FiniteModel)

theorem adjacency_eq_support : M.adjacency = LocalDrawing.support M.G := by
  ext x y
  change (x ≠ y ∧ ∃ e, M.G.Incident e x y) ↔ ∃ e, M.G.Incident e x y ∧ x ≠ y
  constructor
  · rintro ⟨hn,e,he⟩
    exact ⟨e,he,hn⟩
  · rintro ⟨e,he,hn⟩
    exact ⟨hn,e,he⟩

end ArcGraphSystem.FiniteModel

/-- The numeric scoped solver on any actual simple full drawing.
Small scopes have a single bag; in larger scopes deletion-connected
support gives two-connectivity of the actual induced drawing. -/
theorem LocalDrawing.native_scoped_leaf_solver
    {G : FiniteMultigraph} (d : LocalDrawing G) (simple : SimpleFiniteGraph G)
    (full : d.localEdges = univ) (D : ℕ) :
    RootedScopedBags.LeafSolver G (5*(D+1)) D (fun _ => True) := by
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
  let isoM := iso.trans M.supportIso.symm
  let mIso : H ≃g LocalDrawing.support M.G :=
    ⟨labels.symm,by
      intro x y
      change (LocalDrawing.support M.G).Adj (labels.symm x) (labels.symm y) ↔ H.Adj x y
      rw [← M.adjacency_eq_support]
      exact SimpleGraph.Iso.map_adj_iff isoM⟩
  have hz : ∃ q : U, q ≠ a := by
    by_contra! hn
    have one : Subsingleton U := ⟨fun x y => (hn x).trans (hn y).symm⟩
    letI := one
    have hcard : Nat.card U = 1 := Nat.card_of_subsingleton a
    omega
  obtain ⟨q,aq,short⟩ := distinct_caps_without_radius_loss (H := H) a b hz
  have rM (x : M.G.Vertex) : twoRootDistance (LocalDrawing.support M.G) (labels.symm a) (labels.symm q) x ≤ D := by
    obtain ⟨u,rfl⟩ := mIso.surjective x
    exact (hom_twoRootDistance_le_of_connected mIso.toHom conn a q u).trans ((short u).trans (rad u))
  obtain ⟨J,o,Y,root,hs⟩ := M.localDraw.anchored_bags_of_short_two_root_metric simM M.full hTwo
    (labels.symm a) (labels.symm q) (labels.symm touch) (fun eq => aq (labels.symm.injective eq)) D rM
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

end Q23.Repair
#print axioms Q23.Repair.LocalDrawing.native_scoped_leaf_solver
