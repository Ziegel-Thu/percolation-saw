import RepairCombingCutNativeProjectedBandBags
import RepairCombingCutGlueAt

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

/-- Choose the actual cotree root at a face containing the requested
anchor. Its owner then appears in the initial bag without increasing
the capacity or adding an articulation vertex to every bag. -/
theorem NativeAtomicFaces.triangular_native_projected_anchored_bags
    {G K : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → Schoenflies.Plane}
    [Finite G.Edge] (A : NativeAtomicFaces d a)
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (simple : SimpleFiniteGraph G)
    (H : SimpleGraph G.Vertex) (hc : H.Connected)
    (covered : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (incident : ∀ v, ∃ e, G.IncidentAt e v)
    (cap1 cap2 : G.Vertex) (hab : cap1 ≠ cap2) (D L : ℕ)
    (hRadius : ∀ v, twoRootDistance H cap1 cap2 v ≤ D)
    (seam : Finset G.Vertex) (hS : seam.card ≤ L)
    (hDown : ∀ ⦃v w⦄, w ∈ seam → v ∈ twoRootChain hc cap1 cap2 w → v ∈ seam)
    (corner : OverlayFace A.routes.full → Fin 3 → G.Vertex)
    (cornerExact : ∀ f v, (∃ i : Fin 3, corner f i = v) ↔ d.planeVertex v ∈ closure f.val)
    (P : StarBagProjection K G) (D' L' cap : ℕ) (capacity : 5*D'+L' ≤ cap)
    (shortChain : ∀ v, (P.project (twoRootChain hc cap1 cap2 v)).card ≤ D')
    (shortSeam : (P.project seam).card ≤ L') (anchor : G.Vertex) :
    ∃ (F : Type) (ord : PartialOrder F) (X : @PlacedBandBags K univ cap F ord),
      (∀ o, P.owner anchor = some o → o ∈ X.bag X.root.root) ∧
      (∀ j, P.project seam ⊆ X.bag j) ∧ (∀ v, {j | v ∈ X.bag j}.Nonempty) := by
  classical
  obtain ⟨e,he⟩ := incident anchor
  let f := A.left e
  have point_in : d.planeVertex anchor ∈ closure f.val := by
    rw [(A.actual f).2]
    exact frontier_subset_closure ((A.incident e anchor he).1)
  obtain ⟨i,hi⟩ := (cornerExact f anchor).2 point_in
  obtain ⟨F,ord,T,hT,hSeam,hRoot,hF⟩ := A.triangular_native_two_cap_forest_template_at drawn simple
    H hc covered incident cap1 cap2 hab D L hRadius seam hS hDown corner cornerExact f
  letI := ord
  letI := hF
  letI : Fintype F := Fintype.ofFinite F
  let Y := P.projectTwoForestBags T D' L' cap capacity
    (by simpa only [hT] using shortChain) (by simpa only [hSeam] using shortSeam)
  let offset := (Finset.univ.sup T.depth) + 1
  let X : PlacedBandBags K univ cap F :=
    ⟨⟨T.root,T.root_le⟩,offset,Y.depth,Y.depth_strict,
      (fun j => Nat.lt_succ_of_le (Finset.le_sup (f := T.depth) (Finset.mem_univ j))),
      Y.ancestors,Y.bags,Y.capacity,(fun v _ => Y.vertex_support v),
      (fun e _ => Y.edge_support e)⟩
  refine ⟨F,ord,X,?_,?_,?_⟩
  · intro o ho
    change o ∈ P.project (T.bag T.root)
    apply P.mem_project.mpr
    refine ⟨anchor,?_,ho⟩
    apply Finset.mem_union_left
    apply (T.mem_local_iff _ _).mpr
    refine ⟨i,?_⟩
    rw [hRoot,hi]
    exact T.own_chain anchor
  · intro j o ho
    change o ∈ P.project (T.bag j)
    obtain ⟨v,hv,own⟩ := P.mem_project.mp ho
    apply P.mem_project.mpr
    refine ⟨v,Finset.mem_union_right _ (Finset.mem_union_right _ ?_),own⟩
    rwa [hSeam]
  · intro v
    obtain ⟨j,hj,_,_⟩ := Y.vertex_support v
    exact ⟨j,hj⟩

end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.triangular_native_projected_anchored_bags
