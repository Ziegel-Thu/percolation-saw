import RepairCombingCutNativeFaceTrace
import RepairCombingCutAtomicBandBags

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

theorem fundamental_cycle_on_connected_support {G : FiniteMultigraph}
    (simple : SimpleFiniteGraph G) (T : Set G.Edge)
    (hConn : ∀ u v : (univ : Set G.Vertex), (G.frontierConnectorGraph univ T).Reachable u v)
    (e : G.Edge) (he : e ∉ T) :
    ∃ (P : GraphPath G) (C : GraphCycle G),
      P.start = G.src e ∧ P.finish = G.dst e ∧ P.edgeSet ⊆ T ∧
      C.vertexSet = P.vertexSet ∧ C.edgeSet = insert e P.edgeSet := by
  let u : (univ : Set G.Vertex) := ⟨G.src e,mem_univ _⟩
  let v : (univ : Set G.Vertex) := ⟨G.dst e,mem_univ _⟩
  obtain ⟨P,hs,ht,_,hP⟩ := G.frontierConnector_path univ T u v (hConn u v)
  have hN := simple.1 e
  have hPos : 0 < P.length := by
    by_contra! h
    have e0 : (0 : Fin (P.length+1)) = Fin.last P.length := by apply Fin.ext; simp; omega
    apply hN
    change P.start = G.src e at hs
    change P.finish = G.dst e at ht
    rw [← hs,← ht]
    exact congrArg P.vertex e0
  have hi : G.Incident e P.finish P.start := Or.inr ⟨hs.symm,ht.symm⟩
  obtain ⟨C,hV,hE⟩ := graphCycle_of_path_and_edge P hPos e hi (fun h => he (hP h))
  exact ⟨P,C,hs,ht,hP,hV,hE⟩


local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))

theorem finiteCotreeForestTemplate_of_primal_separators_with_root
    {G : FiniteMultigraph} {F : Type} [Finite F] (D : ParentDepth F)
    (height adhesion : ℕ)
    (corners : F → Fin 3 → G.Vertex)
    (chain : G.Vertex → Finset G.Vertex)
    (hchain : ∀ v, (chain v).card ≤ height)
    (own : ∀ v, v ∈ chain v)
    (joinLeft joinRight : G.Vertex) (seam : Finset G.Vertex)
    (hseam : seam.card ≤ adhesion)
    (on_face : ∀ v, ∃ f i, corners f i = v)
    (edge_face : ∀ e, ∃ (f : F) (i j : Fin 3),
       G.src e = corners f i ∧ G.dst e = corners f j) :
    letI := D.orderInf
    (∀ j, j ≠ D.root → FaceTraceSeparator D.p j
      (fun f x => ∃ i, corners f i = x) (fun u v => u ∈ chain v)
      (↑((chain joinLeft ∪ chain joinRight) ∪ seam) : Set G.Vertex)) →
    ∃ X : TwoForestFaceBags G F height adhesion,
      X.chain = chain ∧ X.seam = seam ∧ X.face X.root = corners D.root := by
  letI := D.orderInf
  intro sep
  let inputs : TwoForestFaceBags G F height adhesion :=
    { root := D.root
      root_le := D.root_below
      depth := D.d
      depth_strict := D.orderInf_depth
      ancestors := D.orderInf_ancestors
      face := corners
      chain := chain
      chain_size := hchain
      own_chain := own
      joinLeft := joinLeft
      joinRight := joinRight
      seam := seam
      seam_size := hseam
      allFaceEdges := edge_face
      nonfixed_trace := by
        intro v hv
        have hne : ∃ f x, (∃ i, corners f i = x) ∧ v ∈ chain x := by
          obtain ⟨f,i,hfi⟩ := on_face v
          exact ⟨f,v,⟨i,hfi⟩,own _⟩
        have h := face_corner_desc_rooted_of_separators D.d D.orderInf_depth
          D.root D.root_below D.p D.orderInf_parent_lt D.orderInf_le_parent
          (fun f x => ∃ i, corners f i = x) (fun u x => u ∈ chain x)
          (↑((chain joinLeft ∪ chain joinRight) ∪ seam) : Set G.Vertex) sep v hv hne
        have he : {f | ∃ x, (∃ i, corners f i = x) ∧ v ∈ chain x} =
            {f | ∃ i : Fin 3, v ∈ chain (corners f i)} := by
          ext f
          constructor
          · rintro ⟨x,⟨i,rfl⟩,hh⟩
            exact ⟨i,hh⟩
          · rintro ⟨i,hi⟩
            exact ⟨_,⟨i,rfl⟩,hi⟩
        rw [he] at h
        exact h }
  exact ⟨inputs,rfl,rfl,rfl⟩


theorem finiteCotreeForestTemplate_of_primal_separators
    {G : FiniteMultigraph} {F : Type} [Finite F] (D : ParentDepth F)
    (height adhesion : ℕ)
    (corners : F → Fin 3 → G.Vertex)
    (chain : G.Vertex → Finset G.Vertex)
    (hchain : ∀ v, (chain v).card ≤ height)
    (own : ∀ v, v ∈ chain v)
    (joinLeft joinRight : G.Vertex) (seam : Finset G.Vertex)
    (hseam : seam.card ≤ adhesion)
    (on_face : ∀ v, ∃ f i, corners f i = v)
    (edge_face : ∀ e, ∃ (f : F) (i j : Fin 3),
       G.src e = corners f i ∧ G.dst e = corners f j) :
    letI := D.orderInf
    (∀ j, j ≠ D.root → FaceTraceSeparator D.p j
      (fun f x => ∃ i, corners f i = x) (fun u v => u ∈ chain v)
      (↑((chain joinLeft ∪ chain joinRight) ∪ seam) : Set G.Vertex)) →
    ∃ X : TwoForestFaceBags G F height adhesion,
      X.chain = chain ∧ X.seam = seam := by
  letI := D.orderInf
  intro sep
  obtain ⟨X,hX,hS,_⟩ := finiteCotreeForestTemplate_of_primal_separators_with_root
    D height adhesion corners chain hchain own joinLeft joinRight seam hseam on_face edge_face sep
  exact ⟨X,hX,hS⟩


namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}

theorem triangular_native_two_cap_forest_template_at
    [Finite G.Edge] (A : NativeAtomicFaces d a)
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (simple : SimpleFiniteGraph G) (H : SimpleGraph G.Vertex) (hc : H.Connected)
    (covered : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (incident : ∀ v, ∃ e, G.IncidentAt e v)
    (cap1 cap2 : G.Vertex) (hab : cap1 ≠ cap2) (D L : ℕ)
    (hRadius : ∀ v, twoRootDistance H cap1 cap2 v ≤ D)
    (seam : Finset G.Vertex) (hS : seam.card ≤ L)
    (hDown : ∀ ⦃v w⦄, w ∈ seam → v ∈ twoRootChain hc cap1 cap2 w → v ∈ seam)
    (corner : OverlayFace A.routes.full → Fin 3 → G.Vertex)
    (cornerExact : ∀ f v, (∃ i : Fin 3, corner f i = v) ↔ d.planeVertex v ∈ closure f.val)
    (root : OverlayFace A.routes.full) :
    ∃ (F : Type) (ord : PartialOrder F) (X : @TwoForestFaceBags G F ord (D+1) L),
      X.chain = twoRootChain hc cap1 cap2 ∧ X.seam = seam ∧ X.face X.root = corner root ∧ Finite F := by
  classical
  letI : DecidableEq G.Vertex := inferInstanceAs (DecidableEq (Fin G.vertexCount))
  letI : Finite (OverlayFace A.routes.full) := A.finiteFaces
  obtain ⟨u,v,e,hu,hv⟩ := twoRootCap_exists_join hc cap1 cap2 hab
  let T := twoRootForest hc cap1 cap2 ⊔ SimpleGraph.edge u v
  have htree : T.IsTree := twoRootForest_join_isTree hc cap1 cap2 e hab hu hv
  have hT : T ≤ H := sup_le (twoRootForest_le hc cap1 cap2) ((SimpleGraph.edge_le_iff H).mpr (Or.inr e))
  have tCovered : ∀ ⦃x y⦄, T.Adj x y → ∃ f, G.Incident f x y := by
    intro x y h
    exact covered (hT h)
  let left := A.left
  let right := A.right
  obtain ⟨cotree,_,faithful⟩ := A.has_native_dual_cotree drawn simple T htree tCovered
  let J := ParentDepth.fromConnected cotree.connected root
  letI := J.orderInf
  let fm (f : OverlayFace A.routes.full) (w : G.Vertex) := ∃ i : Fin 3, corner f i = w
  let P (w : G.Vertex) := twoRootChain hc cap1 cap2 w
  let fixed : Set G.Vertex := ↑((P u ∪ P v) ∪ seam)
  have hfixed : ∀ ⦃x y⦄, y ∈ fixed → x ∈ P y → x ∈ fixed := by
    intro x y hy hxy
    change y ∈ (P u ∪ P v) ∪ seam at hy
    change x ∈ (P u ∪ P v) ∪ seam
    rcases Finset.mem_union.mp hy with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (twoRootChain_trans hc cap1 cap2 hxy h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (twoRootChain_trans hc cap1 cap2 hxy h))
    · exact Finset.mem_union_right _ (hDown h hxy)
  have atomFace (f : G.Edge) :
      fm (left f) (G.src f) ∧ fm (left f) (G.dst f) ∧
      fm (right f) (G.src f) ∧ fm (right f) (G.dst f) := by
    have c {v : G.Vertex} {f : OverlayFace A.routes.full}
        (h : v ∈ nativeFaceIncidence d a A.z f) : fm f v := by
      apply (cornerExact _ _).2
      rw [(A.actual f).2]
      exact frontier_subset_closure h
    have hs := A.incident f (G.src f) (Or.inl rfl)
    have ht := A.incident f (G.dst f) (Or.inr rfl)
    exact ⟨c hs.1,c ht.1,c hs.2,c ht.2⟩
  have sFace : ∀ w, ∃ f i, corner f i = w := by
    intro w
    obtain ⟨f,hf⟩ := incident w
    rcases hf with h|h
    · obtain ⟨i,hi⟩ := (atomFace f).1
      exact ⟨left f,i,hi.trans h⟩
    · obtain ⟨i,hi⟩ := (atomFace f).2.1
      exact ⟨left f,i,hi.trans h⟩
  have eFace : ∀ f, ∃ (q : OverlayFace A.routes.full) (i k : Fin 3),
      G.src f = corner q i ∧ G.dst f = corner q k := by
    intro f
    obtain ⟨i,hi⟩ := (atomFace f).1
    obtain ⟨k,hk⟩ := (atomFace f).2.1
    exact ⟨left f,i,k,hi.symm,hk.symm⟩
  obtain ⟨ray,hRay,hlev⟩ := exists_direction_hgt_ne A.routes.full (A.routes.full_clean drawn).nondeg
  let S : Set G.Edge := {f | T.Adj (G.src f) (G.dst f)}
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  let selected : Finset G.Edge := Finset.univ.filter (fun f => T.Adj (G.src f) (G.dst f))
  have hselected : (↑selected : Set G.Edge) = S := by ext; simp [selected,S,Set.mem_setOf_eq]
  have conn : ∀ x y : (univ : Set G.Vertex), (G.frontierConnectorGraph univ S).Reachable x y := by
    rw [← hselected]
    exact LabelledAtomicDrawing.reachable_labelled_primal T htree.connected tCovered selected
      (by intro f; simp [selected])
  have hSep (j : OverlayFace A.routes.full) (hj : j ≠ J.root) :
      Nonempty (@FaceTraceSeparator (OverlayFace A.routes.full) G.Vertex J.orderInf.toPartialOrder J.p j fm (fun x y => x ∈ P y) fixed) := by
    have hAdj : (dualSelectedGraph left right Sᶜ).Adj j (J.p j) :=
      ParentDepth.fromConnected_parent_edge cotree.connected root hj
    obtain ⟨_,f,hf,hr⟩ := hAdj
    have hx : s(j,J.p j) = s(left f,right f) := Sym2.eq_iff.mpr hr
    obtain ⟨Q,C,hstart,hfinish,hQ,hCP,hCE⟩ :=
      fundamental_cycle_on_connected_support simple S conn f hf
    have hCe : f ∈ C.edgeFinset := C.mem_edgeFinset.mpr (hCE.symm ▸ mem_insert f Q.edgeSet)
    have hCe' : C.edgeSet ⊆ insert f S := by rw [hCE]; exact insert_subset_insert hQ
    have hSides (g : OverlayFace A.routes.full) :=
      A.fundamental_native_cycle_face_side drawn S f hf faithful C hCe' hCe
        J j hj hx (fun x h => ParentDepth.fromConnected_parent_edge cotree.connected root h)
        ray hRay hlev g
    have hpAdj (i : Fin Q.length) : T.Adj (Q.vertex i.castSucc) (Q.vertex i.succ) := by
      have hh : T.Adj (G.src (Q.edge i)) (G.dst (Q.edge i)) := hQ ⟨i,rfl⟩
      rcases Q.incidence i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂] at hh
        exact hh
      · rw [h₁,h₂] at hh
        exact hh.symm
    have onSep : ∀ z, d.planeVertex z ∈ cover (A.cycleAtoms C) →
        z ∈ fixed ∨ z ∈ P (G.src f) ∨ z ∈ P (G.dst f) := by
      intro z hz
      have hz' := A.cycle_support_geom_vertex drawn C z hz
      rw [hCP] at hz'
      have hh := Q.vertices_in_joined_short_chains hc cap1 cap2 u v e hab hu hv hpAdj _ hz'
      rw [hstart,hfinish] at hh
      rcases hh with h|h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have both := atomFace f
    have c1 : fm j (G.src f) ∧ fm j (G.dst f) ∧
        fm (J.p j) (G.src f) ∧ fm (J.p j) (G.dst f) := by
      rcases hr with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h2,h1]; exact both
      · rw [h2,h1]; exact ⟨both.2.2.1,both.2.2.2,both.1,both.2.1⟩
    exact ⟨A.faceTraceSeparator_of_native_ray_sides drawn C ray hRay hlev
      (H := H) covered J j fm (by intro f z h; exact (cornerExact f z).1 h)
      _ hSides _ fixed
      (by intro x y z hx hy; exact twoRootChain_trans hc cap1 cap2 hx hy) hfixed
      (fun a' y z => twoRootDescendants_reachable hc cap1 cap2 a' y z)
      (G.src f) (G.dst f) c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 (by intro z h; exact onSep z h)⟩
  dsimp only [fm, fixed] at hSep
  obtain ⟨X,hX,hSeam,hRoot⟩ :=
    finiteCotreeForestTemplate_of_primal_separators_with_root J (D+1) L corner P
      (fun w => (twoRootChain_card_le hc cap1 cap2 w).trans (Nat.add_le_add_right (hRadius w) _))
      (twoRootChain_self hc cap1 cap2) u v seam hS sFace eFace (fun j hj => Classical.choice (hSep j hj))
  exact ⟨OverlayFace A.routes.full,J.orderInf.toPartialOrder,X,hX,hSeam,hRoot,A.finiteFaces⟩


theorem triangular_native_two_cap_forest_template
    [Finite G.Edge] (A : NativeAtomicFaces d a)
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (simple : SimpleFiniteGraph G) (H : SimpleGraph G.Vertex) (hc : H.Connected)
    (covered : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (incident : ∀ v, ∃ e, G.IncidentAt e v)
    (cap1 cap2 : G.Vertex) (hab : cap1 ≠ cap2) (D L : ℕ)
    (hRadius : ∀ v, twoRootDistance H cap1 cap2 v ≤ D)
    (seam : Finset G.Vertex) (hS : seam.card ≤ L)
    (hDown : ∀ ⦃v w⦄, w ∈ seam → v ∈ twoRootChain hc cap1 cap2 w → v ∈ seam)
    (corner : OverlayFace A.routes.full → Fin 3 → G.Vertex)
    (cornerExact : ∀ f v, (∃ i : Fin 3, corner f i = v) ↔ d.planeVertex v ∈ closure f.val) :
    ∃ (F : Type) (ord : PartialOrder F) (X : @TwoForestFaceBags G F ord (D+1) L),
      X.chain = twoRootChain hc cap1 cap2 ∧ X.seam = seam := by
  let root : OverlayFace A.routes.full := Classical.choice (overlayFace_nonempty _)
  obtain ⟨J,ord,X,hX,hs,_⟩ := A.triangular_native_two_cap_forest_template_at drawn simple
    H hc covered incident cap1 cap2 hab D L hRadius seam hS hDown corner cornerExact root
  exact ⟨J,ord,X,hX,hs⟩


theorem triangular_native_two_cap_bags
    [Finite G.Edge] (A : NativeAtomicFaces d a)
    (drawn : Graph.IsDrawing d.asPlaneGraph a) (simple : SimpleFiniteGraph G) (H : SimpleGraph G.Vertex) (hc : H.Connected)
    (covered : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (incident : ∀ v, ∃ e, G.IncidentAt e v)
    (cap1 cap2 : G.Vertex) (hab : cap1 ≠ cap2) (D L cap : ℕ)
    (hRadius : ∀ v, twoRootDistance H cap1 cap2 v ≤ D)
    (seam : Finset G.Vertex) (hS : seam.card ≤ L)
    (hDown : ∀ ⦃v w⦄, w ∈ seam → v ∈ twoRootChain hc cap1 cap2 w → v ∈ seam)
    (capacity : 5*(D+1)+L ≤ cap)
    (corner : OverlayFace A.routes.full → Fin 3 → G.Vertex)
    (cornerExact : ∀ f v, (∃ i : Fin 3, corner f i = v) ↔ d.planeVertex v ∈ closure f.val) :
    ∃ (F : Type) (_ : PartialOrder F), Nonempty (AnnularSectionBags G cap F) := by
  obtain ⟨F,ord,X,_,_⟩ := A.triangular_native_two_cap_forest_template drawn simple H hc
    covered incident cap1 cap2 hab D L hRadius seam hS hDown corner cornerExact
  letI := ord
  exact ⟨F,ord,⟨X.toBags cap capacity⟩⟩



end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.triangular_native_two_cap_bags

#print axioms Q23.Repair.NativeAtomicFaces.triangular_native_two_cap_forest_template

#print axioms Q23.Repair.NativeAtomicFaces.triangular_native_two_cap_forest_template_at
