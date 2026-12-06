import RepairCombingCutNativeProjectedBandBags
import RepairCombingCutNativeFullRedraw

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

private theorem point_in_small_ball_move {x ray : E} (hRay : Schoenflies.Plane.IsDirection ray)
    {ε : ℝ} (pos : 0 < ε) : x+(ε/2) • ray ∈ ball x ε := by
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (half_pos pos),hRay,mul_one]
  exact half_lt_self pos

/-- At an interior point of an actual atom, there are only two possible
closed incident faces. This excludes phantom additional incidences
without an Euler count assumption. -/
theorem EdgeSideWindow.face_exhausts_closure {full : List Piece} {ray : E}
    (W : EdgeSideWindow full ray) (F : OverlayFace full)
    (touch : W.p ∈ closure F.val) :
    F = OverlayFace.minus W ∨ F = OverlayFace.plus W := by
  obtain ⟨ε,hε,hball⟩ := W.exists_isolating_halfball
  let φ := windowSide W.a W.b ray
  have hp : 0 < φ ray := windowSide_pos W.nonlevel
  have both := W.halfball_minus_plus W.dir_unit φ hp hε
    (fun x hx h => windowSide_level (hball x hx h))
  obtain ⟨x,hx,hxf⟩ := Metric.mem_closure_iff.mp touch ε hε
  have hxball : x ∈ ball W.p ε := Metric.mem_ball.mpr (by simpa only [_root_.dist_comm] using hxf)
  have openSet : IsOpen (F.val ∩ ball W.p ε) := F.isOpen_face.inter isOpen_ball
  obtain ⟨y,hfy,hby,hy⟩ : ∃ y ∈ F.val, y ∈ ball W.p ε ∧ φ y ≠ φ W.p := by
    by_cases eq : φ x = φ W.p
    · obtain ⟨δ,hδ,closed⟩ := Metric.isOpen_iff.mp openSet x ⟨hx,hxball⟩
      let y := x+(δ/2) • ray
      have h := closed (point_in_small_ball_move W.dir_unit hδ)
      refine ⟨y,h.1,h.2,?_⟩
      change φ (x+(δ/2) • ray) ≠ φ W.p
      rw [map_add,map_smul,smul_eq_mul,eq]
      exact ne_of_gt (lt_add_of_pos_right _ (mul_pos (half_pos hδ) hp))
    · exact ⟨x,hx,hxball,eq⟩
  have clear : y ∉ cover full := F.subset_clear hfy
  have ident : OverlayFace.atPoint y clear = F := by
    obtain ⟨z,hz,hz'⟩ := F.property
    have hy' : y ∈ connectedComponentIn (cover full)ᶜ z := hz' ▸ hfy
    exact (OverlayFace.at_eq_of_mem hz clear hy').symm.trans (Subtype.ext hz'.symm)
  rcases lt_or_gt_of_ne hy with h|h
  · exact Or.inl (ident.symm.trans (OverlayFace.at_eq_minus W clear (both.1 y hby h)))
  · exact Or.inr (ident.symm.trans (OverlayFace.at_eq_plus W clear (both.2 y hby h)))

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)

/-- Old faces incident with the whole of an old edge are exactly its
canonical pair, even though the edge can have arbitrarily many bends. -/
theorem edge_in_native_face_boundary_iff (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (f : OverlayFace A.routes.full) (e : G.Edge) :
    Graph.edgeArc a e ⊆ frontier (Graph.face d.asPlaneGraph a (A.z f)) ↔
      f = A.left e ∨ f = A.right e := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := A.oldAtoms_nonempty drawn e
    let T := A.routes.full
    have clean := A.routes.full_clean drawn
    obtain ⟨ray,hRay,gen⟩ := exists_direction_hgt_ne T clean.nondeg
    have pt : p ∈ T := (A.routes.mem_full p).mpr ⟨A.edgeLabel e,hp⟩
    let x : openSegment ℝ p.1 p.2 := ⟨midpoint ℝ p.1 p.2,midpoint_mem_openSegment _ _⟩
    let W := (atomicWindowAt clean ray hRay gen p pt x).val
    have spec := (atomicWindowAt clean ray hRay gen p pt x).property
    have xEdge : W.p ∈ Graph.edgeArc a e := by
      rw [spec.2.2]
      exact (A.routes.route (A.edgeLabel e)).piece_in_arc hp
        (openSegment_subset_segment _ _ _ x.property)
    have xFace : W.p ∈ closure f.val := by
      rw [(A.actual f).2]
      exact frontier_subset_closure (h xEdge)
    have cr := W.face_exhausts_closure f xFace
    have pair := A.atomic_pairs (A.edgeLabel e) ⟨p,pt⟩ hp
    have cw := A.atomic_windows ⟨p,pt⟩ ray W spec.1 spec.2.1
    have eq := Sym2.eq_iff.mp ((Sym2.eq_iff.mpr cw).trans pair)
    rcases cr with he|he <;> rcases eq with hs|hs
    · exact Or.inl (he.trans hs.1)
    · exact Or.inr (he.trans hs.1)
    · exact Or.inr (he.trans hs.2)
    · exact Or.inl (he.trans hs.2)
  · rintro (rfl|rfl) x h
    · exact (A.boundary e h).1
    · exact (A.boundary e h).2

/-- Given the actual simple cycle of a two-connected planar face, its
old boundary edge list counts exactly its incidences. -/
theorem native_faceCycle_edge_iff (drawn : Graph.IsDrawing d.asPlaneGraph a)
    {f : OverlayFace A.routes.full} {g : G.Edge} {x y : E} {L : List G.Edge}
    (C : Graph.IsFaceCycle d.asPlaneGraph a (A.z f) g x y L) (e : G.Edge) :
    e ∈ g :: L ↔ f = A.left e ∨ f = A.right e := by
  rw [← A.edge_in_native_face_boundary_iff drawn,C.frontier_eq]
  constructor
  · exact fun h z hz => Graph.mem_edgesCover h hz
  · intro h
    obtain ⟨P,hp⟩ := A.oldAtoms_nonempty drawn e
    let z := midpoint ℝ P.1 P.2
    have hz : z ∈ openSegment ℝ P.1 P.2 := midpoint_mem_openSegment _ _
    have hP := (A.routes.route (A.edgeLabel e)).piece_in_arc hp (openSegment_subset_segment _ _ _ hz)
    obtain ⟨e',he',hz'⟩ := Graph.mem_edgesCover_iff.mp (h hP)
    by_cases eq : e = e'
    · exact eq.symm ▸ he'
    · exact ((A.routes.open_piece_off_old_vertices drawn (A.edgeLabel e) hp hz)
        (drawn.edge_inter (A.edgeLabel e).property (A.edgeLabel e').property eq hP hz').1).elim

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.EdgeSideWindow.face_exhausts_closure
#print axioms Q23.Repair.NativeAtomicFaces.native_faceCycle_edge_iff

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)
include A

private theorem walk_atoms_chain {x y : E} {L : List G.Edge}
    (P : d.asPlaneGraph.IsWalk x L y) : IsChainFrom (L.flatMap A.oldPieces) x y := by
  induction P with
  | nil => exact isChainFrom_nil _
  | @cons x z y e L hl path ih =>
    have hh := A.chain_of_oldPieces e
    have h : IsChainFrom (A.oldPieces e) x z := by
      rcases hl.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · intro f
        exact (hh f).trans (add_comm _ _)
    exact h.append ih

/-- The two native incident faces of each physical edge are different
in a two-connected original graph. The proof obtains an actual cycle
from the no-bridge condition and crosses one of this edge's atoms. -/
theorem left_ne_right_of_twoConnected (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (two : d.asPlaneGraph.IsTwoConnected) (e : G.Edge) : A.left e ≠ A.right e := by
  classical
  have hl : d.asPlaneGraph.IsLink e (d.planeVertex (G.src e)) (d.planeVertex (G.dst e)) :=
    ⟨(A.edgeLabel e).property,Or.inl ⟨rfl,rfl⟩⟩
  have existsC := (Graph.liesOnCycle_iff_deleteEdges_reaches hl).2 (two.no_bridge hl)
  obtain ⟨x,y,L,C⟩ := existsC
  let pieces := (e::L).flatMap A.oldPieces
  have pN : pieces.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun f _ => (A.routes.route (A.edgeLabel f)).clean.nodup,?_⟩
    have nod := List.nodup_cons.mpr ⟨C.notMem,C.isPath.nodup⟩
    apply List.Nodup.pairwise_of_forall_ne nod
    intro f g _ _ ne
    exact List.disjoint_left.mpr fun p hp hq =>
      ne (congrArg Subtype.val (A.routes.piece_unique_owner drawn hp hq))
  have pSub : pieces ⊆ A.routes.full := by
    intro p hp
    obtain ⟨f,_,hm⟩ := List.mem_flatMap.mp hp
    exact (A.routes.mem_full p).mpr ⟨A.edgeLabel f,hm⟩
  have closed : IsClosedChain pieces := by
    have h : IsChainFrom (A.oldPieces e) x y := by
      rcases C.isLink.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact A.chain_of_oldPieces e
      · intro f
        exact ((A.chain_of_oldPieces e) f).trans (add_comm _ _)
    exact h.isClosedChain_append (A.walk_atoms_chain C.isPath.isWalk)
  obtain ⟨p,hp⟩ := A.oldAtoms_nonempty drawn e
  have pm : p ∈ A.routes.full := (A.routes.mem_full p).mpr ⟨A.edgeLabel e,hp⟩
  have clean := A.routes.full_clean drawn
  obtain ⟨ray,hr,gen⟩ := exists_direction_hgt_ne A.routes.full clean.nondeg
  let z : openSegment ℝ p.1 p.2 := ⟨midpoint ℝ p.1 p.2,midpoint_mem_openSegment _ _⟩
  let W := (atomicWindowAt clean ray hr gen p pm z).val
  have spec := (atomicWindowAt clean ray hr gen p pm z).property
  have ps : (W.a,W.b) ∈ pieces := by
    rw [spec.1,spec.2.1,Prod.eta]
    exact List.mem_flatMap.mpr ⟨e,List.mem_cons_self,hp⟩
  have hne := OverlayFace.window_distinct_of_closed_frontier pSub pN W
    (fun p h => gen p (pSub h)) closed ps
  have cw := A.atomic_windows ⟨p,pm⟩ ray W spec.1 spec.2.1
  have ca := A.atomic_pairs (A.edgeLabel e) ⟨p,pm⟩ hp
  have faces := Sym2.eq_iff.mp ((Sym2.eq_iff.mpr cw).trans ca)
  intro eq
  rcases faces with h|h
  · exact hne (h.1.trans (eq.trans h.2.symm))
  · exact hne (h.1.trans (eq.symm.trans h.2.symm))

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.left_ne_right_of_twoConnected

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
local instance : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)
local notation "F" => OverlayFace A.routes.full

/-- The actual face boundary cycles of the native graph count every old
edge exactly twice. The counts exclude atomic bends and use the genuine
closed complementary components. -/
theorem native_faceCycle_incidence_sum [Fintype F] (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected) :
    ∃ L : F → List G.Edge,
      (∀ f, ∃ e x y T, Graph.IsFaceCycle d.asPlaneGraph a (A.z f) e x y T ∧ L f = e::T) ∧
      (∑ f : F, (L f).length) = 2 * Fintype.card G.Edge := by
  classical
  have sel (f : F) := Graph.face_cycles' drawn poly two (A.z f) (A.actual f).1
  choose e x y T cyc using sel
  let L (f : F) := e f :: T f
  refine ⟨L,fun f => ⟨e f,x f,y f,T f,cyc f,rfl⟩,?_⟩
  have tags (f : F) : (L f).toFinset =
      Finset.univ.filter (fun e => f = A.left e ∨ f = A.right e) := by
    ext g
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact A.native_faceCycle_edge_iff drawn (cyc f) g
  have len (f : F) : (L f).length =
      ∑ e : G.Edge, if f = A.left e ∨ f = A.right e then 1 else 0 := by
    have nd : (L f).Nodup := List.nodup_cons.mpr ⟨(cyc f).isCycle.notMem,(cyc f).isCycle.isPath.nodup⟩
    have size := List.toFinset_card_of_nodup nd
    rw [tags,Finset.card_eq_sum_ones,Finset.sum_filter] at size
    exact size.symm
  have oneEdge (g : G.Edge) : (∑ f : F, if f = A.left g ∨ f = A.right g then 1 else 0) = 2 := by
    have eq : Finset.univ.filter (fun f : F => f = A.left g ∨ f = A.right g) =
        {A.left g,A.right g} := by ext f; simp
    have size : ({A.left g,A.right g} : Finset F).card = 2 :=
      Finset.card_pair (A.left_ne_right_of_twoConnected drawn two g)
    rw [← eq,Finset.card_eq_sum_ones,Finset.sum_filter] at size
    exact size
  rw [Finset.sum_congr rfl (fun f _ => len f),Finset.sum_comm]
  simp [oneEdge,Nat.mul_comm]

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.native_faceCycle_incidence_sum

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

private theorem near_faceCycle_link_eq {G : FiniteMultigraph} (d : LocalDrawing G)
    (simple : SimpleFiniteGraph G) {e f : G.Edge} {u v : E}
    (he : d.asPlaneGraph.IsLink e u v) (hf : d.asPlaneGraph.IsLink f u v) : e = f := by
  have same {x y : G.Vertex} : d.planeVertex x = d.planeVertex y → x = y := fun h => d.planeVertex_injective h
  rcases he.2 with e'|e' <;> rcases hf.2 with f'|f'
  · exact simple.2 e f (Or.inl ⟨same (e'.1.symm.trans f'.1),same (e'.2.symm.trans f'.2)⟩)
  · exact simple.2 e f (Or.inr ⟨same (e'.1.symm.trans f'.1),same (e'.2.symm.trans f'.2)⟩)
  · exact simple.2 e f (Or.inr ⟨same (e'.2.symm.trans f'.2),same (e'.1.symm.trans f'.1)⟩)
  · exact simple.2 e f (Or.inl ⟨same (e'.2.symm.trans f'.2),same (e'.1.symm.trans f'.1)⟩)

theorem simple_native_faceCycle_length_ge_three {G : FiniteMultigraph}
    {d : LocalDrawing G} {a : G.Edge → ℝ → E}
    (simple : SimpleFiniteGraph G) (drawn : Graph.IsDrawing d.asPlaneGraph a)
    {z u v : E} {g : G.Edge} {L : List G.Edge}
    (C : Graph.IsFaceCycle d.asPlaneGraph a z g u v L) :
    3 ≤ (g::L).length := by
  cases L with
  | nil =>
    exact (drawn.ne_of_isLink C.isCycle.isLink C.isCycle.isPath.isWalk.eq_of_nil).elim
  | cons e T =>
    cases T with
    | nil =>
      have he : d.asPlaneGraph.IsLink e u v := by
        cases C.isCycle.isPath.isWalk with
        | cons hl rest =>
          cases rest
          exact hl
      exact (C.isCycle.notMem (near_faceCycle_link_eq d simple C.isCycle.isLink he ▸ List.mem_cons_self)).elim
    | cons j T => simp

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)
local notation "F" => OverlayFace A.routes.full

/-- The face-corner step for a saturated simple planar drawing reduces
to checking the numerical equality, not a separate geometric axiom
for every triangular face. -/
theorem all_native_faces_triangular_of_saturation [Fintype F]
    (simple : SimpleFiniteGraph G) (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected)
    (tight : 2*Fintype.card G.Edge = 3*Fintype.card F) :
    ∀ f : F, ∃ (e : G.Edge) (x y : E) (T : List G.Edge),
      Graph.IsFaceCycle d.asPlaneGraph a (A.z f) e x y T ∧ (e::T).length = 3 := by
  classical
  obtain ⟨L,cyc,total⟩ := A.native_faceCycle_incidence_sum drawn poly two
  have ge (f : F) : 3 ≤ (L f).length := by
    obtain ⟨e,x,y,T,C,eq⟩ := cyc f
    rw [eq]
    exact simple_native_faceCycle_length_ge_three simple drawn C
  have eq3 (f : F) : (L f).length = 3 := by
    by_contra hn
    have hlt : 3 < (L f).length := lt_of_le_of_ne (ge _) (Ne.symm hn)
    have hs : (∑ f : F, 3) < ∑ f : F, (L f).length :=
      Finset.sum_lt_sum (fun i _ => ge i) ⟨f,Finset.mem_univ _,hlt⟩
    have hm : (∑ f : F, (3:ℕ)) = 3*Fintype.card F := by simp [Nat.mul_comm]
    rw [hm,total] at hs
    have cG : Fintype.card G.Edge = G.edgeCount := Fintype.card_fin _
    have tight' : 2*G.edgeCount = 3*Fintype.card F := by simpa only [cG] using tight
    have hs' : 3*Fintype.card F < 2*G.edgeCount := by
      change 3*Fintype.card F < 2*Fintype.card (Fin G.edgeCount) at hs
      simpa only [Fintype.card_fin] using hs
    omega
  intro f
  obtain ⟨e,x,y,T,C,eq⟩ := cyc f
  exact ⟨e,x,y,T,C,eq.symm ▸ eq3 f⟩

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.all_native_faces_triangular_of_saturation

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)

theorem native_triangle_face_corners (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (f : OverlayFace A.routes.full)
    {e : G.Edge} {x y : E} {L : List G.Edge}
    (C : Graph.IsFaceCycle d.asPlaneGraph a (A.z f) e x y L)
    (hl : (e::L).length = 3) :
    ∃ corner : Fin 3 → G.Vertex,
      ∀ v, (∃ i, corner i = v) ↔ d.planeVertex v ∈ closure f.val := by
  cases L with
  | nil => simp at hl
  | cons g M =>
    cases M with
    | nil => simp at hl
    | cons j T =>
      have hT : T = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      subst T
      have path := C.isCycle.isPath.isWalk
      have links : ∃ z, d.asPlaneGraph.IsLink g x z ∧ d.asPlaneGraph.IsLink j z y := by
        cases path with
        | cons h rest =>
          cases rest with
          | cons h' tail =>
            cases tail
            exact ⟨_,h,h'⟩
      obtain ⟨z,hg,hj⟩ := links
      obtain ⟨u,hu⟩ := (show x ∈ Set.range d.planeVertex from hg.left_mem)
      obtain ⟨v,hv⟩ := (show z ∈ Set.range d.planeVertex from hg.right_mem)
      obtain ⟨w,hw⟩ := (show y ∈ Set.range d.planeVertex from hj.right_mem)
      let corner : Fin 3 → G.Vertex := ![u,v,w]
      have oldOut (k : G.Vertex) : d.planeVertex k ∉ Graph.face d.asPlaneGraph a (A.z f) :=
        fun h => (Graph.face_subset_exterior _ _ _ h)
          (Graph.vertexSet_subset_pointSet (mem_range_self _))
      have edgeList (k : G.Vertex) :
          d.planeVertex k ∈ closure f.val ↔ d.planeVertex k ∈ Graph.edgesCover a [e,g,j] := by
        rw [(A.actual f).2,← C.frontier_eq,(drawn.isOpen_face (A.z f)).frontier_eq]
        exact ⟨fun h => ⟨h,oldOut k⟩,And.left⟩
      refine ⟨corner,fun k => ?_⟩
      rw [edgeList]
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact Graph.mem_edgesCover List.mem_cons_self (hu.symm ▸ (drawn.edge_isArcBetween C.isCycle.isLink).left_mem)
        · exact Graph.mem_edgesCover (by simp) (hv.symm ▸ (drawn.edge_isArcBetween hg).right_mem)
        · exact Graph.mem_edgesCover (by simp) (hw.symm ▸ (drawn.edge_isArcBetween C.isCycle.isLink).right_mem)
      · intro h
        obtain ⟨l,hm,hp⟩ := Graph.mem_edgesCover_iff.mp h
        have vk : d.planeVertex k ∈ V(d.asPlaneGraph) := mem_range_self _
        have eU (eq : d.planeVertex k = x) : ∃ i, corner i = k :=
          ⟨0,d.planeVertex_injective (hu.trans eq.symm)⟩
        have eV (eq : d.planeVertex k = z) : ∃ i, corner i = k :=
          ⟨1,d.planeVertex_injective (hv.trans eq.symm)⟩
        have eW (eq : d.planeVertex k = y) : ∃ i, corner i = k :=
          ⟨2,d.planeVertex_injective (hw.trans eq.symm)⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl|rfl|rfl
        · exact (drawn.vertex_mem_edgeArc C.isCycle.isLink vk hp).elim eU eW
        · exact (drawn.vertex_mem_edgeArc hg vk hp).elim eU eV
        · exact (drawn.vertex_mem_edgeArc hj vk hp).elim eV eW

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.native_triangle_face_corners

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → Schoenflies.Plane}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)

theorem exists_exact_native_triangular_corners [Fintype (OverlayFace A.routes.full)]
    (simple : SimpleFiniteGraph G) (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected)
    (tight : 2*Fintype.card G.Edge = 3*Fintype.card (OverlayFace A.routes.full)) :
    ∃ corner : OverlayFace A.routes.full → Fin 3 → G.Vertex,
      ∀ f v, (∃ i, corner f i = v) ↔ d.planeVertex v ∈ closure f.val := by
  classical
  have per (f : OverlayFace A.routes.full) := A.all_native_faces_triangular_of_saturation
    simple drawn poly two tight f
  have each (f : OverlayFace A.routes.full) :
      ∃ k : Fin 3 → G.Vertex, ∀ v, (∃ i, k i = v) ↔ d.planeVertex v ∈ closure f.val := by
    obtain ⟨_,_,_,_,C,hC⟩ := per f
    exact A.native_triangle_face_corners drawn f C hC
  choose corner h using each
  exact ⟨corner,h⟩

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.exists_exact_native_triangular_corners

open Set Metric SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
namespace NativeAtomicFaces
variable {G K : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → Schoenflies.Plane}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)

include A in
/-- Quantitative capped-band consumer: a count-saturated native graph
supplies the actual three-corner data automatically. It remains to
construct the saturated augmentation and its projected forest bounds. -/
theorem projected_native_two_cap_bags_of_saturation
    (simple : SimpleFiniteGraph G) (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (poly : ∀ e ∈ E(d.asPlaneGraph), IsPolygonal (Graph.edgeArc a e))
    (two : d.asPlaneGraph.IsTwoConnected) (saturated : G.edgeCount + 6 = 3*G.vertexCount)
    (H : SimpleGraph G.Vertex) (hc : H.Connected)
    (covered : ∀ ⦃v w⦄, H.Adj v w → ∃ e, G.Incident e v w)
    (incident : ∀ v, ∃ e, G.IncidentAt e v)
    (cap1 cap2 : G.Vertex) (hab : cap1 ≠ cap2) (D L : ℕ)
    (hRadius : ∀ v, twoRootDistance H cap1 cap2 v ≤ D)
    (seam : Finset G.Vertex) (hS : seam.card ≤ L)
    (hDown : ∀ ⦃v w⦄, w ∈ seam → v ∈ twoRootChain hc cap1 cap2 w → v ∈ seam)
    (P : StarBagProjection K G) (D' L' cap : ℕ) (capacity : 5*D'+L' ≤ cap)
    (shortChain : ∀ v, (P.project (twoRootChain hc cap1 cap2 v)).card ≤ D')
    (shortSeam : (P.project seam).card ≤ L') :
    ∃ (F : Type) (_ : PartialOrder F), Nonempty (AnnularSectionBags K cap F) := by
  classical
  letI := A.finiteFaces
  letI : Fintype (OverlayFace A.routes.full) := Fintype.ofFinite _
  obtain ⟨T,hT,tree⟩ := hc.exists_isTree_le
  have euler := A.native_euler_eq_of_spanning_tree drawn simple T tree (fun {_ _} h => covered (hT h))
  have cG : Fintype.card G.Edge = G.edgeCount := Fintype.card_fin _
  have tight : 2*Fintype.card G.Edge = 3*Fintype.card (OverlayFace A.routes.full) := by
    rw [Nat.card_eq_fintype_card] at euler
    rw [cG]
    omega
  obtain ⟨corner,exactCorner⟩ := A.exists_exact_native_triangular_corners simple drawn poly two tight
  exact A.triangular_native_projected_two_cap_bags drawn simple H hc covered incident
    cap1 cap2 hab D L hRadius seam hS hDown corner exactCorner P D' L' cap capacity shortChain shortSeam

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.projected_native_two_cap_bags_of_saturation
