import RepairCombingCutNativeRadialCycles
import RepairCombingCutActualAtomicCotree

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → E}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)

noncomputable def atomsOf (S : Finset G.Edge) : List Piece :=
  S.toList.flatMap A.oldPieces

theorem mem_atomsOf {S : Finset G.Edge} {p : Piece} :
    p ∈ A.atomsOf S ↔ ∃ e ∈ S, p ∈ A.oldPieces e := by
  simp [atomsOf,List.mem_flatMap]

theorem atomsOf_mono {S T : Finset G.Edge} (h : S ⊆ T) : A.atomsOf S ⊆ A.atomsOf T := by
  intro p hp
  obtain ⟨e,he,hp'⟩ := A.mem_atomsOf.mp hp
  exact A.mem_atomsOf.mpr ⟨e,h he,hp'⟩

theorem atomsOf_subset_full (S : Finset G.Edge) : A.atomsOf S ⊆ A.routes.full := by
  intro p hp
  obtain ⟨e,_,hm⟩ := A.mem_atomsOf.mp hp
  exact (A.routes.mem_full p).mpr ⟨A.edgeLabel e,hm⟩

theorem atomsOf_clean (drawn : Graph.IsDrawing d.asPlaneGraph a) (S : Finset G.Edge) :
    CleanAtomicOverlay (A.atomsOf S) := by
  have clean := A.routes.full_clean drawn
  refine ⟨?_,fun p hp => clean.nondeg _ (A.atomsOf_subset_full S hp),
    fun p hp q hq ne => clean.interiors_avoid p (A.atomsOf_subset_full S hp)
      q (A.atomsOf_subset_full S hq) ne⟩
  rw [atomsOf,List.nodup_flatMap]
  refine ⟨fun e _ => (A.routes.route (A.edgeLabel e)).clean.nodup,?_⟩
  apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
  intro e f _ _ ne
  exact List.disjoint_left.mpr fun p hp hq =>
    ne (congrArg Subtype.val (A.routes.piece_unique_owner drawn hp hq))

theorem atomsOf_closed (S : Finset G.Edge) (even : ∀ v, frontierDegreeParity S v = 0) :
    IsClosedChain (A.atomsOf S) :=
  evenFrontier_polygonal_closed S even d.planeVertex _ (fun e _ => A.chain_of_oldPieces e)

theorem oldAtoms_nonempty (drawn : Graph.IsDrawing d.asPlaneGraph a) (e : G.Edge) :
    ∃ p, p ∈ A.oldPieces e := by
  let r := A.routes.route (A.edgeLabel e)
  have ne := drawn.ne_of_isLink (A.routes.link (A.edgeLabel e))
  rcases r.path.exists_unique_head_incidence ne with ⟨p,h,_,_⟩
  exact ⟨p,h⟩

/-- Insert one whole old polygonal edge, not a single atom. A genuine
closed cycle passing through it puts the two sides of any of its atoms
in distinct refined faces, which coalesce before the old edge is added. -/
theorem native_face_count_insert_cycle_edge (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (T : Finset G.Edge) (e : G.Edge) (new : e ∉ T)
    (C : GraphCycle G) (sub : C.edgeFinset ⊆ insert e T) (on : e ∈ C.edgeFinset) :
    Nat.card (OverlayFace (A.atomsOf T)) < Nat.card (OverlayFace (A.atomsOf (insert e T))) := by
  classical
  let big := A.atomsOf (insert e T)
  let cycle := A.atomsOf C.edgeFinset
  have hSmall := A.atomsOf_mono (Finset.subset_insert e T)
  have hCycle := A.atomsOf_mono sub
  have bClean := A.atomsOf_clean drawn (insert e T)
  obtain ⟨ray,hu,gen⟩ := exists_direction_hgt_ne big bClean.nondeg
  obtain ⟨P,he⟩ := A.oldAtoms_nonempty drawn e
  have hp : P ∈ big := A.mem_atomsOf.mpr ⟨e,Finset.mem_insert_self _ _,he⟩
  let z : openSegment ℝ P.1 P.2 := ⟨midpoint ℝ P.1 P.2,midpoint_mem_openSegment _ _⟩
  let W := (atomicWindowAt bClean ray hu gen P hp z).val
  have sp := (atomicWindowAt bClean ray hu gen P hp z).property
  have hl : (W.a,W.b) = P := by rw [sp.1,sp.2.1,Prod.eta]
  have missing : (W.a,W.b) ∉ A.atomsOf T := by
    rw [hl]
    intro h
    obtain ⟨f,hf,hm⟩ := A.mem_atomsOf.mp h
    have eq : f = e := congrArg Subtype.val (A.routes.piece_unique_owner drawn hm he)
    exact new (eq ▸ hf)
  have here : (W.a,W.b) ∈ cycle := by
    rw [hl]
    exact A.mem_atomsOf.mpr ⟨e,on,he⟩
  have sep := OverlayFace.window_distinct_of_closed_frontier hCycle
    (A.atomsOf_clean drawn C.edgeFinset).nodup W
    (fun p h => gen p (hCycle h)) (A.atomsOf_closed C.edgeFinset C.even_incidence) here
  exact OverlayFace.face_count_strict_of_removed_two_sided_piece hSmall bClean.nondeg
    (A.atomsOf_clean drawn T) bClean W missing sep

private theorem native_chord_cycle
    (simple : SimpleFiniteGraph G) (T : Finset G.Edge)
    (hConn : ∀ u v : (univ : Set G.Vertex),
      (G.frontierConnectorGraph univ (↑T : Set G.Edge)).Reachable u v)
    (e : G.Edge) (he : e ∉ T) :
    ∃ C : GraphCycle G, e ∈ C.edgeFinset ∧ C.edgeFinset ⊆ insert e T := by
  let u : (univ : Set G.Vertex) := ⟨G.src e,mem_univ _⟩
  let v : (univ : Set G.Vertex) := ⟨G.dst e,mem_univ _⟩
  obtain ⟨P,hs,ht,_,hP⟩ := G.frontierConnector_path univ (↑T : Set G.Edge) u v (hConn u v)
  have hPos : 0 < P.length := by
    by_contra! h
    have e0 : (0 : Fin (P.length+1)) = Fin.last P.length := by apply Fin.ext; simp; omega
    apply simple.1 e
    change P.start = G.src e at hs
    change P.finish = G.dst e at ht
    rw [← hs,← ht]
    exact congrArg P.vertex e0
  obtain ⟨C,_,hc⟩ := graphCycle_of_path_and_edge P hPos e (Or.inr ⟨hs.symm,ht.symm⟩)
    (fun hp => he (hP hp))
  refine ⟨C,C.mem_edgeFinset.mpr (hc.symm ▸ mem_insert e P.edgeSet),?_⟩
  intro f hf
  have h := C.mem_edgeFinset.mp hf
  rw [hc] at h
  rcases h with rfl|h
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hP h)

theorem native_euler_lower_of_connected_support (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G) (T : Finset G.Edge)
    (hConn : ∀ u v : (univ : Set G.Vertex),
      (G.frontierConnectorGraph univ (↑T : Set G.Edge)).Reachable u v) :
    Nat.card ((↑T : Set G.Edge)ᶜ : Set G.Edge) + 1 ≤ Nat.card (OverlayFace A.routes.full) := by
  classical
  have partCount (K : Finset G.Edge) (hK : Disjoint K T) :
      K.card + 1 ≤ Nat.card (OverlayFace (A.atomsOf (T ∪ K))) := by
    induction K using Finset.induction_on with
    | empty =>
      letI : Finite (OverlayFace (A.atomsOf (T ∪ ∅))) :=
        overlayFace_finite _ (A.atomsOf_clean drawn _)
      letI : Nonempty (OverlayFace (A.atomsOf (T ∪ ∅))) := overlayFace_nonempty _
      exact Nat.card_pos
    | @insert e S he ih =>
      have sep := Finset.disjoint_insert_left.mp hK
      have new : e ∉ T ∪ S := by simp [sep.1,he]
      obtain ⟨C,heC,hC⟩ := native_chord_cycle simple T hConn e sep.1
      have grow := A.native_face_count_insert_cycle_edge drawn (T ∪ S) e new C
        (hC.trans (Finset.insert_subset_insert _ Finset.subset_union_left)) heC
      have eq : insert e (T ∪ S) = T ∪ insert e S := by
        ext f
        simp only [Finset.mem_insert,Finset.mem_union]
        tauto
      rw [eq] at grow
      have old := ih sep.2
      rw [Finset.card_insert_of_notMem he]
      omega
  let K : Finset G.Edge := Finset.univ \ T
  have hD : Disjoint K T := Finset.disjoint_sdiff.symm
  have count  := partCount K hD
  have eAll : T ∪ K = Finset.univ := by ext e; simp [K]
  rw [eAll] at count
  have hSet : (↑K : Set G.Edge) = (↑T : Set G.Edge)ᶜ := by ext e; simp [K]
  have hCard : Nat.card ((↑T : Set G.Edge)ᶜ : Set G.Edge) = K.card := by
    rw [← hSet,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  letI : Finite (OverlayFace A.routes.full) := A.finiteFaces
  have compare := Nat.card_le_card_of_surjective _ (OverlayFace.forget_surjective
    (A.atomsOf_subset_full (Finset.univ : Finset G.Edge)) (A.routes.full_clean drawn).nondeg)
  rw [hCard]
  exact count.trans compare

theorem exact_dual_eq (f g : OverlayFace A.routes.full) :
    (dualSelectedGraph A.left A.right univ).Adj f g ↔ (OverlayFace.dual A.routes.full).Adj f g := by
  rw [A.exactDual]
  constructor
  · rintro ⟨ne,e,_,h⟩
    exact ⟨ne,e,h⟩
  · rintro ⟨ne,e,h⟩
    exact ⟨ne,e,mem_univ _,h⟩

/-- The actual dual cotree of a planar polygonal drawing has the old
edge labels; no bend is treated as a primal tree vertex. -/
theorem has_native_dual_cotree (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G) (T : SimpleGraph G.Vertex) (ht : T.IsTree)
    (covered : ∀ ⦃x y : G.Vertex⦄, T.Adj x y → ∃ e, G.Incident e x y) :
    let selected : Set G.Edge := {e | ¬ T.Adj (G.src e) (G.dst e)}
    (dualSelectedGraph A.left A.right selected).IsTree ∧
      (∀ e ∈ selected, A.left e ≠ A.right e) ∧
      ∀ e f, e ∈ selected → f ∈ selected →
        s(A.left e,A.right e) = s(A.left f,A.right f) → e = f := by
  classical
  letI : Finite (OverlayFace A.routes.full) := A.finiteFaces
  letI : Nonempty (OverlayFace A.routes.full) := overlayFace_nonempty _
  let S : Finset G.Edge := Finset.univ.filter (fun e => T.Adj (G.src e) (G.dst e))
  have primal := LabelledAtomicDrawing.reachable_labelled_primal T ht.connected covered S (by intro e; simp [S])
  have he := A.native_euler_lower_of_connected_support drawn simple S primal
  have hSet : ((↑S : Set G.Edge)ᶜ : Set G.Edge) = {e | ¬ T.Adj (G.src e) (G.dst e)} := by
    ext e
    simp [S,Set.mem_setOf_eq]
    rfl
  rw [hSet] at he
  have heq : dualSelectedGraph A.left A.right univ = OverlayFace.dual A.routes.full := by
    ext f g
    exact A.exact_dual_eq f g
  have conn : ∀ f g, (dualSelectedGraph A.left A.right univ).Reachable f g := by
    rw [heq]
    exact fun f g => overlay_dual_connected _ (A.routes.full_clean drawn) f g
  have tree := exact_dual_cotree simple T ht A.left A.right conn A.rotation he
  exact ⟨tree,dual_complement_labels_faithful A.left A.right
    {e | T.Adj (G.src e) (G.dst e)} tree he⟩

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.native_euler_lower_of_connected_support
#print axioms Q23.Repair.NativeAtomicFaces.has_native_dual_cotree

open Set Schoenflies SimpleGraph
open scoped Graph
namespace Q23.Repair
namespace NativeAtomicFaces
variable {G : FiniteMultigraph} {d : LocalDrawing G} {a : G.Edge → ℝ → Schoenflies.Plane}
local instance : Finite G.Edge := inferInstanceAs (Finite (Fin G.edgeCount))
local instance : Finite G.Vertex := inferInstanceAs (Finite (Fin G.vertexCount))
local instance : DecidableEq G.Edge := inferInstanceAs (DecidableEq (Fin G.edgeCount))
local instance : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
variable (A : NativeAtomicFaces d a)

/-- Exact Euler accounting for the native labels. It does not charge
degree-two bends, and both complementary counts are obtained from
actual plane and face geometry. -/
theorem native_euler_eq_of_spanning_tree (drawn : Graph.IsDrawing d.asPlaneGraph a)
    (simple : SimpleFiniteGraph G) (T : SimpleGraph G.Vertex) (htree : T.IsTree)
    (covered : ∀ ⦃x y : G.Vertex⦄, T.Adj x y → ∃ e, G.Incident e x y) :
    Nat.card (OverlayFace A.routes.full) + G.vertexCount = G.edgeCount + 2 := by
  classical
  letI : Finite (OverlayFace A.routes.full) := A.finiteFaces
  letI : Nonempty (OverlayFace A.routes.full) := overlayFace_nonempty _
  let U : Finset G.Edge := Finset.univ.filter (fun e => T.Adj (G.src e) (G.dst e))
  let S : Set G.Edge := {e | T.Adj (G.src e) (G.dst e)}
  have eU : (↑U : Set G.Edge) = S := by ext e; simp [U,S]
  let K := dualSelectedGraph A.left A.right Sᶜ
  have hD : K.IsTree := (A.has_native_dual_cotree drawn simple T htree covered).1
  have hE := A.native_euler_lower_of_connected_support drawn simple U
    (LabelledAtomicDrawing.reachable_labelled_primal T htree.connected covered U (by intro e; simp [U]))
  rw [eU] at hE
  have hDU := dual_edgeSet_card_le A.left A.right Sᶜ
  have countD := (SimpleGraph.isTree_iff_connected_and_card.mp hD).2
  have eqD : Nat.card (OverlayFace A.routes.full) = Nat.card (Sᶜ : Set G.Edge)+1 := by
    change Nat.card K.edgeSet ≤ Nat.card (Sᶜ : Set G.Edge) at hDU
    omega
  let f (e : S) : T.edgeSet :=
    ⟨s(G.src e.val,G.dst e.val),(SimpleGraph.mem_edgeSet T).mpr e.property⟩
  have bij : Function.Bijective f := by
    refine ⟨?_,?_⟩
    · intro e g h
      apply Subtype.ext
      exact simple.2 _ _ (Sym2.eq_iff.mp (congrArg Subtype.val h))
    · rintro ⟨z,hz⟩
      induction z using Sym2.ind with
      | h x y =>
        obtain ⟨e,he⟩ := covered ((SimpleGraph.mem_edgeSet T).mp hz)
        rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · exact ⟨⟨e,by change T.Adj (G.src e) (G.dst e); rw [h₁,h₂]; exact (SimpleGraph.mem_edgeSet T).mp hz⟩,
            Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨h₁,h₂⟩))⟩
        · exact ⟨⟨e,by change T.Adj (G.src e) (G.dst e); rw [h₁,h₂]; exact ((SimpleGraph.mem_edgeSet T).mp hz).symm⟩,
            Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨h₁,h₂⟩))⟩
  have eqT := Nat.card_congr (Equiv.ofBijective f bij)
  have countT := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
  have eCard : Nat.card S = U.card := by
    rw [← eU,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  let U' : Finset G.Edge := Finset.univ \ U
  have eComp : (↑U' : Set G.Edge) = Sᶜ := by
    rw [← eU]
    ext e
    simp [U']
  have cComp : Nat.card (Sᶜ : Set G.Edge) = U'.card := by
    rw [← eComp,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have cSum : U'.card + U.card = G.edgeCount := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have size : (Finset.univ : Finset G.Edge).card = G.edgeCount := by
      rw [Finset.card_univ]
      exact Fintype.card_fin _
    simpa only [U',size] using h
  have vCard : Nat.card G.Vertex = G.vertexCount := by simp [FiniteMultigraph.Vertex]
  rw [vCard] at countT
  omega

end NativeAtomicFaces
end Q23.Repair
#print axioms Q23.Repair.NativeAtomicFaces.native_euler_eq_of_spanning_tree
