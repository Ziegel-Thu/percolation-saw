import RepairCombingCutExactAtomicArcRoute
import RepairCombingCutAtomicReindex

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

/-- Preserve the original edge identities and all their exact drawn arcs
while replacing each arc by its own simple chain of labelled atoms. -/
structure WholeAtomicRoutes {B : Type*} (G : Graph E B) (drawing : B → ℝ → E) where
  src : (e : E(G)) → E
  dst : (e : E(G)) → E
  link : ∀ e, G.IsLink e.val (src e) (dst e)
  route : ∀ e, ExactAtomicArcRoute (Graph.edgeArc drawing e.val) (src e) (dst e)

private theorem mem_trace_iff {x : E} {L : List Piece} :
    x ∈ cover L ↔ ∃ P ∈ L, x ∈ P.seg := by simp [cover]

namespace WholeAtomicRoutes
variable {B : Type*} {G : Graph E B} {drawing : B → ℝ → E}
variable (R : WholeAtomicRoutes G drawing)

theorem exists_of_polygonal (hd : Graph.IsDrawing G drawing)
    (poly : ∀ e ∈ E(G), IsPolygonal (Graph.edgeArc drawing e)) :
    Nonempty (WholeAtomicRoutes G drawing) := by
  classical
  have linked (e : E(G)) : ∃ a b, G.IsLink e.val a b :=
    G.exists_isLink_of_mem_edgeSet e.property
  choose src dst hl using linked
  refine ⟨⟨src,dst,hl,?_⟩⟩
  intro e
  exact Classical.choice (exact_atomic_arc_route_of_polygonal
    (hd.edge_isArcBetween (hl e)) (poly e.val e.property) (hd.ne_of_isLink (hl e)))

noncomputable def full [Finite B] : List Piece := by
  classical
  letI : Fintype (E(G)) := Fintype.ofFinite _
  exact (Finset.univ : Finset E(G)).toList.flatMap fun e => (R.route e).W

theorem mem_full [Finite B] (P : Piece) :
    P ∈ R.full ↔ ∃ e : E(G), P ∈ (R.route e).W := by
  classical
  simp [full]

theorem open_piece_off_old_vertices (hd : Graph.IsDrawing G drawing)
    (e : E(G)) {P : Piece} (hp : P ∈ (R.route e).W) {x : E}
    (hx : x ∈ openSegment ℝ P.1 P.2) : x ∉ V(G) := by
  intro hv
  have hA := (R.route e).piece_in_arc hp (openSegment_subset_segment _ _ _ hx)
  have he := hd.vertex_mem_edgeArc (R.link e) hv hA
  apply (R.route e).of_open_piece_off_vertices hp hx
  rcases he with h|h
  · exact h.symm ▸ (R.route e).path.left_mem
  · exact h.symm ▸ (R.route e).path.right_mem

theorem pieces_of_different_edges_disjoint (hd : Graph.IsDrawing G drawing)
    (e f : E(G)) (ne : e ≠ f) {P Q : Piece}
    (hp : P ∈ (R.route e).W) (hq : Q ∈ (R.route f).W) :
    Disjoint (openSegment ℝ P.1 P.2) Q.seg := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have ep := (R.route e).piece_in_arc hp (openSegment_subset_segment _ _ _ hx)
  have eq := (R.route f).piece_in_arc hq hy
  exact R.open_piece_off_old_vertices hd e hp hx
    (hd.edge_inter e.property f.property (fun h => ne (Subtype.ext h)) ep eq).1

theorem piece_unique_owner (hd : Graph.IsDrawing G drawing)
    {e f : E(G)} {P : Piece} (hp : P ∈ (R.route e).W) (hq : P ∈ (R.route f).W) :
    e = f := by
  by_contra ne
  have h := R.pieces_of_different_edges_disjoint hd e f ne hp hq
  have mid := midpoint_mem_openSegment (𝕜 := ℝ) P.1 P.2
  exact Set.disjoint_left.mp h mid (openSegment_subset_segment _ _ _ mid)

theorem full_clean [Finite B] (hd : Graph.IsDrawing G drawing) :
    CleanAtomicOverlay R.full := by
  classical
  refine ⟨?_,?_,?_⟩
  · unfold full
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => (R.route e).clean.nodup,?_⟩
    apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
    intro e f _ _ ne
    exact List.disjoint_left.mpr fun p hp hq => ne (R.piece_unique_owner hd hp hq)
  · intro p hp
    obtain ⟨e,he⟩ := (R.mem_full p).mp hp
    exact (R.route e).clean.nondeg p he
  · intro p hp q hq ne
    obtain ⟨e,he⟩ := (R.mem_full p).mp hp
    obtain ⟨f,hf⟩ := (R.mem_full q).mp hq
    by_cases same : e = f
    · subst f
      exact (R.route e).clean.interiors_avoid p he q hf ne
    · exact R.pieces_of_different_edges_disjoint hd e f same he hf

theorem full_cover [Finite B] :
    cover R.full = ⋃ e : E(G), Graph.edgeArc drawing e.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,hx'⟩ := mem_trace_iff.mp hx
    obtain ⟨e,hp'⟩ := (R.mem_full p).mp hp
    exact mem_iUnion.mpr ⟨e,(R.route e).piece_in_arc hp' hx'⟩
  · intro hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    rw [← (R.route e).trace] at he
    obtain ⟨p,hp,hx'⟩ := mem_trace_iff.mp he
    exact mem_cover ((R.mem_full p).mpr ⟨e,hp⟩) hx'

end WholeAtomicRoutes
end Q23.Repair
#print axioms Q23.Repair.WholeAtomicRoutes.exists_of_polygonal
#print axioms Q23.Repair.WholeAtomicRoutes.full_clean
#print axioms Q23.Repair.WholeAtomicRoutes.full_cover

open Set Schoenflies
open scoped Graph

namespace Graph
variable {V L : Type*} {G : Graph V L} {u v : V} {W : List L}

/-- An edge label on a simple path can be transported to any other edge
label when equality is known at every common vertex between path edges. -/
theorem IsPath.edge_value_constant {Y : Type*} (P : G.IsPath u W v) (value : L → Y)
    (eqAt : ∀ e ∈ W, ∀ f ∈ W, ∀ x, G.Inc e x → G.Inc f x → value e = value f) :
    ∀ e ∈ W, ∀ f ∈ W, value e = value f := by
  induction P with
  | nil => simp
  | @cons u w v e W hl t fresh ih =>
    have base (p : L) (hp : p ∈ e :: W) : value p = value e := by
      rcases List.mem_cons.mp hp with rfl|hp
      · rfl
      · cases t with
        | nil => simp at hp
        | @cons a b c f T hf q hfr =>
          have h1 := eqAt f (List.mem_cons_of_mem _ List.mem_cons_self) e List.mem_cons_self
            _ hf.inc_left hl.inc_right
          have h2 := ih (fun d hd g hg x hdx hgx =>
            eqAt d (List.mem_cons_of_mem _ hd) g (List.mem_cons_of_mem _ hg) x hdx hgx)
            p hp f List.mem_cons_self
          exact h2.trans h1
    exact fun p hp q hq => (base p hp).trans (base q hq).symm
end Graph

namespace Q23.Repair
local notation "E" => Schoenflies.Plane

namespace WholeAtomicRoutes
variable {B : Type*} [Finite B] {G : Graph E B} {drawing : B → ℝ → E}
variable (R : WholeAtomicRoutes G drawing)

private theorem local_inc_edges {e : E(G)} {p : Piece} {x : E}
    (h : (overlayGraph (R.route e).atoms (R.route e).cuts).Inc p x) :
    p.1 = x ∨ p.2 = x := by
  obtain ⟨y,hy⟩ := h
  rcases (overlayGraph_isLink.mp hy).2 with ⟨h,_⟩|⟨h,_⟩
  · exact Or.inl h.symm
  · exact Or.inr h.symm

private theorem of_local_endpoint {e : E(G)} {p : Piece} (hp : p ∈ (R.route e).W) {x : E}
    (h : p.1 = x ∨ p.2 = x) :
    (overlayGraph (R.route e).atoms (R.route e).cuts).Inc p x :=
  overlayGraph_inc (overlayGraph_mem_edgeSet.mp ((R.route e).path.edge_mem hp))
    (h.imp Eq.symm Eq.symm)

/-- The full graph, not just the isolated route, has exactly two
atoms incident at any vertex joining two distinct atoms of an old arc. -/
theorem true_degree_two_at_old_bend (hd : Graph.IsDrawing G drawing)
    (e : E(G)) {x : E} {p q : Piece}
    (hp : p ∈ (R.route e).W) (hq : q ∈ (R.route e).W) (ne : p ≠ q)
    (pi : p.1 = x ∨ p.2 = x) (qi : q.1 = x ∨ q.2 = x) :
    Nat.card (AtomicIncident R.full x) = 2 := by
  let T := R.route e
  let J := overlayGraph T.atoms T.cuts
  have hp' : J.Inc p x := R.of_local_endpoint hp pi
  have hq' : J.Inc q x := R.of_local_endpoint hq qi
  have hb : x ≠ R.src e := by
    intro h
    have N := T.path.exists_unique_head_incidence (hd.ne_of_isLink (R.link e))
    obtain ⟨f,_,_,hU⟩ := N
    exact ne ((hU p hp (h ▸ hp')).trans (hU q hq (h ▸ hq')).symm)
  have he : x ≠ R.dst e := by
    intro h
    have N := T.path.reverse.exists_unique_head_incidence (hd.ne_of_isLink (R.link e)).symm
    obtain ⟨f,_,_,hU⟩ := N
    exact ne ((hU p (List.mem_reverse.mpr hp) (h ▸ hp')).trans
      (hU q (List.mem_reverse.mpr hq) (h ▸ hq')).symm)
  have xArc : x ∈ Graph.edgeArc drawing e.val := by
    apply T.piece_in_arc hp
    rcases pi with h|h
    · exact h ▸ left_mem_segment ℝ p.1 p.2
    · exact h ▸ right_mem_segment ℝ p.1 p.2
  have noOrig : x ∉ V(G) := fun h =>
    (hd.vertex_mem_edgeArc (R.link e) h xArc).elim hb he
  have xPath : x ∈ J.walkVertices (R.src e) T.W :=
    Graph.mem_walkVertices_of_mem_covered (Graph.mem_coveredVertices hp hp')
  obtain ⟨f,g,fg,spec⟩ := T.path.exists_two_internal_incidences xPath hb he
  have atom (d : Piece) (hd' : d = f ∨ d = g) : d ∈ R.full ∧ (d.1 = x ∨ d.2 = x) := by
    obtain ⟨hmem,hinc⟩ := (spec d).2 hd'
    exact ⟨(R.mem_full d).2 ⟨e,hmem⟩,R.local_inc_edges hinc⟩
  let F : AtomicIncident R.full x := ⟨f,atom f (Or.inl rfl)⟩
  let G' : AtomicIncident R.full x := ⟨g,atom g (Or.inr rfl)⟩
  refine Nat.card_eq_two_iff.mpr ⟨F,G',fun h => fg (congrArg Subtype.val h),?_⟩
  apply Set.eq_univ_of_forall
  intro s
  obtain ⟨r,hr⟩ := (R.mem_full s.val).1 s.property.1
  have xs : x ∈ Graph.edgeArc drawing r.val := by
    apply (R.route r).piece_in_arc hr
    rcases s.property.2 with h|h
    · exact Eq.mp (congrArg (fun z : E => z ∈ s.val.seg) h) (left_mem_segment ℝ s.val.1 s.val.2)
    · exact Eq.mp (congrArg (fun z : E => z ∈ s.val.seg) h) (right_mem_segment ℝ s.val.1 s.val.2)
  have same : r = e := by
    by_contra h
    exact noOrig (hd.edge_inter r.property e.property (fun hh => h (Subtype.ext hh)) xs xArc).1
  subst r
  have inc : J.Inc s.val x := R.of_local_endpoint hr s.property.2
  rcases (spec s.val).1 ⟨hr,inc⟩ with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext h : s = G'))

/-- The genuine atomic side indices descend to a single unordered
face pair on each whole original polyline, and the true dual is exactly
the adjacency relation generated by those original edges. -/
theorem dual_indices_descend_to_old_edges (hd : Graph.IsDrawing G drawing) :
    ∃ L R' : E(G) → OverlayFace R.full,
      (∀ U V : OverlayFace R.full, (OverlayFace.dual R.full).Adj U V ↔
        U ≠ V ∧ ∃ e : E(G),
          (U = L e ∧ V = R' e) ∨ (U = R' e ∧ V = L e)) ∧
      (∀ e, Graph.edgeArc drawing e.val ⊆ closure (L e).val ∩ closure (R' e).val) ∧
      ∃ AL AR : {P : Piece // P ∈ R.full} → OverlayFace R.full,
        (∀ (e : E(G)) (P : {P : Piece // P ∈ R.full}), P.val ∈ (R.route e).W →
          s(AL P,AR P) = s(L e,R' e)) ∧
        (∀ x : E, IsEmpty (AtomicIncident R.full x) ∨ Nonempty (AtomicFaceCorners AL AR x)) ∧
        ∀ (P : {P : Piece // P ∈ R.full}) (d : E) (W : EdgeSideWindow R.full d),
          W.a = P.val.1 → W.b = P.val.2 →
            (OverlayFace.minus W = AL P ∧ OverlayFace.plus W = AR P) ∨
            (OverlayFace.minus W = AR P ∧ OverlayFace.plus W = AL P) := by
  classical
  obtain ⟨AL,AR,dual,cl,windows,corners,bend⟩ := overlay_dual_indices_constant_at_bends R.full (R.full_clean hd)
  let asAtom (e : E(G)) {P : Piece} (h : P ∈ (R.route e).W) : {p : Piece // p ∈ R.full} :=
    ⟨P,(R.mem_full P).2 ⟨e,h⟩⟩
  have has (e : E(G)) : ∃ p, p ∈ (R.route e).W := by
    cases h : (R.route e).W with
    | nil => exact (hd.ne_of_isLink (R.link e) ((h ▸ (R.route e).path.isWalk).eq_of_nil)).elim
    | cons p T => exact ⟨p,List.mem_cons_self⟩
  choose head hhead using has
  let L (e : E(G)) := AL (asAtom e (hhead e))
  let R' (e : E(G)) := AR (asAtom e (hhead e))
  have eq (e : E(G)) (P : {P : Piece // P ∈ R.full}) (hP : P.val ∈ (R.route e).W) :
      s(AL P,AR P) = s(L e,R' e) := by
    let T := R.route e
    let value (p : Piece) : Sym2 (OverlayFace R.full) :=
      if hp : p ∈ R.full then s(AL ⟨p,hp⟩,AR ⟨p,hp⟩)
      else s(L e,R' e)
    have val_eq (p : Piece) (hm : p ∈ R.full) :
        value p = s(AL ⟨p,hm⟩,AR ⟨p,hm⟩) := by
      unfold value
      rw [dif_pos hm]
    have eAt (p : Piece) (hp : p ∈ T.W) (q : Piece) (hq : q ∈ T.W) (x : E)
        (pi : (overlayGraph T.atoms T.cuts).Inc p x)
        (qi : (overlayGraph T.atoms T.cuts).Inc q x) : value p = value q := by
      by_cases same : p = q
      · rw [same]
      have p':= R.local_inc_edges (e := e) pi
      have q':= R.local_inc_edges (e := e) qi
      have c := R.true_degree_two_at_old_bend hd e hp hq same p' q'
      let p0 : AtomicIncident R.full x := ⟨p,(asAtom e hp).property,p'⟩
      let q0 : AtomicIncident R.full x := ⟨q,(asAtom e hq).property,q'⟩
      rw [val_eq p (asAtom e hp).property,val_eq q (asAtom e hq).property]
      exact bend x c p0 q0
    have h := T.path.edge_value_constant value eAt P.val hP (head e) (hhead e)
    rw [val_eq P.val P.property,val_eq (head e) (asAtom e (hhead e)).property] at h
    exact h
  have closure_old (e : E(G)) :
      Graph.edgeArc drawing e.val ⊆ closure (L e).val ∩ closure (R' e).val := by
    intro x hx
    rw [← (R.route e).trace] at hx
    obtain ⟨p,hp,px⟩ := mem_trace_iff.mp hx
    have H := cl (asAtom e hp) px
    rcases Sym2.eq_iff.mp (eq e (asAtom e hp) hp) with hh|hh
    · exact ⟨hh.1 ▸ H.1,hh.2 ▸ H.2⟩
    · exact ⟨hh.2 ▸ H.2,hh.1 ▸ H.1⟩
  refine ⟨L,R',?_,closure_old,AL,AR,eq,corners,windows⟩
  intro U V
  rw [dual]
  constructor
  · rintro ⟨ne,P,h⟩
    obtain ⟨e,hP⟩ := (R.mem_full P.val).1 P.property
    have h' : s(U,V) = s(L e,R' e) := (Sym2.eq_iff.mpr h).trans (eq e P hP)
    exact ⟨ne,e,Sym2.eq_iff.mp h'⟩
  · rintro ⟨ne,e,h⟩
    exact ⟨ne,asAtom e (hhead e),h⟩

end WholeAtomicRoutes
end Q23.Repair
#print axioms Graph.IsPath.edge_value_constant
#print axioms Q23.Repair.WholeAtomicRoutes.true_degree_two_at_old_bend
#print axioms Q23.Repair.WholeAtomicRoutes.dual_indices_descend_to_old_edges

open Set Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
namespace WholeAtomicRoutes
variable {B : Type*} [Finite B] {G : Graph E B} {drawing : B → ℝ → E}
variable (R : WholeAtomicRoutes G drawing)

noncomputable def oldOwner (p : {p : Piece // p ∈ R.full}) : E(G) :=
  ((R.mem_full p.val).mp p.property).choose

theorem oldOwner_mem (p : {p : Piece // p ∈ R.full}) :
    p.val ∈ (R.route (R.oldOwner p)).W :=
  ((R.mem_full p.val).mp p.property).choose_spec

theorem oldOwner_of_route (hd : Graph.IsDrawing G drawing)
    {p : {p : Piece // p ∈ R.full}} {e : E(G)} (hp : p.val ∈ (R.route e).W) :
    R.oldOwner p = e :=
  R.piece_unique_owner hd (R.oldOwner_mem p) hp

private theorem endpoint_in_oldArc (p : AtomicIncident R.full x) :
    x ∈ Graph.edgeArc drawing (R.oldOwner ⟨p.val,p.property.1⟩).val := by
  apply (R.route (R.oldOwner ⟨p.val,p.property.1⟩)).piece_in_arc
    (R.oldOwner_mem ⟨p.val,p.property.1⟩)
  rcases p.property.2 with h|h
  · exact Eq.mp (congrArg (fun y : E => y ∈ p.val.seg) h) (left_mem_segment ℝ p.val.1 p.val.2)
  · exact Eq.mp (congrArg (fun y : E => y ∈ p.val.seg) h) (right_mem_segment ℝ p.val.1 p.val.2)

noncomputable def atOldVertex (hd : Graph.IsDrawing G drawing) {x : E} (hx : x ∈ V(G))
    (p : AtomicIncident R.full x) : {e : E(G) // G.Inc e.val x} := by
  let e := R.oldOwner ⟨p.val,p.property.1⟩
  refine ⟨e,?_⟩
  have h := hd.vertex_mem_edgeArc (R.link e) hx (R.endpoint_in_oldArc p)
  rcases h with h|h
  · exact h.symm ▸ (R.link e).inc_left
  · exact h.symm ▸ (R.link e).inc_right

/-- Every original dart at a geometric vertex corresponds bijectively
to a single atom of its own original edge. No bend is counted and no
choice of a face-side orientation affects this bijection. -/
noncomputable def oldIncidenceEquiv (hd : Graph.IsDrawing G drawing) {x : E} (hx : x ∈ V(G)) :
    AtomicIncident R.full x ≃ {e : E(G) // G.Inc e.val x} := by
  refine Equiv.ofBijective (R.atOldVertex hd hx) ⟨?_,?_⟩
  · intro p q heq
    let e := R.oldOwner ⟨p.val,p.property.1⟩
    have hsame : R.oldOwner ⟨q.val,q.property.1⟩ = e :=
      congrArg Subtype.val heq.symm
    have hp := R.oldOwner_mem ⟨p.val,p.property.1⟩
    have hq : q.val ∈ (R.route e).W := hsame ▸ R.oldOwner_mem ⟨q.val,q.property.1⟩
    let T := R.route e
    have pi := R.of_local_endpoint hp p.property.2
    have qi := R.of_local_endpoint hq q.property.2
    apply Subtype.ext
    have endAt := hd.vertex_mem_edgeArc (R.link e) hx (R.endpoint_in_oldArc p)
    rcases endAt with h|h
    · obtain ⟨f,_,_,hU⟩ := T.path.exists_unique_head_incidence (hd.ne_of_isLink (R.link e))
      exact (hU _ hp (Eq.mp (congrArg (fun z => (overlayGraph T.atoms T.cuts).Inc p.val z) h) pi)).trans (hU _ hq (Eq.mp (congrArg (fun z => (overlayGraph T.atoms T.cuts).Inc q.val z) h) qi)).symm
    · obtain ⟨f,_,_,hU⟩ := T.path.reverse.exists_unique_head_incidence (hd.ne_of_isLink (R.link e)).symm
      exact (hU _ (List.mem_reverse.mpr hp) (Eq.mp (congrArg (fun z => (overlayGraph T.atoms T.cuts).Inc p.val z) h) pi)).trans
        (hU _ (List.mem_reverse.mpr hq) (Eq.mp (congrArg (fun z => (overlayGraph T.atoms T.cuts).Inc q.val z) h) qi)).symm
  · intro e
    let E' := e.val
    let T := R.route E'
    have ne := hd.ne_of_isLink (R.link E')
    obtain ⟨y,link⟩ := e.property
    have ends := link.inc_left.eq_or_eq_of_isLink (R.link E')
    have ex : ∃ p ∈ T.W, (overlayGraph T.atoms T.cuts).Inc p x := by
      rcases ends with h|h
      · obtain ⟨p,hp,hp',_⟩ := T.path.exists_unique_head_incidence ne
        exact ⟨p,hp,h.symm ▸ hp'⟩
      · obtain ⟨p,hp,hp',_⟩ := T.path.reverse.exists_unique_head_incidence ne.symm
        exact ⟨p,List.mem_reverse.mp hp,h.symm ▸ hp'⟩
    obtain ⟨p,hp,pi⟩ := ex
    let P : AtomicIncident R.full x := ⟨p,(R.mem_full p).mpr ⟨E',hp⟩,R.local_inc_edges pi⟩
    refine ⟨P,Subtype.ext ?_⟩
    change R.oldOwner ⟨P.val,P.property.1⟩ = E'
    exact R.oldOwner_of_route hd hp

theorem oldIncidenceEquiv_val (hd : Graph.IsDrawing G drawing) {x : E} (hx : x ∈ V(G))
    (P : AtomicIncident R.full x) :
    (R.oldIncidenceEquiv hd hx P).val = R.oldOwner ⟨P.val,P.property.1⟩ := rfl

end WholeAtomicRoutes
end Q23.Repair
#print axioms Q23.Repair.WholeAtomicRoutes.oldIncidenceEquiv
