import RepairCombingCutRadialAugmentation

open Set
open scoped Graph
namespace Q23.Repair.ActualFaceStarSystem
local notation "E" => Schoenflies.Plane
variable {β F : Type*} {G : Graph E β} {a : β → ℝ → E} {z : F → E}
variable (S : ActualFaceStarSystem G a z)

theorem center_not_old (f : F) : S.faceCenter f ∉ V(G) := by
  intro h
  apply S.center_off f
  exact ⟨S.faceCenter f,Graph.vertexSet_subset_pointSet h,by
    simp [faceCenter]⟩

theorem center_inj : Function.Injective S.faceCenter := by
  intro f g h
  exact S.center_injective (Q23.External.planeHomeomorph.symm.injective h)

theorem augmented_old_link {e : β} {x y : E} (h : G.IsLink e x y) :
    S.augmentedGraph.IsLink (.inl e) x y := h

theorem augmented_spoke (f : F) (i : FaceIncidenceVertex G a (z f)) :
    S.augmentedGraph.IsLink (.inr ⟨f,i⟩) i.val (S.faceCenter f) :=
  Or.inr ⟨rfl,rfl⟩

theorem augmented_simple
    (noLoop : ∀ ⦃e x⦄, ¬ G.IsLink e x x)
    (noParallel : ∀ ⦃e e' x y⦄, G.IsLink e x y → G.IsLink e' x y → e = e') :
    (∀ ⦃e x⦄, ¬ S.augmentedGraph.IsLink e x x) ∧
    (∀ ⦃e e' x y⦄, S.augmentedGraph.IsLink e x y →
      S.augmentedGraph.IsLink e' x y → e = e') := by
  constructor
  · rintro (e|⟨f,i⟩) x h
    · exact noLoop (show G.IsLink e x x from h)
    · change (x = _ ∧ x = _) ∨ (x = _ ∧ x = _) at h
      rcases h with ⟨rfl,hi⟩|⟨rfl,hi⟩
      · exact S.center_not_old f (hi.symm ▸ i.property.1)
      · exact S.center_not_old f (hi ▸ i.property.1)
  · rintro (e|⟨f,i⟩) (e'|⟨g,j⟩) x y h h'
    · exact congrArg Sum.inl (noParallel (show G.IsLink e x y from h)
        (show G.IsLink e' x y from h'))
    · have old : G.IsLink e x y := h
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (S.center_not_old g old.left_mem).elim
      · exact (S.center_not_old g old.right_mem).elim
    · have old : G.IsLink e' x y := h'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (S.center_not_old f old.left_mem).elim
      · exact (S.center_not_old f old.right_mem).elim
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rcases h' with ⟨hf,hij⟩|⟨hi,_⟩
        · obtain rfl := S.center_inj hf
          obtain rfl := Subtype.ext hij
          rfl
        · exact (S.center_not_old f (hi.symm ▸ j.property.1)).elim
      · rcases h' with ⟨hi,_⟩|⟨hij,hf⟩
        · exact (S.center_not_old g (hi ▸ i.property.1)).elim
        · obtain rfl := S.center_inj hf
          obtain rfl := Subtype.ext hij
          rfl

theorem lift_old_walk {W : List β} {x y : E} (h : G.IsWalk x W y) :
    S.augmentedGraph.IsWalk x (W.map Sum.inl) y := by
  induction h with
  | nil hx => exact .nil (Or.inl hx)
  | cons he _ ih => exact .cons (S.augmented_old_link he) ih

theorem lift_old_walk_delete {W : List β} {x y u : E}
    (h : (G.deleteVerts {u}).IsWalk x W y) :
    (S.augmentedGraph.deleteVerts {u}).IsWalk x (W.map Sum.inl) y := by
  induction h with
  | nil hx =>
    obtain ⟨hv,hu⟩ := Graph.mem_deleteVerts_singleton.mp hx
    exact .nil (Graph.mem_deleteVerts_singleton_of_ne (Or.inl hv) hu)
  | cons he _ ih =>
    have d := (Graph.deleteVerts_isLink _ _).mp he
    apply Graph.IsWalk.cons ((Graph.deleteVerts_isLink _ _).mpr
      ⟨S.augmented_old_link d.1,d.2⟩) ih

theorem augmented_twoConnected (two : G.IsTwoConnected)
    (twoTips : ∀ f, ∃ i j : FaceIncidenceVertex G a (z f), i.val ≠ j.val) :
    S.augmentedGraph.IsTwoConnected := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two.hasThreeVertices
    exact ⟨p,Or.inl hp,q,Or.inl hq,r,Or.inl hr,hpq,hpr,hqr⟩
  · obtain ⟨h,hh⟩ := two.connected.nonempty
    apply Graph.Connected.of_hub (G := S.augmentedGraph) (u := h) (Or.inl hh)
    intro v hv
    rcases hv with old|⟨f,rfl⟩
    · obtain ⟨W,hW⟩ := two.connected.reaches hh old
      exact ⟨_,S.lift_old_walk hW⟩
    · obtain ⟨i,_,_⟩ := twoTips f
      obtain ⟨W,hW⟩ := two.connected.reaches hh i.property.1
      exact (show S.augmentedGraph.Reaches h i.val from ⟨_,S.lift_old_walk hW⟩).trans
        (.of_isLink (S.augmented_spoke f i))
  · intro u _
    let D := G.deleteVerts {u}
    let J := S.augmentedGraph.deleteVerts {u}
    have con : D.Connected := two.deleteVerts_connected' u
    obtain ⟨h,hh⟩ := con.nonempty
    obtain ⟨hhv,hhu⟩ := Graph.mem_deleteVerts_singleton.mp hh
    apply Graph.Connected.of_hub (G := J) (u := h) (Graph.mem_deleteVerts_singleton_of_ne (G := S.augmentedGraph) (Or.inl hhv) hhu)
    intro v hv
    obtain ⟨hv',hvu⟩ := Graph.mem_deleteVerts_singleton.mp hv
    rcases hv' with old|⟨f,rfl⟩
    · obtain ⟨W,hW⟩ := con.reaches hh (Graph.mem_deleteVerts_singleton_of_ne old hvu)
      exact ⟨_,S.lift_old_walk_delete hW⟩
    · obtain ⟨i,j,hij⟩ := twoTips f
      have avail : ∃ k : FaceIncidenceVertex G a (z f), k.val ≠ u := by
        by_cases h : i.val = u
        · exact ⟨j,fun h' => hij (h.trans h'.symm)⟩
        · exact ⟨i,h⟩
      obtain ⟨k,hk⟩ := avail
      obtain ⟨W,hW⟩ := con.reaches hh (Graph.mem_deleteVerts_singleton_of_ne k.property.1 hk)
      have spoke : J.IsLink (.inr ⟨f,k⟩) k.val (S.faceCenter f) :=
        (Graph.deleteVerts_isLink _ _).mpr ⟨S.augmented_spoke f k,by simpa,by simpa⟩
      exact (show J.Reaches h k.val from ⟨_,S.lift_old_walk_delete hW⟩).trans (.of_isLink spoke)

end Q23.Repair.ActualFaceStarSystem
#print axioms Q23.Repair.ActualFaceStarSystem.augmented_simple
#print axioms Q23.Repair.ActualFaceStarSystem.augmented_twoConnected
