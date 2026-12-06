import RepairCombingCutOneCapArcSystem

open Set SimpleGraph Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

namespace DrawnTerminalCapFan
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable {u : V} {p : H.Walk u u} {D : JordanDisk} {keep : Bool}
variable (A : DrawnTerminalCapFan P p D keep) (R : PolylineEmbedded P)

abbrev SideVertex (P : PlanePolylineLabelling H) (D : JordanDisk) (c : Bool) :=
  {x : V // eucl (P.point x) ∈ D.closedSide c}

local notation "U' " => SideVertex P D keep
local notation "J' " => P.closedSideGraph D keep
local notation "T' " => {x : V // x ∈ p.support}

def sideEnds {x y : V} (h : (J').Adj x y) : x ∈ {z | eucl (P.point z) ∈ D.closedSide keep} ∧
    y ∈ {z | eucl (P.point z) ∈ D.closedSide keep} :=
  ⟨h.2 ⟨_,(R.arc h.1).left_mem,rfl⟩,h.2 ⟨_,(R.arc h.1).right_mem,rfl⟩⟩

noncomputable def oldSystem : ArcGraphSystem U' (J').edgeSet :=
  R.restrictedArcSystem (H' := P.closedSideGraph D keep) (fun _ _ h => h.1) _ (fun {_ _} h => sideEnds R h)

def tipInSide : T' ↪ U' := by
  refine ⟨fun x => ⟨x.val,?_⟩,fun _ _ eq => Subtype.ext (congrArg (fun y : U' => y.val) eq)⟩
  have h := (A.meets_retained x intervalOne).mpr rfl
  rwa [A.spokes.finish] at h

theorem cap_center_off : A.spokes.center ∉ D.closedSide keep := by
  have h := A.spokes.center_mem
  cases keep
  · exact fun hc => hc h
  · exact h

/-- Exact finite topology of a terminal half-band with its one cap. -/
noncomputable def arcSystem : ArcGraphSystem (U' ⊕ Unit) ((J').edgeSet ⊕ T') :=
  (oldSystem R).withOneDrawnCap A.tipInSide A.spokes (fun x => x.property)
    (fun e => (show (J').Adj e.val.out.1 e.val.out.2 by
      rw [← SimpleGraph.mem_edgeSet,Sym2.mk,e.val.out_eq]; exact e.property).2)
    A.cap_center_off A.meets_retained

variable [Finite V]
noncomputable def finiteModel := (A.arcSystem R).finiteModel

theorem finiteModel_simple : SimpleFiniteGraph (A.finiteModel R).G := by
  unfold finiteModel arcSystem
  apply ArcGraphSystem.withOneDrawnCap_simple
  · intro e h
    have ha : (J').Adj e.val.out.1 e.val.out.2 := by
      rw [← SimpleGraph.mem_edgeSet,Sym2.mk,e.val.out_eq]; exact e.property
    exact ha.ne (congrArg Subtype.val h)
  · intro e g h
    apply Subtype.ext
    rw [← e.val.out_eq,← g.val.out_eq]
    exact Sym2.eq_iff.mpr (h.imp
      (fun h => ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
      (fun h => ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩))

noncomputable def oldVertex (x : U') : (A.finiteModel R).G.Vertex :=
  (A.finiteModel R).vertexLabel.symm (.inl x)

noncomputable def capVertex : (A.finiteModel R).G.Vertex :=
  (A.finiteModel R).vertexLabel.symm (.inr ())

theorem old_cap_ne (x : U') : A.oldVertex R x ≠ A.capVertex R := by
  intro h
  have he := congrArg (A.finiteModel R).vertexLabel h
  simp [oldVertex,capVertex] at he

theorem old_adj (x y : U') :
    (A.finiteModel R).adjacency.Adj (A.oldVertex R x) (A.oldVertex R y) ↔ (J').Adj x.val y.val := by
  let M := A.finiteModel R
  rw [show (A.finiteModel R).adjacency.Adj (A.oldVertex R x) (A.oldVertex R y) ↔
    A.oldVertex R x ≠ A.oldVertex R y ∧ (∃ f : M.G.Edge, M.G.Incident f (A.oldVertex R x) (A.oldVertex R y)) from Iff.rfl,
    M.label_link_iff]
  have vx : M.vertexLabel (A.oldVertex R x) = Sum.inl x := M.vertexLabel.apply_symm_apply _
  have vy : M.vertexLabel (A.oldVertex R y) = Sum.inl y := M.vertexLabel.apply_symm_apply _
  rw [vx,vy]
  constructor
  · rintro ⟨_,e,he⟩
    cases e with
    | inl e =>
      have A' : (J').Adj e.val.out.1 e.val.out.2 := by
        rw [← SimpleGraph.mem_edgeSet,Sym2.mk,e.val.out_eq]; exact e.property
      rcases he with h|h
      · exact (congrArg Subtype.val (Sum.inl.inj h.1)) ▸
          (congrArg Subtype.val (Sum.inl.inj h.2)) ▸ A'
      · exact (congrArg Subtype.val (Sum.inl.inj h.2)) ▸
          (congrArg Subtype.val (Sum.inl.inj h.1)) ▸ A'.symm
    | inr i =>
      rcases he with h|h <;> cases h.1
  · intro h
    have ne : A.oldVertex R x ≠ A.oldVertex R y := fun h' =>
      h.ne (congrArg Subtype.val (Sum.inl.inj (vx.symm.trans
        ((congrArg M.vertexLabel h').trans vy))))
    let e : (J').edgeSet := ⟨s(x.val,y.val),h⟩
    have he := Sym2.eq_iff.mp e.val.out_eq
    exact ⟨ne,.inl e,he.imp
      (fun g => ⟨congrArg Sum.inl (Subtype.ext g.1),congrArg Sum.inl (Subtype.ext g.2)⟩)
      (fun g => ⟨congrArg Sum.inl (Subtype.ext g.1),congrArg Sum.inl (Subtype.ext g.2)⟩)⟩

theorem cap_adj (x : U') (hx : x.val ∈ p.support) :
    (A.finiteModel R).adjacency.Adj (A.oldVertex R x) (A.capVertex R) := by
  let M := A.finiteModel R
  refine ⟨A.old_cap_ne R x,(M.label_link_iff _ _).mpr ?_⟩
  exact ⟨.inr ⟨x.val,hx⟩,Or.inr
    ⟨(M.vertexLabel.apply_symm_apply (.inr ())).symm,(M.vertexLabel.apply_symm_apply (.inl x)).symm⟩⟩

noncomputable def lift (x : V) : (A.finiteModel R).G.Vertex := by
  classical
  exact if h : eucl (P.point x) ∈ D.closedSide keep then
    A.oldVertex R ⟨x,h⟩ else A.capVertex R

theorem lift_old (x : U') : A.lift R x.val = A.oldVertex R x := by
  classical
  exact dif_pos x.property

noncomputable def sideToModel : J' →g (A.finiteModel R).adjacency where
  toFun := A.lift R
  map_rel' := by
    intro x y h
    obtain ⟨hx,hy⟩ := sideEnds R h
    change (A.finiteModel R).adjacency.Adj (A.lift R x) (A.lift R y)
    rw [show A.lift R x = A.oldVertex R ⟨x,hx⟩ from A.lift_old R ⟨x,hx⟩, 
      show A.lift R y = A.oldVertex R ⟨y,hy⟩ from A.lift_old R ⟨y,hy⟩]
    exact (A.old_adj R ⟨x,hx⟩ ⟨y,hy⟩).mpr h

end DrawnTerminalCapFan
end Q23.Repair
#print axioms Q23.Repair.DrawnTerminalCapFan.finiteModel_simple
#print axioms Q23.Repair.DrawnTerminalCapFan.old_adj
#print axioms Q23.Repair.DrawnTerminalCapFan.cap_adj
#print axioms Q23.Repair.DrawnTerminalCapFan.sideToModel
