import RepairCombingCutFiniteArcGraph

open Set SimpleGraph Schoenflies
namespace Q23.Repair
local notation "eucl" => Q23.External.planeHomeomorph

namespace ArcGraphSystem.FiniteModel
variable {V B : Type*} {S : ArcGraphSystem V B} (M : S.FiniteModel)

def adjacency : SimpleGraph M.G.Vertex where
  Adj u v := u ≠ v ∧ ∃ e : M.G.Edge, M.G.Incident e u v
  symm := by
    constructor
    rintro u v ⟨ne,e,h|h⟩
    · exact ⟨ne.symm,e,Or.inr h⟩
    · exact ⟨ne.symm,e,Or.inl h⟩
  loopless.irrefl := fun _ h => h.1 rfl

theorem label_link_iff (u v : M.G.Vertex) :
    (∃ f : M.G.Edge, M.G.Incident f u v) ↔
    ∃ e : B, (S.src e = M.vertexLabel u ∧ S.dst e = M.vertexLabel v) ∨
      (S.src e = M.vertexLabel v ∧ S.dst e = M.vertexLabel u) := by
  constructor
  · rintro ⟨f,h|h⟩
    · exact ⟨M.edgeLabel f,Or.inl ⟨(M.source f).symm.trans (congrArg M.vertexLabel h.1),
        (M.target f).symm.trans (congrArg M.vertexLabel h.2)⟩⟩
    · exact ⟨M.edgeLabel f,Or.inr ⟨(M.source f).symm.trans (congrArg M.vertexLabel h.1),
        (M.target f).symm.trans (congrArg M.vertexLabel h.2)⟩⟩
  · rintro ⟨e,h⟩
    obtain ⟨f,rfl⟩ := M.edgeLabel.surjective e
    refine ⟨f,h.imp ?_ ?_⟩
    · exact fun h => ⟨M.vertexLabel.injective ((M.source f).trans h.1),
        M.vertexLabel.injective ((M.target f).trans h.2)⟩
    · exact fun h => ⟨M.vertexLabel.injective ((M.source f).trans h.1),
        M.vertexLabel.injective ((M.target f).trans h.2)⟩

theorem is_simple (noLoop : ∀ e, S.src e ≠ S.dst e)
    (uniq : ∀ e f, (S.src e = S.src f ∧ S.dst e = S.dst f) ∨
      (S.src e = S.dst f ∧ S.dst e = S.src f) → e = f) :
    SimpleFiniteGraph M.G := by
  refine ⟨?_,?_⟩
  · intro e h
    exact noLoop _ ((M.source e).symm.trans (h ▸ M.target e))
  · intro e f h
    apply M.edgeLabel.injective
    apply uniq
    rcases h with h|h
    · exact Or.inl ⟨(M.source e).symm.trans ((congrArg M.vertexLabel h.1).trans (M.source f)),
        (M.target e).symm.trans ((congrArg M.vertexLabel h.2).trans (M.target f))⟩
    · exact Or.inr ⟨(M.source e).symm.trans ((congrArg M.vertexLabel h.1).trans (M.target f)),
        (M.target e).symm.trans ((congrArg M.vertexLabel h.2).trans (M.source f))⟩

end ArcGraphSystem.FiniteModel

namespace DrawnBandCapFans
variable {V : Type*} {H : SimpleGraph V} {P : PlanePolylineLabelling H}
variable {s t : V} {p : H.Walk s s} {q : H.Walk t t} {D B : JordanDisk}
variable (A : DrawnBandCapFans P p q D B) (R : PolylineEmbedded P)
variable (nest : D.closedDisk ⊆ B.openDisk)
local notation "BV" => P.BandVertex B D
local notation "BE" => P.CappedBandEdge B D p q
local notation "C" => P.cappedBandGraph B D (setOf fun v => v ∈ p.support) (setOf fun v => v ∈ q.support)

noncomputable def finiteCappedBand [Finite V] :
    (A.realCappedBand R nest).FiniteModel := by
  classical
  letI : Finite (Sym2 V) := Finite.of_surjective (fun xy : V × V => s(xy.1,xy.2))
    (fun e => ⟨e.out,by
      change s(e.out.1,e.out.2) = e
      rw [Sym2.mk,e.out_eq]⟩)
  letI : Finite BV := inferInstanceAs (Finite {v : V // eucl (P.point v) ∈ closedAnnulus B D})
  exact ArcGraphSystem.finiteModel (A.realCappedBand R nest)

theorem finiteCappedBand_simple [Finite V] :
    SimpleFiniteGraph (A.finiteCappedBand R nest).G :=
  (A.finiteCappedBand R nest).is_simple (A.edge_noloop R) (A.edge_unique_of_endpoints R)

noncomputable def liftVertex : V ⊕ Bool → BV ⊕ Bool := by
  classical
  exact fun
    | .inl x => if h : eucl (P.point x) ∈ closedAnnulus B D then .inl ⟨x,h⟩ else .inr false
    | .inr c => .inr c

theorem liftVertex_left (x : BV) : liftVertex (.inl x.val : V ⊕ Bool) = (.inl x : BV ⊕ Bool) := by
  classical
  change (if h : eucl (P.point x.val) ∈ closedAnnulus B D then _ else _) = _
  rw [dif_pos x.property]
  rfl

include A R in
private theorem ends_active {x y : V ⊕ Bool} (h : (C).Adj x y) :
    forgetActive (liftVertex x : BV ⊕ Bool) = x ∧
    forgetActive (liftVertex y : BV ⊕ Bool) = y := by
  rcases x with u|c <;> rcases y with v|d
  · have h' : (P.closedBandGraph B D).Adj u v := h
    have hu : eucl (P.point u) ∈ closedAnnulus B D :=
      h'.2 ⟨_,(R.arc h'.1).left_mem,rfl⟩
    have hv : eucl (P.point v) ∈ closedAnnulus B D :=
      h'.2 ⟨_,(R.arc h'.1).right_mem,rfl⟩
    exact ⟨congrArg forgetActive (liftVertex_left (⟨u,hu⟩ : BV)),
      congrArg forgetActive (liftVertex_left (⟨v,hv⟩ : BV))⟩
  · let z : {x : V // x ∈ PlanePolylineLabelling.capSupport p q d} := ⟨u,h⟩
    have hu := A.capTip_mem_band d z
    exact ⟨congrArg forgetActive (liftVertex_left (⟨u,hu⟩ : BV)),rfl⟩
  · let z : {x : V // x ∈ PlanePolylineLabelling.capSupport p q c} := ⟨v,h⟩
    have hv := A.capTip_mem_band c z
    exact ⟨rfl,congrArg forgetActive (liftVertex_left (⟨v,hv⟩ : BV))⟩
  · exact h.elim

/-- Every radius walk in the combinatorial cap graph maps, without a
single extra step, to the Fin-indexed graph of the real drawing. -/
noncomputable def cappedWalkHom [Finite V] :
    (C) →g (A.finiteCappedBand R nest).adjacency := by
  let M := A.finiteCappedBand R nest
  refine ⟨fun x => M.vertexLabel.symm (liftVertex x),?_⟩
  intro x y h
  have ep := A.ends_active R h
  have near := (A.cappedAdj_iff_endpoints R (liftVertex x) (liftVertex y)).mp
    (by rwa [ep.1,ep.2])
  constructor
  · intro he
    have e := M.vertexLabel.symm.injective he
    exact h.ne (ep.1.symm.trans ((congrArg (fun z : BV ⊕ Bool => forgetActive z) e).trans ep.2))
  · apply (M.label_link_iff _ _).mpr
    simpa only [Equiv.apply_symm_apply,realCappedBand] using near

theorem finiteCappedWalk_lengths [Finite V] {x y : V ⊕ Bool} (w : (C).Walk x y) :
    ∃ q : (A.finiteCappedBand R nest).adjacency.Walk
      ((A.finiteCappedBand R nest).vertexLabel.symm (liftVertex x))
      ((A.finiteCappedBand R nest).vertexLabel.symm (liftVertex y)), q.length = w.length :=
  ⟨w.map (A.cappedWalkHom R nest),Walk.length_map _ _⟩

end DrawnBandCapFans
end Q23.Repair
#print axioms Q23.Repair.DrawnBandCapFans.finiteCappedBand_simple
#print axioms Q23.Repair.DrawnBandCapFans.finiteCappedWalk_lengths
