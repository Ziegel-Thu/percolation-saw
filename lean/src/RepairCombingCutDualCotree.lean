import RepairCombingCutEvenFrontierPaths

open Set SimpleGraph
namespace Q23.Repair

variable {F : Type*} {G : FiniteMultigraph}
local instance (G : FiniteMultigraph) : Fintype G.Edge :=
  inferInstanceAs (Fintype (Fin G.edgeCount))

/-- Every edge retains its original identifier and has a left and a
right incident abstract face. Bridge edges may have equal face ends. -/
def dualSelectedGraph (left right : G.Edge → F) (S : Set G.Edge) : SimpleGraph F where
  Adj x y := x ≠ y ∧ ∃ e ∈ S,
    (x = left e ∧ y = right e) ∨ (x = right e ∧ y = left e)
  symm := by
    constructor
    rintro x y ⟨hn,e,he,h⟩
    exact ⟨hn.symm,e,he,h.elim (fun h=>Or.inr h.symm) (fun h=>Or.inl h.symm)⟩
  loopless.irrefl := fun _ h => h.1 rfl

/-- Connectivity of the complementary dual: a hypothetical dual
component cut yields a nonempty even primal frontier wholly in the
primal tree. Removing one frontier edge then gives an alternate actual
primal path using tree edges only, contradicting that edge's bridge
certificate. No claim about the size or realizability of the planar
face data is part of this implication. -/
theorem dual_complement_reachable
    (left right : G.Edge → F) (T : Set G.Edge)
    (full : ∀ f g, (dualSelectedGraph left right univ).Reachable f g)
    (even_at_vertices : ∀ side : F → Bool, ∀ v,
      frontierDegreeParity (Finset.univ.filter (fun e => side (left e) ≠ side (right e))) v = 0)
    (tree_bridge : ∀ e ∈ T, ∀ P : GraphPath G, P.start = G.src e → P.finish = G.dst e →
      ¬ P.edgeSet ⊆ T \ {e}) :
    ∀ f g, (dualSelectedGraph left right Tᶜ).Reachable f g := by
  classical
  intro f g
  let A := dualSelectedGraph left right Tᶜ
  by_contra! h
  let side (q : F) : Bool := decide (A.Reachable f q)
  have hf : side f = true := decide_eq_true (SimpleGraph.Reachable.refl _)
  have hg : side g = false := decide_eq_false h
  let E := Finset.univ.filter (fun e => side (left e) ≠ side (right e))
  have hE : ∀ e ∈ E, e ∈ T := by
    intro e he
    by_contra! hn
    have hh := (Finset.mem_filter.mp he).2
    have hn' : left e ≠ right e := fun h' => hh (congrArg side h')
    have ha : A.Adj (left e) (right e) := ⟨hn',e,hn,Or.inl ⟨rfl,rfl⟩⟩
    apply hh
    dsimp only [side]
    congr 1
    exact propext ⟨fun h' => h'.trans ha.reachable, fun h' => h'.trans ha.symm.reachable⟩
  have hne : E.Nonempty := by
    by_contra! hEmpty
    have same (e : G.Edge) : side (left e) = side (right e) := by
      by_contra! hdiff
      have hm : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdiff⟩
      simpa only [hEmpty,Finset.notMem_empty] using hm
    have aux : ∀ {x y}, (dualSelectedGraph left right univ).Walk x y → side x = side y := by
      intro x y w
      induction w with
      | nil => rfl
      | @cons u v w e p ih =>
        obtain ⟨_,k,_,h'⟩ := e
        rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (same k).trans ih
        · exact (same k).symm.trans ih
    obtain ⟨P⟩ := full f g
    have : true = false := hf.symm.trans ((aux P).trans hg)
    cases this
  obtain ⟨e,he⟩ := hne
  obtain ⟨P,hs,ht,hP⟩ := evenFrontier_alternate_path E (even_at_vertices side) e he
  exact tree_bridge e (hE e he) P hs ht
    (fun _ hp => ⟨hE _ (hP hp).1,(hP hp).2⟩)

end Q23.Repair
#print axioms Q23.Repair.dual_complement_reachable
