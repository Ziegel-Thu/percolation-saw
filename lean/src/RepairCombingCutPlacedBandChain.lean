import RepairCombingCutGlueAt

open Set
namespace Q23.Repair

/-- A finite segment of a genuine band chain, with independently
named entry and exit bags. Geometry may certify that overlap with its
next segment is exactly the actual shared seam. -/
structure PlacedBandChain (G : FiniteMultigraph) (cap : ℕ) where
  E : Set G.Edge
  scope : Set G.Vertex
  entry : Set G.Vertex
  exit : Set G.Vertex
  J : Type
  ord : PartialOrder J
  P : @PlacedBandBags G E cap J ord
  last : J
  inScope : ∀ j v, v ∈ P.bag j → v ∈ scope
  covers : ∀ v ∈ scope, {j | v ∈ P.bag j}.Nonempty
  hasEntry : ∀ v ∈ entry, v ∈ P.bag P.root.root
  hasExit : ∀ v ∈ exit, v ∈ P.bag last

namespace PlacedBandChain
variable {G : FiniteMultigraph} {cap : ℕ} (A B : PlacedBandChain G cap)

/-- Attach the next segment at the verified exit, not at the first
root of the whole preceding chain. The width is not increased. -/
def append (overlap : A.scope ∩ B.scope ⊆ A.exit ∩ B.entry) :
    PlacedBandChain G cap := by
  letI := A.ord
  letI := B.ord
  let Q := A.P.joinAt B.P A.last (fun v ⟨j,hj⟩ ⟨k,hk⟩ => by
    have h := overlap (show v ∈ A.scope ∩ B.scope from ⟨A.inScope j v hj,B.inScope k v hk⟩)
    exact ⟨A.hasExit v h.1,B.hasEntry v h.2⟩)
  refine ⟨A.E ∪ B.E,A.scope ∪ B.scope,A.entry,B.exit,_,inferInstance,Q,
    .right B.last,?_,?_,?_,?_⟩
  · intro j v hv
    cases j with
    | left j => exact Or.inl (A.inScope j v hv)
    | right j => exact Or.inr (B.inScope j v hv)
  · intro v h
    rcases h with h|h
    · obtain ⟨j,hj⟩ := A.covers v h
      exact ⟨.left j,hj⟩
    · obtain ⟨j,hj⟩ := B.covers v h
      exact ⟨.right j,hj⟩
  · exact A.hasEntry
  · exact B.hasExit

theorem append_fields (overlap : A.scope ∩ B.scope ⊆ A.exit ∩ B.entry) :
    (A.append B overlap).E = A.E ∪ B.E ∧
    (A.append B overlap).scope = A.scope ∪ B.scope ∧
    (A.append B overlap).entry = A.entry ∧
    (A.append B overlap).exit = B.exit := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem complete (hE : A.E = univ) (hV : A.scope = univ) :
    ∃ (J : Type) (ord : PartialOrder J), Nonempty (@AnnularSectionBags G cap J ord) := by
  letI := A.ord
  exact ⟨A.J,A.ord,⟨A.P.toAnnular hE (fun v => A.covers v (hV.symm ▸ mem_univ v))⟩⟩

end PlacedBandChain
end Q23.Repair
#print axioms Q23.Repair.PlacedBandChain.append
#print axioms Q23.Repair.PlacedBandChain.complete
