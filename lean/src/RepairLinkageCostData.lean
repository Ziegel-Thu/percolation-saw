import RepairNormalizationData

namespace Q23.Repair

/-- Endpoint pairing is retained path-by-path, up to reindexing and reversal. -/
def SameLinkagePairing {G : FiniteMultigraph} (L K : PathLinkage G) : Prop :=
  ∃ σ : Fin L.count ≃ Fin K.count, ∀ i,
    ((L.path i).start = (K.path (σ i)).start ∧ (L.path i).finish = (K.path (σ i)).finish) ∨
    ((L.path i).start = (K.path (σ i)).finish ∧ (L.path i).finish = (K.path (σ i)).start)

noncomputable def linkageOffCircleCost {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {n : ℕ} (C : NestedJordanCycles D n)
    (L : PathLinkage G) : ℕ := by
  classical
  letI : Fintype G.Edge := inferInstanceAs (Fintype (Fin G.edgeCount))
  exact (Finset.univ.filter (fun e => (∃ i, e ∈ (L.path i).edgeSet) ∧
    e ∉ nestedCircleEdges C)).card

def CheapestPairedLinkage {G : FiniteMultigraph} {D : LocalDiskEmbedding G}
    {n : ℕ} (C : NestedJordanCycles D n) (L : PathLinkage G) : Prop :=
  ∀ K : PathLinkage G, SameLinkagePairing L K →
    linkageOffCircleCost C L ≤ linkageOffCircleCost C K

end Q23.Repair
