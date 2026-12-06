import RepairCombingCutEvenFrontier
import RepairCombingCutFrontierConnectivity

open Set
namespace Q23.Repair

/-- An even original frontier has no nonloop bridge: removing any
particular original edge leaves an actual simple alternate path between
its original endpoints. This uses an arbitrary cut in the frontier,
not a guessed route in the ambient graph. -/
theorem evenFrontier_alternate_path {G : FiniteMultigraph} (E : Finset G.Edge)
    (hE : ∀ v, frontierDegreeParity E v = 0) (e : G.Edge) (he : e ∈ E) :
    ∃ P : GraphPath G, P.start = G.src e ∧ P.finish = G.dst e ∧
      P.edgeSet ⊆ (↑E : Set G.Edge) \ {e} := by
  classical
  let V : Set G.Vertex := univ
  let R : Set G.Edge := (↑E : Set G.Edge) \ {e}
  let A := G.frontierConnectorGraph V R
  let wrap (x : G.Vertex) : V := ⟨x,mem_univ _⟩
  have hreach : A.Reachable (wrap (G.src e)) (wrap (G.dst e)) := by
    by_contra hne
    let side (x : G.Vertex) : Bool := decide (A.Reachable (wrap (G.src e)) (wrap x))
    have hs : side (G.src e) = true := decide_eq_true (SimpleGraph.Reachable.refl _)
    have ht : side (G.dst e) = false := decide_eq_false hne
    have heven := evenFrontier_crossing_parity E side hE
    have only : E.filter (fun f => side (G.src f) ≠ side (G.dst f)) = {e} := by
      ext f
      constructor
      · intro hf
        by_contra! hfe
        have hdiff : side (G.src f) ≠ side (G.dst f) := (Finset.mem_filter.mp hf).2
        have hmf : f ∈ R := ⟨(Finset.mem_filter.mp hf).1,
          fun hx => hfe (Finset.mem_singleton.mpr hx)⟩
        have hfne : wrap (G.src f) ≠ wrap (G.dst f) := by
          intro h
          exact hdiff (congrArg side (congrArg Subtype.val h))
        have haj : A.Adj (wrap (G.src f)) (wrap (G.dst f)) :=
          ⟨hfne,f,hmf,Or.inl ⟨rfl,rfl⟩⟩
        apply hdiff
        dsimp only [side]
        congr 1
        exact propext ⟨fun h => h.trans haj.reachable,fun h => h.trans haj.symm.reachable⟩
      · intro hf
        have : f = e := Finset.mem_singleton.mp hf
        subst f
        exact Finset.mem_filter.mpr ⟨he,by simp [hs,ht]⟩
    have hone := congrArg Finset.card only
    rw [hone] at heven
    have hc : ({e} : Finset G.Edge).card = 1 := Finset.card_singleton e
    have h1 : Even (1 : ℕ) := hc ▸ heven
    exact (by decide : ¬ Even (1 : ℕ)) h1
  obtain ⟨P,hS,hT,_,hP⟩ := G.frontierConnector_path V R _ _ hreach
  exact ⟨P,hS,hT,hP⟩

end Q23.Repair
#print axioms Q23.Repair.evenFrontier_alternate_path
