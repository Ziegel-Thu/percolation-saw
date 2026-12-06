import RepairPlane

namespace Q23.Repair
/-! A simple path closed by a fresh edge gives the cycle used in normalization. -/

private theorem path_closure_edge_injective {G : FiniteMultigraph} (p : GraphPath G) :
    Function.Injective p.edge := by
  intro a b hab
  have ha := p.incidence a
  have hb := p.incidence b
  rw [← hab] at hb
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · have h1 := congrArg Fin.val (p.vertex_injective (ha1.symm.trans hb1))
    have h2 := congrArg Fin.val (p.vertex_injective (ha2.symm.trans hb2))
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · apply Fin.ext
    have h := p.vertex_injective (ha1.symm.trans hb1)
    simpa using congrArg Fin.val h

/-- Close a nonempty simple path by a new edge joining its endpoints, retaining
exactly the old vertices and adding precisely the new edge. Positive length
and vertex injectivity already imply that the endpoints are distinct. -/
theorem graphCycle_of_path_and_edge {G : FiniteMultigraph} (p : GraphPath G)
    (hp : 0 < p.length) (e : G.Edge)
    (hi : G.Incident e p.finish p.start) (he : e ∉ p.edgeSet) :
    ∃ c : GraphCycle G, c.vertexSet = p.vertexSet ∧
      c.edgeSet = insert e p.edgeSet := by
  let E : Fin (p.length + 1) → G.Edge := Fin.lastCases e p.edge
  have einj : Function.Injective E := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;>
      refine Fin.lastCases ?_ (fun b => ?_) j
    · intro _
      rfl
    · intro h
      have h' : e = p.edge b := by simpa [E] using h
      exact (he ⟨b, h'.symm⟩).elim
    · intro h
      have h' : p.edge a = e := by simpa [E] using h
      exact (he ⟨a, h'⟩).elim
    · intro h
      have h' : p.edge a = p.edge b := by simpa [E] using h
      exact congrArg Fin.castSucc (path_closure_edge_injective p h')
  let c : GraphCycle G :=
    { length := p.length + 1
      length_ge_two := by omega
      vertex := p.vertex
      edge := E
      vertex_injective := p.vertex_injective
      edge_injective := einj
      incidence := by
        intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · have hn : cycleNext (p.length + 1) (by omega) (Fin.last p.length) = 0 := by
            apply Fin.ext
            change (p.length + 1) % (p.length + 1) = 0
            exact Nat.mod_self _
          rw [hn]
          simpa [E, GraphPath.finish, GraphPath.start] using hi
        · have hn : cycleNext (p.length + 1) (by omega) a.castSucc = a.succ := by
            apply Fin.ext
            change (a.val + 1) % (p.length + 1) = a.val + 1
            exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
          rw [hn]
          simpa [E] using p.incidence a }
  refine ⟨c, rfl, ?_⟩
  ext f
  change (∃ i, E i = f) ↔ f ∈ insert e p.edgeSet
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨i, h⟩
    refine Fin.lastCases ?_ (fun a => ?_) i h
    · intro h
      left
      simpa [E] using h.symm
    · intro h
      right
      exact ⟨a, by simpa [E] using h⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨Fin.last _, by simp [E]⟩
    · exact ⟨i.castSucc, by simpa [E] using hi⟩

#print axioms graphCycle_of_path_and_edge
end Q23.Repair
