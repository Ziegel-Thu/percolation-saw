import RepairAnnularWorkFrameHorizontalArcsSpec

open Set
namespace Q23.Repair.CombingSwitch
section
variable {G : FiniteMultigraph}

/-- An edge of the circle cannot change sides of a pair of cut vertices
without having a cut vertex as an endpoint. -/
private theorem cycle_adjacent_between {n : ℕ} {hn : 0 < n} {l h k : Fin n}
    (hkl : k ≠ l) (hkh : k ≠ h)
    (hsl : cycleNext n hn k ≠ l) (hsh : cycleNext n hn k ≠ h) :
    (l < k ∧ k < h) ↔ (l < cycleNext n hn k ∧ cycleNext n hn k < h) := by
  have neq (i j : Fin n) (hyp : i ≠ j) : i.val ≠ j.val :=
    fun z => hyp (Fin.ext z)
  have kl := neq _ _ hkl
  have kh := neq _ _ hkh
  have sl := neq _ _ hsl
  have sh := neq _ _ hsh
  change (l.val < k.val ∧ k.val < h.val) ↔
    (l.val < (k.val+1)%n ∧ (k.val+1)%n < h.val)
  change (k.val+1)%n ≠ l.val at sl
  change (k.val+1)%n ≠ h.val at sh
  by_cases e : k.val+1 < n
  · rw [Nat.mod_eq_of_lt e] at sl sh ⊢
    omega
  · have ee : k.val+1 = n := by omega
    rw [ee,Nat.mod_self] at sl sh ⊢
    omega

private theorem along_path (P : GraphPath G) (B : G.Vertex → Prop)
    (step : ∀ i : Fin P.length, B (P.vertex i.castSucc) ↔ B (P.vertex i.succ)) :
    ∀ i : Fin (P.length+1), B (P.vertex i) ↔ B P.start := by
  have H : ∀ n (hn : n < P.length+1), B (P.vertex ⟨n,hn⟩) ↔ B P.start := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      exact (step ⟨n,by omega⟩).symm.trans (ih (by omega))
  exact fun i => H i.val i.isLt

/-- A contact path on a circle, missing the two cut vertices, lies on one
side of that pair. A representative on the complementary side certifies
that the whole contact misses the raw open arc. -/
theorem contact_path_avoids_forward_interval (C : GraphCycle G) (P : GraphPath G)
    (l h t : Fin C.length) (edge_sub : P.edgeSet ⊆ C.edgeSet)
    (hl : C.vertex l ∉ P.vertexSet) (hh : C.vertex h ∉ P.vertexSet)
    (ht : C.vertex t ∈ P.vertexSet) (hout : ¬ (l < t ∧ t < h)) :
    ∀ k : Fin C.length, l < k → k < h → C.vertex k ∉ P.vertexSet := by
  let B (v : G.Vertex) := ∃ k : Fin C.length, C.vertex k = v ∧ l < k ∧ k < h
  have iff (k : Fin C.length) : B (C.vertex k) ↔ l < k ∧ k < h := by
    constructor
    · rintro ⟨j,hj,hi,hj'⟩
      have eq := C.vertex_injective hj
      simpa [eq] using And.intro hi hj'
    · exact fun H => ⟨k,rfl,H⟩
  have step (i : Fin P.length) : B (P.vertex i.castSucc) ↔ B (P.vertex i.succ) := by
    obtain ⟨j,he⟩ := edge_sub (show P.edge i ∈ P.edgeSet from ⟨i,rfl⟩)
    have hp := P.incidence i
    rw [← he] at hp
    let u := cycleNext C.length (by have := C.length_ge_two; omega) j
    have hc : G.Incident (C.edge j) (C.vertex j) (C.vertex u) := C.incidence j
    have eq : (C.vertex j = P.vertex i.castSucc ∧ C.vertex u = P.vertex i.succ) ∨
        (C.vertex j = P.vertex i.succ ∧ C.vertex u = P.vertex i.castSucc) := by
      rcases hc with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hp with ⟨c,d⟩ | ⟨c,d⟩
      · exact Or.inl ⟨a.symm.trans c,b.symm.trans d⟩
      · exact Or.inr ⟨a.symm.trans c,b.symm.trans d⟩
      · exact Or.inr ⟨b.symm.trans d,a.symm.trans c⟩
      · exact Or.inl ⟨b.symm.trans d,a.symm.trans c⟩
    have hj : C.vertex j ∈ P.vertexSet := by
      rcases eq with H|H <;> exact ⟨_,H.1.symm⟩
    have hu : C.vertex u ∈ P.vertexSet := by
      rcases eq with H|H <;> exact ⟨_,H.2.symm⟩
    have side : B (C.vertex j) ↔ B (C.vertex u) := by
      rw [iff,iff]
      exact cycle_adjacent_between
        (fun H => hl (H ▸ hj)) (fun H => hh (H ▸ hj))
        (fun H => hl (H ▸ hu)) (fun H => hh (H ▸ hu))
    rcases eq with H|H
    · rwa [H.1,H.2] at side
    · rw [H.1,H.2] at side
      exact side.symm
  intro k hlk hkh hk
  obtain ⟨i,hi⟩ := hk
  obtain ⟨j,hj⟩ := ht
  have m : B (P.vertex i) := ⟨k,hi.symm,hlk,hkh⟩
  have w := (along_path P B step j).2 ((along_path P B step i).1 m)
  rw [hj] at w
  exact hout ((iff t).1 w)

end
end Q23.Repair.CombingSwitch
#print axioms Q23.Repair.CombingSwitch.contact_path_avoids_forward_interval
