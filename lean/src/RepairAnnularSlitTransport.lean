import RepairAnnularSlitLatticeOrder

open Set
namespace Q23.Repair.AnnularSlit

/-- Transfer an actual finite path in the labelled, slit subgraph to a
canonical cylinder walk. Its entire support still consists of original
path vertices; no new graph incidence enters during this transfer. -/
theorem labeled_path_to_slit_walk {G : FiniteMultigraph} {m s h k : ℕ}
    (hs : 2 ≤ s) (label : G.Vertex → Fin m × Fin s) (P : GraphPath G)
    (hsurv : ∀ x ∈ P.vertexSet, survives h k (label x))
    (hadj : ∀ i : Fin P.length, cylinderAdjacent (label (P.vertex i.castSucc)) (label (P.vertex i.succ))) :
    ∃ W : (slitGraph h k hs).Walk
      (⟨label P.start,hsurv _ ⟨0,rfl⟩⟩ : SlitVertex m s h k)
      ⟨label P.finish,hsurv _ ⟨Fin.last _,rfl⟩⟩,
      ∀ z ∈ W.support, ∃ x ∈ P.vertexSet, label x = z.val := by
  let vert (i : Fin (P.length+1)) : SlitVertex m s h k := ⟨label (P.vertex i),hsurv _ ⟨i,rfl⟩⟩
  have hh (i : Fin (P.length+1)) :
      ∃ W : (slitGraph h k hs).Walk (vert 0) (vert i),
        ∀ z ∈ W.support, ∃ x ∈ P.vertexSet, label x = z.val := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨.nil,?_⟩
      intro z hz
      have he : z = vert 0 := by simpa using hz
      exact ⟨P.vertex 0,⟨0,rfl⟩,he.symm ▸ rfl⟩
    | succ i ih =>
      obtain ⟨W,hW⟩ := ih
      have ha : (slitGraph h k hs).Adj (vert i.castSucc) (vert i.succ) := hadj i
      refine ⟨W.append (.cons ha .nil),?_⟩
      intro z hz
      rcases (SimpleGraph.Walk.mem_support_append_iff W (.cons ha .nil)).mp hz with hz | hz
      · exact hW _ hz
      · change z ∈ [vert i.castSucc,vert i.succ] at hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with he | he
        · exact ⟨P.vertex i.castSucc,⟨i.castSucc,rfl⟩,he.symm ▸ rfl⟩
        · exact ⟨P.vertex i.succ,⟨i.succ,rfl⟩,he.symm ▸ rfl⟩
  exact hh (Fin.last P.length)

/-- Bridge for the actual strict-edge Menger paths once the contraction has
supplied canonical coordinates. Hypotheses are checked on every actual path
vertex/edge and endpoint. No order or permutation is assumed for the output
paths. The conclusion fixes the entire returned tail permutation. -/
theorem labeled_paths_force_prescribed_pairing {G : FiniteMultigraph} {m s h n : ℕ}
    (hs : 2 ≤ s) (k : Fin s) (hh₀ : 0 < h) (hh₁ : h < m-1)
    (label : G.Vertex ↪ Fin m × Fin s)
    (a b : Fin n → G.Vertex) (out : Fin n ≃ Fin n) (P : Fin n → GraphPath G)
    (hP : ∀ i, (P i).start = a i ∧ (P i).finish = b (out i))
    (hsurv : ∀ i x, x ∈ (P i).vertexSet → survives h k.val (label x))
    (hadj : ∀ i (j : Fin (P i).length), cylinderAdjacent
      (label ((P i).vertex j.castSucc)) (label ((P i).vertex j.succ)))
    (ha : ∀ i, (label (a i)).1.val = 0)
    (hb : ∀ i, (label (b i)).1.val = m-1)
    (haOrd : StrictMono (fun i => (label (a i)).2.val))
    (hbOrd : StrictMono (fun i => cycleForwardDistance s k (label (b i)).2))
    (hD : ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet) :
    ∀ i, out i = i := by
  have haS (i) : survives h k.val (label (a i)) :=
    (hP i).1 ▸ hsurv i _ ⟨0,rfl⟩
  have hbS (j) : survives h k.val (label (b j)) := by
    let i := out.symm j
    have he : (P i).finish = b j := (hP i).2.trans (congrArg b (out.apply_symm_apply j))
    exact he ▸ hsurv i _ ⟨Fin.last _,rfl⟩
  let a' (i) : SlitVertex m s h k.val := ⟨label (a i),haS i⟩
  let b' (i) : SlitVertex m s h k.val := ⟨label (b i),hbS i⟩
  have hW (i) : ∃ W : (slitGraph h k.val hs).Walk (a' i) (b' (out i)),
      ∀ z ∈ W.support, ∃ x ∈ (P i).vertexSet, label x = z.val := by
    obtain ⟨W,hW⟩ := labeled_path_to_slit_walk hs label (P i) (hsurv i) (hadj i)
    have he : (⟨label (P i).start,hsurv i _ ⟨0,rfl⟩⟩ : SlitVertex m s h k.val) = a' i :=
      Subtype.ext (congrArg label (hP i).1)
    have hf : (⟨label (P i).finish,hsurv i _ ⟨Fin.last _,rfl⟩⟩ : SlitVertex m s h k.val) = b' (out i) :=
      Subtype.ext (congrArg label (hP i).2)
    exact ⟨W.copy he hf,fun z hz => hW z (by simpa only [SimpleGraph.Walk.support_copy] using hz)⟩
  choose W hWs using hW
  apply slit_forces_prescribed_finite_pairing hs k hh₀ hh₁ a' b' out W ha hb haOrd hbOrd
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro z hzi hzj
  obtain ⟨x,hx,hx'⟩ := hWs i z hzi
  obtain ⟨y,hy,hy'⟩ := hWs j z hzj
  have he : x = y := label.injective (hx'.trans hy'.symm)
  exact Set.disjoint_left.mp (hD i j hij) hx (he.symm ▸ hy)

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.labeled_path_to_slit_walk
#print axioms Q23.Repair.AnnularSlit.labeled_paths_force_prescribed_pairing
