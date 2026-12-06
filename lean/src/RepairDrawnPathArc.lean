import RepairDrawingIntersection

open Set
namespace Q23.Repair

private theorem path_trans_range {x y z : Plane} (f : Path x y) (g : Path y z) :
    Set.range (f.trans g) = Set.range f ∪ Set.range g := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    rw [Path.trans_apply]
    split <;> [exact Or.inl ⟨_,rfl⟩; exact Or.inr ⟨_,rfl⟩]
  · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · let u : UnitInterval := ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
      refine ⟨u,?_⟩
      rw [Path.trans_apply,dif_pos (show (u:ℝ) ≤ 1/2 by dsimp [u]; linarith [t.2.2])]
      congr 1
      apply Subtype.ext
      change 2*((t:ℝ)/2) = t
      ring
    · by_cases h : (t:ℝ) = 0
      · have ht : t = 0 := Subtype.ext h
        subst t
        rw [g.source]
        let u : UnitInterval := ⟨1/2, by norm_num⟩
        refine ⟨u,?_⟩
        rw [Path.trans_apply,dif_pos (show (u:ℝ) ≤ 1/2 from le_rfl)]
        refine (congrArg f (Subtype.ext ?_)).trans f.target
        norm_num [u]
      · let u : UnitInterval := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
        refine ⟨u,?_⟩
        have hU : ¬ (u:ℝ) ≤ 1/2 := by
          dsimp [u]
          intro hu
          exact h (le_antisymm (by linarith) t.2.1)
        rw [Path.trans_apply,dif_neg hU]
        congr 1
        apply Subtype.ext
        change 2*(((t:ℝ)+1)/2)-1 = t
        ring

/-- Gluing at the only common point preserves simplicity of the true path. -/
theorem drawn_path_trans_injective {x y z : Plane} (f : Path x y) (g : Path y z)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hmeet : Set.range f ∩ Set.range g ⊆ {y}) :
    Function.Injective (f.trans g) := by
  intro t u h
  rw [Path.trans_apply,Path.trans_apply] at h
  split_ifs at h with ht hu hu
  · have h' := congrArg (fun v : UnitInterval => (v:ℝ)) (hf h)
    exact Subtype.ext (by dsimp at h'; linarith)
  · have h' := hmeet ⟨⟨_,rfl⟩,⟨_,h.symm⟩⟩
    have E := congrArg (fun v : UnitInterval => (v:ℝ)) (hg (h.symm.trans ((Set.mem_singleton_iff.mp h').trans g.source.symm)))
    dsimp at E
    exfalso
    exact hu (by linarith)
  · have h' := hmeet ⟨⟨_,rfl⟩,⟨_,h⟩⟩
    have E := congrArg (fun v : UnitInterval => (v:ℝ)) (hg (h.trans ((Set.mem_singleton_iff.mp h').trans g.source.symm)))
    dsimp at E
    exfalso
    exact ht (by linarith)
  · have h' := congrArg (fun v : UnitInterval => (v:ℝ)) (hg h)
    exact Subtype.ext (by dsimp at h'; linarith)

private theorem index_edges_distinct {G : FiniteMultigraph} (P : GraphPath G) :
    Function.Injective P.edge := by
  intro i j h
  have hi := P.incidence i
  have hj := P.incidence j
  rw [← h] at hj
  rcases hi with ⟨a,b⟩|⟨a,b⟩ <;> rcases hj with ⟨c,d⟩|⟨c,d⟩
  · exact Fin.ext (congrArg (fun k : Fin (P.length+1) => k.val) (P.vertex_injective (a.symm.trans c)))
  · have h₁ := congrArg Fin.val (P.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (P.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · have h₁ := congrArg Fin.val (P.vertex_injective (a.symm.trans c))
    have h₂ := congrArg Fin.val (P.vertex_injective (b.symm.trans d))
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega
  · exact Fin.ext (congrArg (fun k : Fin (P.length+1) => k.val) (P.vertex_injective (b.symm.trans d)))

private theorem oriented_edge_exists {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (i : Fin P.length) (hl : P.edge i ∈ d.localEdges) :
    ∃ f : Path (d.vertexPoint (P.vertex i.castSucc)) (d.vertexPoint (P.vertex i.succ)),
      Function.Injective f ∧ Set.range f = Set.range (d.edgeArc (P.edge i) hl) := by
  let e := P.edge i
  have huv : P.vertex i.castSucc ≠ P.vertex i.succ := by
    intro h
    have hh := congrArg Fin.val (P.vertex_injective h)
    simp only [Fin.val_castSucc,Fin.val_succ] at hh
    omega
  have hloop : G.src e ≠ G.dst e := by
    rcases P.incidence i with ⟨a,b⟩|⟨a,b⟩
    · exact fun he => huv (a.symm.trans (he.trans b))
    · exact fun he => huv (b.symm.trans (he.symm.trans a))
  let g : Path (d.vertexPoint (G.src e)) (d.vertexPoint (G.dst e)) :=
    ⟨⟨d.edgeArc e hl,d.arc_continuous e hl⟩,d.arc_start e hl,d.arc_end e hl⟩
  have hg : Function.Injective g := by
    intro t u h
    exact (d.arc_simple e hl t u h).resolve_right (fun h => hloop h.2)
  rcases P.incidence i with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨g.cast (congrArg d.vertexPoint a.symm) (congrArg d.vertexPoint b.symm),
      hg,rfl⟩
  · refine ⟨g.symm.cast (congrArg d.vertexPoint b.symm) (congrArg d.vertexPoint a.symm), ?_, ?_⟩
    · intro t u h
      have h' := congrArg (fun v : UnitInterval => (v:ℝ)) (hg h)
      exact Subtype.ext (by dsimp at h'; linarith)
    · change Set.range (fun t => g (unitInterval.symm t)) = Set.range g
      ext p
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨t,rfl⟩
        refine ⟨unitInterval.symm t,congrArg g ?_⟩
        apply Subtype.ext
        change 1-(1-(t:ℝ)) = t
        ring

private theorem edge_endpoint {G : FiniteMultigraph} (d : LocalDrawing G) (P : GraphPath G)
    (i : Fin P.length) (hi : P.edge i ∈ d.localEdges) (t : UnitInterval)
    (ht : t = intervalZero ∨ t = intervalOne) :
    ∃ k : Fin (P.length+1), (k = i.castSucc ∨ k = i.succ) ∧
      d.edgeArc (P.edge i) hi t = d.vertexPoint (P.vertex k) := by
  rcases P.incidence i with ⟨hs,hd⟩|⟨hs,hd⟩ <;> rcases ht with rfl|rfl
  · exact ⟨_,Or.inl rfl,(d.arc_start _ _).trans (congrArg d.vertexPoint hs)⟩
  · exact ⟨_,Or.inr rfl,(d.arc_end _ _).trans (congrArg d.vertexPoint hd)⟩
  · exact ⟨_,Or.inr rfl,(d.arc_start _ _).trans (congrArg d.vertexPoint hs)⟩
  · exact ⟨_,Or.inl rfl,(d.arc_end _ _).trans (congrArg d.vertexPoint hd)⟩

private theorem drawn_arc_meets_earlier {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (i j : Fin P.length) (hij : i.val < j.val)
    (hi : P.edge i ∈ d.localEdges) (hj : P.edge j ∈ d.localEdges) :
    Set.range (d.edgeArc (P.edge i) hi) ∩ Set.range (d.edgeArc (P.edge j) hj) ⊆
      {d.vertexPoint (P.vertex j.castSucc)} := by
  intro x hx
  obtain ⟨⟨t,ht⟩,⟨u,hu⟩⟩ := hx
  have hne : P.edge i ≠ P.edge j := fun h =>
    (Nat.ne_of_lt hij) (congrArg Fin.val (index_edges_distinct P h))
  obtain ⟨ht',hu'⟩ := d.arcs_intersect_at_ends _ _ hi hj hne t u (ht.trans hu.symm)
  obtain ⟨k,hk,ht''⟩ := edge_endpoint d P i hi t ht'
  obtain ⟨l,hl,hu''⟩ := edge_endpoint d P j hj u hu'
  have H : k = l := P.vertex_injective (d.vertex_injective ((ht''.symm.trans ht).trans (hu.symm.trans hu'')))
  have hk' : k.val ≤ i.val+1 := by rcases hk with rfl|rfl <;> simp
  have hl' : l = j.castSucc := by
    rcases hl with h|h
    · exact h
    · have H' := congrArg Fin.val H
      rw [h,Fin.val_succ] at H'
      omega
  exact Set.mem_singleton_iff.mpr (hu.symm.trans (hu''.trans (congrArg (d.vertexPoint ∘ P.vertex) hl')))

private theorem drawn_path_prefix {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (hl : P.edgeSet ⊆ d.localEdges)
    (k : ℕ) (hk : k < P.length) :
    ∃ f : Path (d.vertexPoint P.start) (d.vertexPoint (P.vertex ⟨k+1,by omega⟩)),
      Function.Injective f ∧
      Set.range f = {z | ∃ i : Fin P.length, i.val ≤ k ∧ z ∈ d.edgeImage (P.edge i)} := by
  induction k with
  | zero =>
    let j : Fin P.length := ⟨0,hk⟩
    obtain ⟨f,hf,hr⟩ := oriented_edge_exists d P j (hl ⟨j,rfl⟩)
    refine ⟨f,hf,?_⟩
    change Set.range f = _
    rw [hr]
    ext z
    constructor
    · intro hz
      exact ⟨j,le_rfl,Set.mem_iUnion.mpr ⟨hl ⟨j,rfl⟩,hz⟩⟩
    · rintro ⟨i,hi,hz⟩
      have h : i = j := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst i
      obtain ⟨_,h⟩ := Set.mem_iUnion.mp hz
      exact h
  | succ k ih =>
    let j : Fin P.length := ⟨k+1,hk⟩
    obtain ⟨f,hf,hr⟩ := ih (by omega)
    obtain ⟨g₀,hg₀,hs₀⟩ := oriented_edge_exists d P j (hl ⟨j,rfl⟩)
    let g : Path (d.vertexPoint (P.vertex ⟨k+1,by omega⟩))
        (d.vertexPoint (P.vertex ⟨k+1+1,by omega⟩)) := g₀.cast rfl rfl
    have hg : Function.Injective g := hg₀
    have hs : Set.range g = Set.range (d.edgeArc (P.edge j) (hl ⟨j,rfl⟩)) := hs₀
    have hmeet : Set.range f ∩ Set.range g ⊆ {d.vertexPoint (P.vertex j.castSucc)} := by
      rw [hr,hs]
      rintro z ⟨⟨i,hi,hei⟩,hej⟩
      obtain ⟨hil,hi'⟩ := Set.mem_iUnion.mp hei
      exact drawn_arc_meets_earlier d P i j (show i.val < k+1 by omega) hil _ ⟨hi',hej⟩
    refine ⟨f.trans g,drawn_path_trans_injective f g hf hg hmeet,?_⟩
    refine (path_trans_range f g).trans ?_
    rw [hr,hs]
    ext z
    constructor
    · rintro (⟨i,hi,hzi⟩ | hz)
      · exact ⟨i,by omega,hzi⟩
      · exact ⟨j,le_rfl,Set.mem_iUnion.mpr ⟨hl ⟨j,rfl⟩,hz⟩⟩
    · rintro ⟨i,hi,hzi⟩
      by_cases hi' : i.val ≤ k
      · exact Or.inl ⟨i,hi',hzi⟩
      · have h : i = j := Fin.ext (show i.val = k+1 by omega)
        subst i
        exact Or.inr ((Set.mem_iUnion.mp hzi).elim fun _ h => h)

/-- Parametrize the exact image of an original nontrivial simple graph path by
an injective continuous arc. No smoothness or edge linearity is assumed. -/
theorem LocalDrawing.drawn_path_arc {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (hp : 0 < P.length) (hl : P.edgeSet ⊆ d.localEdges) :
    ∃ f : Path (d.vertexPoint P.start) (d.vertexPoint P.finish),
      Function.Injective f ∧ Set.range f = d.pathImage P := by
  obtain ⟨f,hf,hr⟩ := drawn_path_prefix d P hl (P.length-1) (by omega)
  have he : (⟨P.length-1+1,by omega⟩ : Fin (P.length+1)) = Fin.last P.length :=
    Fin.ext (by simp; omega)
  refine ⟨f.cast rfl (congrArg (d.vertexPoint ∘ P.vertex) he.symm),hf,?_⟩
  change Set.range f = d.pathImage P
  rw [hr]
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨⟨i,rfl⟩,hz⟩⟩)
  · rintro (⟨v,⟨i,rfl⟩,rfl⟩ | h)
    · by_cases hi : i.val < P.length
      · let j : Fin P.length := ⟨i.val,hi⟩
        have hj : j.castSucc = i := Fin.ext rfl
        obtain ⟨g,_,hg⟩ := oriented_edge_exists d P j (hl ⟨j,rfl⟩)
        refine ⟨j,by dsimp [j]; omega,Set.mem_iUnion.mpr ⟨hl ⟨j,rfl⟩,?_⟩⟩
        rw [← hg]
        exact ⟨0,g.source.trans (congrArg (d.vertexPoint ∘ P.vertex) hj)⟩
      · let j : Fin P.length := ⟨P.length-1,by omega⟩
        have hj : j.succ = i := Fin.ext (by dsimp [j]; have := i.isLt; omega)
        obtain ⟨g,_,hg⟩ := oriented_edge_exists d P j (hl ⟨j,rfl⟩)
        refine ⟨j,le_rfl,Set.mem_iUnion.mpr ⟨hl ⟨j,rfl⟩,?_⟩⟩
        rw [← hg]
        exact ⟨1,g.target.trans (congrArg (d.vertexPoint ∘ P.vertex) hj)⟩
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
      obtain ⟨⟨i,rfl⟩,hi⟩ := Set.mem_iUnion.mp he
      exact ⟨i,by have := i.isLt; omega,hi⟩

#print axioms drawn_path_trans_injective
#print axioms LocalDrawing.drawn_path_arc

/-- The parametrization of an actual edge, oriented solely by the entry vertex. -/
noncomputable def LocalDrawing.orientedEdgeAt {G : FiniteMultigraph} (d : LocalDrawing G)
    (e : G.Edge) (h : e ∈ d.localEdges) (u : G.Vertex) (t : UnitInterval) : Plane :=
  if G.src e = u then d.edgeArc e h t else d.edgeArc e h (unitInterval.symm t)

private theorem oriented_edge_canonical {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (i : Fin P.length) (hl : P.edge i ∈ d.localEdges) :
    ∃ f : Path (d.vertexPoint (P.vertex i.castSucc)) (d.vertexPoint (P.vertex i.succ)),
      Function.Injective f ∧ Set.range f = Set.range (d.edgeArc (P.edge i) hl) ∧
      (∀ t, f t = d.orientedEdgeAt (P.edge i) hl (P.vertex i.castSucc) t) ∧
      (∀ t, f t = d.orientedEdgeAt (P.edge i) hl (P.vertex i.succ) (unitInterval.symm t)) := by
  let e := P.edge i
  have hn : P.vertex i.castSucc ≠ P.vertex i.succ := by
    intro h
    have hh := congrArg Fin.val (P.vertex_injective h)
    simp only [Fin.val_castSucc,Fin.val_succ] at hh
    omega
  have hsymm (t : UnitInterval) : unitInterval.symm (unitInterval.symm t) = t := by
    apply Subtype.ext
    change 1-(1-(t:ℝ)) = _
    ring
  let g : Path (d.vertexPoint (G.src e)) (d.vertexPoint (G.dst e)) :=
    ⟨⟨d.edgeArc e hl,d.arc_continuous e hl⟩,d.arc_start e hl,d.arc_end e hl⟩
  have hg : Function.Injective g := by
    intro t u h
    refine (d.arc_simple e hl t u h).resolve_right ?_
    intro hc
    rcases P.incidence i with ⟨a,b⟩|⟨a,b⟩
    · exact hn (a.symm.trans (hc.2.trans b))
    · exact hn (b.symm.trans (hc.2.symm.trans a))
  rcases P.incidence i with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨g.cast (congrArg d.vertexPoint a.symm) (congrArg d.vertexPoint b.symm),hg,rfl,?_,?_⟩
    · intro t
      change d.edgeArc e hl t = d.orientedEdgeAt e hl _ _
      rw [LocalDrawing.orientedEdgeAt,if_pos (show G.src e = _ from a)]
    · intro t
      change d.edgeArc e hl t = d.orientedEdgeAt e hl _ _
      rw [LocalDrawing.orientedEdgeAt,if_neg (show G.src e ≠ P.vertex i.succ from fun h => hn (a.symm.trans h)),hsymm]
  · refine ⟨g.symm.cast (congrArg d.vertexPoint b.symm) (congrArg d.vertexPoint a.symm), ?_, ?_,?_,?_⟩
    · intro t u h
      have h' := congrArg (fun v : UnitInterval => (v:ℝ)) (hg h)
      exact Subtype.ext (by dsimp at h'; linarith)
    · change Set.range (fun t => g (unitInterval.symm t)) = Set.range g
      ext p
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨t,rfl⟩
        exact ⟨unitInterval.symm t,congrArg g (hsymm t)⟩
    · intro t
      change d.edgeArc e hl (unitInterval.symm t) = d.orientedEdgeAt e hl _ _
      rw [LocalDrawing.orientedEdgeAt,if_neg (show G.src e ≠ P.vertex i.castSucc from fun h => hn (h.symm.trans a))]
    · intro t
      change d.edgeArc e hl (unitInterval.symm t) = d.orientedEdgeAt e hl _ _
      rw [LocalDrawing.orientedEdgeAt,if_pos (show G.src e = _ from a)]

private def clockMiddle {G : FiniteMultigraph} (P : GraphPath G) (hp : 2 ≤ P.length) : GraphPath G where
  length := P.length-2
  vertex i := P.vertex ⟨i.val+1,by have := i.isLt; omega⟩
  edge i := P.edge ⟨i.val+1,by have := i.isLt; omega⟩
  vertex_injective := by
    intro i j h
    have h' := congrArg Fin.val (P.vertex_injective h)
    apply Fin.ext
    change i.val+1 = j.val+1 at h'
    omega
  incidence i := P.incidence ⟨i.val+1,by have := i.isLt; omega⟩

private theorem clock_middle_image {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (hp : 2 ≤ P.length) :
    d.pathImage (clockMiddle P hp) =
      d.vertexPoint '' {v | ∃ i : Fin (P.length+1), 0 < i.val ∧ i.val < P.length ∧ P.vertex i = v} ∪
        ⋃ e ∈ {e | ∃ i : Fin P.length, 0 < i.val ∧ i.val+1 < P.length ∧ P.edge i = e}, d.edgeImage e := by
  have hv : (clockMiddle P hp).vertexSet =
      {v | ∃ i : Fin (P.length+1), 0 < i.val ∧ i.val < P.length ∧ P.vertex i = v} := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨⟨i.val+1,by have := i.isLt; dsimp [clockMiddle] at this; omega⟩,by change 0 < i.val+1; omega,?_,rfl⟩
      have := i.isLt
      dsimp [clockMiddle] at this
      change i.val+1 < P.length
      omega
    · rintro ⟨i,h₀,h₁,rfl⟩
      exact ⟨⟨i.val-1,by dsimp [clockMiddle]; omega⟩,
        congrArg P.vertex (Fin.ext (by dsimp [clockMiddle]; omega))⟩
  have he : (clockMiddle P hp).edgeSet =
      {e | ∃ i : Fin P.length, 0 < i.val ∧ i.val+1 < P.length ∧ P.edge i = e} := by
    ext e
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨⟨i.val+1,by have := i.isLt; dsimp [clockMiddle] at this; omega⟩,by change 0 < i.val+1; omega,?_,rfl⟩
      have := i.isLt
      dsimp [clockMiddle] at this
      change i.val+1+1 < P.length
      omega
    · rintro ⟨i,h₀,h₁,rfl⟩
      exact ⟨⟨i.val-1,by dsimp [clockMiddle]; omega⟩,
        congrArg P.edge (Fin.ext (by dsimp [clockMiddle]; omega))⟩
  unfold LocalDrawing.pathImage LocalDrawing.graphImage
  rw [hv,he]


/-- Affine clock inside the common first-edge window. -/
def drawnFirstClock (t : UnitInterval) (ht : (t : ℝ) ≤ 1/2) : UnitInterval :=
  ⟨2*t.val, by constructor <;> linarith [t.2.1]⟩

/-- Backwards affine clock inside the common last-edge window. -/
def drawnLastClock (t : UnitInterval) (ht : 3/4 ≤ (t : ℝ)) : UnitInterval :=
  ⟨4*(1-t.val), by constructor <;> linarith [t.2.2]⟩

/-- A length-at-least-two drawing chart with canonical clocks on both
end edges. The middle can pause only when the path has exactly two edges. -/
theorem LocalDrawing.drawn_path_end_clocks_strict {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (hp : 2 ≤ P.length) (hl : P.edgeSet ⊆ d.localEdges) :
    let i : Fin P.length := ⟨0,by omega⟩
    let j : Fin P.length := ⟨P.length-1,by omega⟩
    ∃ f : Path (d.vertexPoint P.start) (d.vertexPoint P.finish),
      Set.range f = d.pathImage P ∧
      (∀ t : UnitInterval, ∀ ht : (t : ℝ) ≤ 1/2,
        f t = d.orientedEdgeAt (P.edge i) (hl ⟨i,rfl⟩) P.start (drawnFirstClock t ht)) ∧
      (∀ t : UnitInterval, ∀ ht : 3/4 ≤ (t : ℝ),
        f t = d.orientedEdgeAt (P.edge j) (hl ⟨j,rfl⟩) P.finish (drawnLastClock t ht)) ∧
      (∀ t, f t = d.vertexPoint P.start → t = 0) ∧
      (∀ t, f t = d.vertexPoint P.finish → t = 1) := by
  dsimp only
  let i : Fin P.length := ⟨0,by omega⟩
  let j : Fin P.length := ⟨P.length-1,by omega⟩
  let M := clockMiddle P hp
  have hms : M.start = P.vertex i.succ := rfl
  have hmf : M.finish = P.vertex j.castSucc := by
    apply congrArg P.vertex
    apply Fin.ext
    change P.length-2+1 = P.length-1
    omega
  have hpf : P.vertex j.succ = P.finish := by
    apply congrArg P.vertex
    apply Fin.ext
    change P.length-1+1 = P.length
    omega
  have hmLoc : M.edgeSet ⊆ d.localEdges := by
    rintro e ⟨k,rfl⟩
    exact hl ⟨⟨k.val+1,by have := k.isLt; dsimp [M,clockMiddle] at this; omega⟩,rfl⟩
  obtain ⟨A,hA,rA,aA,-⟩ := oriented_edge_canonical d P i (hl ⟨i,rfl⟩)
  obtain ⟨C,hC,rC,-,cC⟩ := oriented_edge_canonical d P j (hl ⟨j,rfl⟩)
  have hM : ∃ B : Path (d.vertexPoint M.start) (d.vertexPoint M.finish),
      Set.range B = d.pathImage M := by
    by_cases hm : 0 < M.length
    · obtain ⟨B,-,hb⟩ := d.drawn_path_arc M hm hmLoc
      exact ⟨B,hb⟩
    · have hz : M.length = 0 := by omega
      have h0 : ∀ k : Fin (M.length+1), k = 0 := by
        intro k; apply Fin.ext; have := k.isLt; simp; omega
      have he : M.start = M.finish :=
        congrArg M.vertex (h0 (Fin.last M.length)).symm
      refine ⟨(Path.refl (d.vertexPoint M.start)).cast rfl (congrArg d.vertexPoint he.symm), ?_⟩
      ext z
      constructor
      · rintro ⟨t,rfl⟩
        exact Or.inl ⟨M.start,⟨0,rfl⟩,rfl⟩
      · rintro (⟨v,⟨k,rfl⟩,rfl⟩ | h)
        · exact ⟨0,by rw [h0 k]; rfl⟩
        · obtain ⟨e,he'⟩ := Set.mem_iUnion.mp h
          obtain ⟨⟨k,-⟩,-⟩ := Set.mem_iUnion.mp he'
          have := k.isLt
          omega
  obtain ⟨B,rB⟩ := hM
  let A' : Path (d.vertexPoint P.start) (d.vertexPoint (P.vertex i.succ)) := A.cast rfl rfl
  let B' := B.cast (congrArg d.vertexPoint hms.symm) (congrArg d.vertexPoint hmf.symm)
  let C' := C.cast rfl (congrArg d.vertexPoint hpf.symm)
  refine ⟨A'.trans (B'.trans C'), ?_,?_,?_,?_⟩
  · rw [path_trans_range,path_trans_range]
    change Set.range A ∪ (Set.range B ∪ Set.range C) = _
    rw [rA,rB,rC]
    change Set.range _ ∪ (d.pathImage (clockMiddle P hp) ∪ Set.range _) = _
    rw [clock_middle_image]
    ext z
    constructor
    · rintro (h | (⟨v,⟨k,-,-,rfl⟩,rfl⟩ | h) | h)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
          ⟨⟨i,rfl⟩,Set.mem_iUnion.mpr ⟨_,h⟩⟩⟩)
      · exact Or.inl ⟨_,⟨k,rfl⟩,rfl⟩
      · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
        obtain ⟨⟨k,-,-,rfl⟩,he⟩ := Set.mem_iUnion.mp he
        exact Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨⟨k,rfl⟩,he⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
          ⟨⟨j,rfl⟩,Set.mem_iUnion.mpr ⟨_,h⟩⟩⟩)
    · rintro (⟨v,⟨k,rfl⟩,rfl⟩ | h)
      · by_cases h0 : k = 0
        · subst k
          exact Or.inl (show d.vertexPoint P.start ∈ _ from by rw [← rA]; exact ⟨0,A.source⟩)
        · by_cases h1 : k = Fin.last P.length
          · subst k
            exact Or.inr (Or.inr (show d.vertexPoint P.finish ∈ _ from by
              rw [← rC]
              exact ⟨1,C.target.trans (congrArg d.vertexPoint hpf)⟩))
          · have hk0 : k.val ≠ 0 := fun hk => h0 (Fin.ext hk)
            have hk1 : k.val ≠ P.length := fun hk => h1 (Fin.ext hk)
            exact Or.inr (Or.inl (Or.inl ⟨_,⟨k,by omega,by have := k.isLt; omega,rfl⟩,rfl⟩))
      · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
        obtain ⟨⟨k,rfl⟩,he⟩ := Set.mem_iUnion.mp he
        by_cases h0 : k = i
        · subst k
          exact Or.inl ((Set.mem_iUnion.mp he).elim fun _ h => h)
        · by_cases h1 : k = j
          · subst k
            exact Or.inr (Or.inr ((Set.mem_iUnion.mp he).elim fun _ h => h))
          · have hk0 : k.val ≠ 0 := fun hk => h0 (Fin.ext hk)
            have hk1 : k.val ≠ P.length-1 := fun hk => h1 (Fin.ext hk)
            exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr
              ⟨⟨k,by omega,by have := k.isLt; omega,rfl⟩,he⟩⟩)))
  · intro t ht
    rw [Path.trans_apply,dif_pos ht]
    exact aA _
  · intro t ht
    have ht₀ : ¬ (t : ℝ) ≤ 1/2 := by linarith
    rw [Path.trans_apply,dif_neg ht₀,Path.trans_apply]
    split
    · rename_i hh
      have he : (t : ℝ) = 3/4 := by dsimp at hh; linarith
      change B ⟨_,_⟩ = _
      have hB : (⟨2*(2*t.val-1),by constructor <;> linarith⟩ : UnitInterval) = 1 :=
        Subtype.ext (by change 2*(2*t.val-1) = 1; linarith)
      rw [hB,B.target]
      have hh' := cC (0 : UnitInterval)
      rw [C.source] at hh'
      rw [hmf,hh',hpf]
      congr 1
      apply Subtype.ext
      change 1-0 = 4*(1-t.val)
      linarith
    · change C ⟨_,_⟩ = _
      rw [cC]
      congr 1
      apply Subtype.ext
      change 1-(2*(2*t.val-1)-1) = 4*(1-t.val)
      ring
  · have containsVertex (e : Fin P.length) (k : Fin (P.length+1))
        (h : d.vertexPoint (P.vertex k) ∈ Set.range (d.edgeArc (P.edge e) (hl ⟨e,rfl⟩))) :
        k = e.castSucc ∨ k = e.succ := by
      obtain ⟨t,ht⟩ := h
      have hen : t = intervalZero ∨ t = intervalOne := by
        by_contra! hn
        exact d.arc_avoids_vertices _ _ _ hn.1 hn.2 _ ht
      obtain ⟨l,hl',he⟩ := edge_endpoint d P e (hl ⟨e,rfl⟩) t hen
      have hkl := P.vertex_injective (d.vertex_injective (ht.symm.trans he))
      simpa only [hkl] using hl'
    have middle_excludes (k : Fin (P.length+1)) (hk : k.val = 0 ∨ k.val = P.length) :
        d.vertexPoint (P.vertex k) ∉ d.pathImage M := by
      intro h
      change d.vertexPoint (P.vertex k) ∈ d.pathImage (clockMiddle P hp) at h
      rw [clock_middle_image] at h
      rcases h with ⟨v,⟨l,hlo,hhi,rfl⟩,he⟩ | h
      · have hh := congrArg Fin.val (P.vertex_injective (d.vertex_injective he))
        omega
      · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
        obtain ⟨⟨l,hlo,hhi,rfl⟩,he⟩ := Set.mem_iUnion.mp he
        obtain ⟨_,he⟩ := Set.mem_iUnion.mp he
        rcases containsVertex l k he with h' | h' <;>
          have h'' := congrArg Fin.val h' <;> simp at h'' <;> omega
    have A_no_finish : d.vertexPoint P.finish ∉ Set.range A := by
      rw [rA]
      intro h
      rcases containsVertex i (Fin.last P.length) h with h' | h' <;>
        have h'' := congrArg Fin.val h' <;> simp [i] at h'' <;> omega
    have C_no_start : d.vertexPoint P.start ∉ Set.range C := by
      rw [rC]
      intro h
      rcases containsVertex j 0 h with h' | h' <;>
        have h'' := congrArg Fin.val h' <;> simp [j] at h'' <;> omega
    have B_no_start : d.vertexPoint P.start ∉ Set.range B := by
      rw [rB]
      exact middle_excludes 0 (Or.inl rfl)
    have B_no_finish : d.vertexPoint P.finish ∉ Set.range B := by
      rw [rB]
      exact middle_excludes (Fin.last P.length) (Or.inr rfl)
    constructor
    · intro t ht
      rw [Path.trans_apply] at ht
      split at ht
      · have ht' := congrArg (fun t : UnitInterval => t.val) (hA (ht.trans A.source.symm))
        apply Subtype.ext
        change t.val = 0
        change 2*t.val = 0 at ht'
        linarith
      · rw [Path.trans_apply] at ht
        split at ht
        · exact False.elim (B_no_start ⟨_,ht⟩)
        · exact False.elim (C_no_start ⟨_,ht⟩)
    · intro t ht
      rw [Path.trans_apply] at ht
      split at ht
      · exact False.elim (A_no_finish ⟨_,ht⟩)
      · rw [Path.trans_apply] at ht
        split at ht
        · exact False.elim (B_no_finish ⟨_,ht⟩)
        · have hCtarget : C 1 = d.vertexPoint P.finish := C.target.trans (congrArg d.vertexPoint hpf)
          have ht' := congrArg (fun t : UnitInterval => t.val) (hC (ht.trans hCtarget.symm))
          apply Subtype.ext
          change t.val = 1
          change 2*(2*t.val-1)-1 = 1 at ht'
          linarith

theorem LocalDrawing.drawn_path_end_clocks {G : FiniteMultigraph} (d : LocalDrawing G)
    (P : GraphPath G) (hp : 2 ≤ P.length) (hl : P.edgeSet ⊆ d.localEdges) :
    let i : Fin P.length := ⟨0,by omega⟩
    let j : Fin P.length := ⟨P.length-1,by omega⟩
    ∃ f : Path (d.vertexPoint P.start) (d.vertexPoint P.finish),
      Set.range f = d.pathImage P ∧
      (∀ t : UnitInterval, ∀ ht : (t : ℝ) ≤ 1/2,
        f t = d.orientedEdgeAt (P.edge i) (hl ⟨i,rfl⟩) P.start (drawnFirstClock t ht)) ∧
      (∀ t : UnitInterval, ∀ ht : 3/4 ≤ (t : ℝ),
        f t = d.orientedEdgeAt (P.edge j) (hl ⟨j,rfl⟩) P.finish (drawnLastClock t ht)) := by
  obtain ⟨f,hR,hF,hL,-,-⟩ := d.drawn_path_end_clocks_strict P hp hl
  exact ⟨f,hR,hF,hL⟩

#print axioms Q23.Repair.LocalDrawing.drawn_path_end_clocks
#print axioms Q23.Repair.LocalDrawing.drawn_path_end_clocks_strict

end Q23.Repair
