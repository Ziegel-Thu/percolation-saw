import RepairCombingCutRadialMarked

open Set SimpleGraph
namespace Q23.Repair

/-- Bipartite incidence graph, indexed by physical faces and original
vertices. Degree-two polygonal subdivision points are not vertices here. -/
def originalRadialGraph {F V : Type*} (inc : F → Set V) : SimpleGraph (F ⊕ V) where
  Adj x y := match x,y with
    | .inl f,.inr v => v ∈ inc f
    | .inr v,.inl f => v ∈ inc f
    | _,_ => False
  symm := by
    constructor
    rintro (f|p) (g|q) h <;> exact h
  loopless.irrefl := by
    rintro (f|p) h <;> exact h

theorem face_walk_expands_radial {F V : Type*} (inc : F → Set V)
    {a b : F} (p : (faceContactGraph inc).Walk a b) :
    ∃ w : (originalRadialGraph inc).Walk (Sum.inl a) (Sum.inl b), w.length = 2*p.length := by
  induction p with
  | nil => exact ⟨Walk.nil,by simp⟩
  | @cons a b c e P ih =>
    obtain ⟨_,v,hv,hv'⟩ := e
    obtain ⟨W,hW⟩ := ih
    let ev : (originalRadialGraph inc).Adj (Sum.inl a) (Sum.inr v) := hv
    let vf : (originalRadialGraph inc).Adj (Sum.inr v) (Sum.inl b) := hv'
    exact ⟨Walk.cons ev (Walk.cons vf W),by simp only [Walk.length_cons]; omega⟩

/-- Collapse an actual radial walk into the face-contact graph, charging
exactly two radial steps per retained move and dropping a bounce if needed. -/
theorem radial_walk_projects_face {F V : Type*} (inc : F → Set V) {x y : F ⊕ V}
    (w : (originalRadialGraph inc).Walk x y) :
    (∀ a b : F, x = Sum.inl a → y = Sum.inl b →
      ∃ p : (faceContactGraph inc).Walk a b, 2*p.length ≤ w.length) ∧
    (∀ (v : V) (b : F), x = Sum.inr v → y = Sum.inl b →
      ∃ a : F, v ∈ inc a ∧ ∃ p : (faceContactGraph inc).Walk a b, 2*p.length+1 ≤ w.length) := by
  classical
  induction w with
  | nil =>
    constructor
    · intro a b e1 e2
      have e := Sum.inl.inj (e1.symm.trans e2)
      subst b
      exact ⟨Walk.nil,by simp⟩
    · intro v b e1 e2
      have e : Sum.inr v = Sum.inl b := e1.symm.trans e2
      cases e
  | @cons x z y h W ih =>
    constructor
    · intro a b ex ey
      subst x
      rcases z with c|v
      · exact False.elim h
      · obtain ⟨f,hvf,P,len⟩ := ih.2 v b rfl ey
        by_cases af : a = f
        · subst f
          exact ⟨P,by simp only [Walk.length_cons]; omega⟩
        · have e : (faceContactGraph inc).Adj a f := ⟨af,v,h,hvf⟩
          exact ⟨Walk.cons e P,by simp only [Walk.length_cons]; omega⟩
    · intro v b ex ey
      subst x
      rcases z with a|q
      · obtain ⟨P,len⟩ := ih.1 a b rfl ey
        exact ⟨a,h,P,by simp only [Walk.length_cons]; omega⟩
      · exact False.elim h

theorem radial_reachable_faces_iff {F V : Type*} (inc : F → Set V) (a b : F) :
    (originalRadialGraph inc).Reachable (Sum.inl a) (Sum.inl b) ↔
      (faceContactGraph inc).Reachable a b := by
  constructor
  · rintro ⟨w⟩
    obtain ⟨p,_⟩ := (radial_walk_projects_face inc w).1 a b rfl rfl
    exact ⟨p⟩
  · rintro ⟨p⟩
    exact ⟨(face_walk_expands_radial inc p).choose⟩

/-- The radial radius of a face is exactly twice the contact-shell depth,
with the same convention for unreachable vertices. -/
theorem radial_dist_faces_eq {F V : Type*} (inc : F → Set V) (a b : F) :
    (originalRadialGraph inc).dist (Sum.inl a) (Sum.inl b) =
      2*(faceContactGraph inc).dist a b := by
  by_cases r : (faceContactGraph inc).Reachable a b
  · have rr := (radial_reachable_faces_iff inc a b).2 r
    obtain ⟨p,hp⟩ := r.exists_walk_length_eq_dist
    obtain ⟨w,hw⟩ := face_walk_expands_radial inc p
    have h₁ := SimpleGraph.dist_le w
    rw [hw,hp] at h₁
    obtain ⟨v,hv⟩ := rr.exists_walk_length_eq_dist
    obtain ⟨Q,hQ⟩ := (radial_walk_projects_face inc v).1 a b rfl rfl
    have h₂ := SimpleGraph.dist_le Q
    omega
  · have hr : ¬(originalRadialGraph inc).Reachable (Sum.inl a) (Sum.inl b) :=
      fun h => r ((radial_reachable_faces_iff inc a b).1 h)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable r,SimpleGraph.dist_eq_zero_of_not_reachable hr,mul_zero]

end Q23.Repair
#print axioms Q23.Repair.radial_dist_faces_eq
