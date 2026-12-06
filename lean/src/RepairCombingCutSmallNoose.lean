import RepairCombingCutPlaneWalkDirection

open Set SimpleGraph Schoenflies
namespace Q23.Repair
namespace PlanePolylineLabelling

variable {V : Type*} {H : SimpleGraph V} (L : PlanePolylineLabelling H)

/-- Transfer a witnessed odd frontier to a genuine short simple graph
cycle with opposite mark components, using a single preselected ray.
The graph H may be a ball-induced subgraph of the full overlay. -/
theorem short_cycle_separates_marks
    (dir a b : Plane) (hd : Plane.IsDirection dir)
    (hlev : ∀ ⦃u v⦄ (p : H.Walk u v), ∀ t ∈ L.walkPieces p, hgt dir t.1 ≠ hgt dir t.2)
    (root : V) (D : ℕ) (P : ∀ v, H.Walk root v) (hP : ∀ v, (P v).length ≤ D)
    {x : V} (w : H.Walk x x) (hw : frontierWalkParity (L.label dir a b) w ≠ 0) :
    ∃ (y : V) (C : H.Walk y y), C.IsCycle ∧ C.length ≤ 2*D+1 ∧
      frontierWalkParity (L.label dir a b) C ≠ 0 ∧
      ∀ S : Set Plane, IsPreconnected S → S ⊆ (cover (L.walkPieces C))ᶜ →
        a ∈ S → b ∉ S := by
  obtain ⟨y,C,hcy,hLen,hOdd⟩ := frontierWalkParity_short_simple
    (L.label dir a b) (L.label_symm dir a b) root D P hP w hw
  exact ⟨y,C,hcy,hLen,hOdd,fun _ hS hsub ha hb =>
    L.marks_separated dir a b hd C (hlev C) hOdd hS hsub ha hb⟩

end PlanePolylineLabelling
end Q23.Repair
#print axioms Q23.Repair.PlanePolylineLabelling.short_cycle_separates_marks
