import RepairAnnularRotation

namespace Q23.Repair.AnnularSlit

/-- Unoriented linear betweenness, i.e. the alternating test for a quartet
when the fourth point is the cut point of the circle. -/
def contactBetween {α : Type*} [LT α] (x y z : α) : Prop :=
  (x < y ∧ y < z) ∨ (z < y ∧ y < x)

/-- The unoriented anchored-quartet tests determine the full linear order
of the remaining contacts, up to reversing the circle orientation. -/
theorem contact_order_of_betweenness {α β : Type*} {γ : Type u}
    [LinearOrder α] [OrderBot α] [OrderTop α] [LinearOrder β] [LinearOrder γ]
    (f : α → β) (g : α → γ) (hf : StrictMono f) (hg : Function.Injective g)
    (same : ∀ x y z, contactBetween (f x) (f y) (f z) →
      contactBetween (g x) (g y) (g z)) :
    StrictMono g ∨ StrictAnti g := by
  have middle (x y z : α) (hxy : x < y) (hyz : y < z) :
      contactBetween (g x) (g y) (g z) :=
    same x y z (Or.inl ⟨hf hxy,hf hyz⟩)
  have oriented {δ : Type u} [LinearOrder δ] (g : α → δ)
      (hg : Function.Injective g) (hb : g ⊥ ≤ g ⊤)
      (hm : ∀ x y z : α, x < y → y < z → contactBetween (g x) (g y) (g z)) :
      StrictMono g := by
    have left (x : α) : g ⊥ ≤ g x := by
      by_cases h0 : x = ⊥
      · simpa [h0]
      by_cases h1 : x = ⊤
      · simpa [h1]
      rcases hm ⊥ x ⊤ (bot_lt_iff_ne_bot.mpr h0) (lt_top_iff_ne_top.mpr h1) with h | h
      · exact h.1.le
      · exact (not_lt_of_ge hb (h.1.trans h.2)).elim
    intro x y hxy
    by_cases hx : x = ⊥
    · by_cases hy : y = ⊤
      · have hn := hg.ne hxy.ne
        rw [hx,hy] at hn
        exact hx.symm ▸ hy.symm ▸ lt_of_le_of_ne hb hn
      · exact (hm ⊥ y ⊤ (hx ▸ hxy) (lt_top_iff_ne_top.mpr hy)).elim
          (fun h => hx ▸ h.1) (fun h => (not_lt_of_ge hb (h.1.trans h.2)).elim)
    · rcases hm ⊥ x y (bot_lt_iff_ne_bot.mpr hx) hxy with h | h
      · exact h.2
      · exact (not_lt_of_ge (left x) h.2).elim
  by_cases h : g ⊥ ≤ g ⊤
  · exact Or.inl (oriented g hg h middle)
  · let gd : α → γᵒᵈ := g
    exact Or.inr (oriented gd hg (le_of_not_ge h) fun x y z hx hy =>
      (middle x y z hx hy).elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩))

#print axioms contact_order_of_betweenness
end Q23.Repair.AnnularSlit
