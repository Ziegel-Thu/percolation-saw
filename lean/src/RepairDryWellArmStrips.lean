import RepairDryWellArmOrder

open Set
namespace Q23.Repair

private theorem ball_open_in_closed (K : JordanDisk) : K.openDisk ⊆ K.closedDisk := by
  rintro _ ⟨v,_,rfl⟩
  exact ⟨v,rfl⟩

/-- The two actual contact parameters separate the leg into its unique
inner interval and two outer arms, including the precise strict signs. -/
theorem JordanDisk.path_sides_of_two_contacts (K : JordanDisk)
    {x y : Plane} (f : Path x y) (l r t : UnitInterval)
    (hlt : l < t) (htr : t < r)
    (hx : x ∉ K.closedDisk) (hy : y ∉ K.closedDisk) (ht : f t ∈ K.openDisk)
    (hc : ∀ s, f s ∈ K.boundary ↔ s = l ∨ s = r) :
    (∀ u, f u ∈ K.openDisk ↔ l < u ∧ u < r) ∧
      (∀ u, f u ∉ K.closedDisk ↔ u < l ∨ r < u) := by
  have h₀ : (0 : UnitInterval) < l := by
    refine lt_of_le_of_ne l.property.1 ?_
    intro he
    have h := (hc 0).mpr (Or.inl he)
    rw [f.source,K.boundary_eq_closed_sdiff_open] at h
    exact hx h.1
  have h₁ : r < (1 : UnitInterval) := by
    refine lt_of_le_of_ne r.property.2 ?_
    intro he
    have h := (hc 1).mpr (Or.inr he.symm)
    rw [f.target,K.boundary_eq_closed_sdiff_open] at h
    exact hy h.1
  have left (u : UnitInterval) (hu : u < l) : f u ∉ K.closedDisk := by
    let U := f '' Iio l
    have hp : IsPreconnected U := isPreconnected_Iio.image _ f.continuous.continuousOn
    have hdis : Disjoint U K.boundary := by
      apply disjoint_left.mpr
      rintro _ ⟨s,hs,rfl⟩ hb
      rcases (hc s).mp hb with h|h
      · exact lt_irrefl l (h ▸ hs)
      · exact (not_lt_of_ge (hlt.trans htr).le) (h ▸ hs)
    exact K.connected_avoids_boundary_outside U hp hdis ⟨x,⟨0,h₀,f.source⟩,hx⟩ ⟨u,hu,rfl⟩
  have right (u : UnitInterval) (hu : r < u) : f u ∉ K.closedDisk := by
    let U := f '' Ioi r
    have hp : IsPreconnected U := isPreconnected_Ioi.image _ f.continuous.continuousOn
    have hdis : Disjoint U K.boundary := by
      apply disjoint_left.mpr
      rintro _ ⟨s,hs,rfl⟩ hb
      rcases (hc s).mp hb with h|h
      · exact (not_lt_of_ge (hlt.trans htr).le) (h ▸ hs)
      · exact lt_irrefl r (h ▸ hs)
    exact K.connected_avoids_boundary_outside U hp hdis ⟨y,⟨1,h₁,f.target⟩,hy⟩ ⟨u,hu,rfl⟩
  have inner (u : UnitInterval) (hu : l < u ∧ u < r) : f u ∈ K.openDisk := by
    let U := f '' Ioo l r
    have hp : IsPreconnected U := isPreconnected_Ioo.image _ f.continuous.continuousOn
    have hdis : Disjoint U K.boundary := by
      apply disjoint_left.mpr
      rintro _ ⟨s,hs,rfl⟩ hb
      rcases (hc s).mp hb with h|h
      · exact (ne_of_gt hs.1) h
      · exact (ne_of_lt hs.2) h
    by_contra hn
    have hcl : f u ∉ K.closedDisk := by
      intro h
      have hb : f u ∈ K.boundary := by
        rw [K.boundary_eq_closed_sdiff_open]; exact ⟨h,hn⟩
      exact disjoint_left.mp hdis ⟨u,hu,rfl⟩ hb
    exact K.connected_avoids_boundary_outside U hp hdis ⟨f u,⟨u,hu,rfl⟩,hcl⟩
      ⟨t,⟨hlt,htr⟩,rfl⟩ (ball_open_in_closed K ht)
  have hB (u : UnitInterval) (h : u = l ∨ u = r) :
      f u ∈ K.closedDisk ∧ f u ∉ K.openDisk := by
    have hb := (hc u).mpr h
    rwa [K.boundary_eq_closed_sdiff_open] at hb
  refine ⟨fun u => ⟨?_,inner u⟩,fun u => ⟨?_,fun h => h.elim (left u) (right u)⟩⟩
  · intro h
    rcases lt_trichotomy u l with hl|hl|hl
    · exact (left u hl (ball_open_in_closed K h)).elim
    · exact ((hB u (Or.inl hl)).2 h).elim
    rcases lt_trichotomy u r with hr|hr|hr
    · exact ⟨hl,hr⟩
    · exact ((hB u (Or.inr hr)).2 h).elim
    · exact (right u hr (ball_open_in_closed K h)).elim
  · intro h
    rcases lt_trichotomy u l with hl|hl|hl
    · exact Or.inl hl
    · exact (h (hB u (Or.inl hl)).1).elim
    rcases lt_trichotomy u r with hr|hr|hr
    · exact (h (ball_open_in_closed K (inner u ⟨hl,hr⟩))).elim
    · exact (h (hB u (Or.inr hr)).1).elim
    · exact Or.inr hr

/-- One common actual arc parametrization per leg makes both sides of every
high-level strip explicit. The two trimmed arm interiors lie in the
strict annulus; they are not just cylinder segments measured by index. -/
theorem DryWell.arm_strips_in_open_annuli {G : FiniteMultigraph}
    {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}
    (W : DryWell D T w) (i : Fin W.legCount) :
    ∃ f : Path (D.drawing.vertexPoint (W.leg i).start) (D.drawing.vertexPoint (W.leg i).finish),
      Function.Injective f ∧ range f = D.drawing.pathImage (W.leg i) ∧
      ∃ l r : (k : Fin w) → (W.level i).val < k.val → UnitInterval,
        (∀ k hk, ∀ s, f s ∈ (W.cycles.circle k).disk.boundary ↔ s = l k hk ∨ s = r k hk) ∧
        ∀ a b ha hb, a.val < b.val →
          l b hb < l a ha ∧ r a ha < r b hb ∧
          f '' Ioo (l b hb) (l a ha) ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∧
          f '' Ioo (r a ha) (r b hb) ⊆ openAnnulus (W.cycles.circle b).disk (W.cycles.circle a).disk ∧
          Disjoint (f '' Icc (l b hb) (l a ha)) (f '' Icc (r a ha) (r b hb)) := by
  obtain ⟨f,hf,himg,t,ht,l,r,hc,hor⟩ := W.arm_contact_parameters i
  have inside (k : Fin w) (hk : (W.level i).val < k.val) :
      f t ∈ (W.cycles.circle k).disk.openDisk := by
    apply W.cycles.nesting _ _ hk
    rw [(W.cycles.circle (W.level i)).disk.boundary_eq_closed_sdiff_open] at ht
    exact ht.1
  have out (k : Fin w) {z : Plane} (hz : z ∈ D.disk.boundary) : z ∉ (W.cycles.circle k).disk.closedDisk := by
    intro h
    rw [D.disk.boundary_eq_closed_sdiff_open] at hz
    exact hz.2 (W.cycles_strictly_inside k h)
  have halves (k : Fin w) (hk : (W.level i).val < k.val) :=
    (W.cycles.circle k).disk.path_sides_of_two_contacts f (l k hk) (r k hk) t
      (hc k hk).1 (hc k hk).2.1 (out k (W.leg_start_on_boundary i)) (out k (W.leg_finish_on_boundary i))
      (inside k hk) (hc k hk).2.2
  refine ⟨f,hf,himg,l,r,fun k hk => (hc k hk).2.2,?_⟩
  intro a b ha hb hab
  obtain ⟨hl,hr⟩ := hor a b ha hb hab
  refine ⟨hl,hr,?_,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨((halves b hb).1 s).mpr ⟨hs.1,hs.2.trans ((hc a ha).1.trans (hc b hb).2.1)⟩,
      ((halves a ha).2 s).mpr (Or.inl hs.2)⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨((halves b hb).1 s).mpr ⟨((hc b hb).1.trans (hc a ha).2.1).trans hs.1,hs.2⟩,
      ((halves a ha).2 s).mpr (Or.inr hs.1)⟩
  · apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,he⟩
    have hsu := hf he
    subst u
    exact (not_lt_of_ge (hu.1.trans hs.2)) ((hc a ha).1.trans (hc a ha).2.1)

#print axioms DryWell.arm_strips_in_open_annuli
#print axioms JordanDisk.path_sides_of_two_contacts
end Q23.Repair
