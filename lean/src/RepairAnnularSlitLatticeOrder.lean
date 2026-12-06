import RepairAnnularSlitGrid
import RepairAnnularSlitStripOrder

open Set
namespace Q23.Repair.AnnularSlit

/-- Vertex set of the actual deleted cylinder. -/
abbrev SlitVertex (m s h k : ℕ) := {v : Fin m × Fin s // survives h k v}

/-- The actual induced cylinder after deleting the three-piece pin. -/
def slitGraph {m s : ℕ} (h k : ℕ) (hs : 2 ≤ s) : SimpleGraph (SlitVertex m s h k) where
  Adj u v := cylinderAdjacent u.val v.val
  symm := by
    constructor
    intro u v h
    rcases h with ⟨hr,ht⟩ | ⟨hr,ht⟩
    · exact Or.inl ⟨hr.symm,ht.symm⟩
    · exact Or.inr ⟨hr.symm,ht.symm⟩
  loopless := by
    constructor
    intro v e
    have h (i : Fin s) : i.val ≠ (i.val+1)%s := by
      intro he
      have hi := i.isLt
      by_cases hl : i.val+1 < s
      · rw [Nat.mod_eq_of_lt hl] at he
        omega
      · have heq : i.val+1 = s := by omega
        rw [heq,Nat.mod_self] at he
        omega
    rcases e with ⟨_,h'|h'⟩ | ⟨_,h'|h'⟩
    · exact h _ h'
    · exact h _ h'
    · omega
    · omega

private def drawPoint (u : ℕ × ℕ) : ℂ := ⟨u.2,u.1⟩

/-- The axis bounding cell of a unit lattice edge (or a single vertex).
Every point of the straight drawn edge lies in this cell. -/
private def cell (u v : ℕ×ℕ) (z : ℂ) : Prop :=
  (min u.1 v.1 : ℝ) ≤ z.im ∧ z.im ≤ (max u.1 v.1 : ℝ) ∧
    (min u.2 v.2 : ℝ) ≤ z.re ∧ z.re ≤ (max u.2 v.2 : ℝ)

private theorem chord_cell (u v : ℕ×ℕ) (t : UnitInterval) :
    cell u v (diskChordAt t (drawPoint u) (drawPoint v)) := by
  dsimp [cell,drawPoint]
  simp only [diskChordAt,Complex.add_im,Complex.add_re,Complex.smul_im,Complex.smul_re,smul_eq_mul]
  have hu₁ : min (u.1 : ℝ) (v.1 : ℝ) ≤ u.1 := min_le_left _ _
  have hv₁ : min (u.1 : ℝ) (v.1 : ℝ) ≤ v.1 := min_le_right _ _
  have hu₂ : (u.1 : ℝ) ≤ max (u.1 : ℝ) (v.1 : ℝ) := le_max_left _ _
  have hv₂ : (v.1 : ℝ) ≤ max (u.1 : ℝ) (v.1 : ℝ) := le_max_right _ _
  have hu₃ : min (u.2 : ℝ) (v.2 : ℝ) ≤ u.2 := min_le_left _ _
  have hv₃ : min (u.2 : ℝ) (v.2 : ℝ) ≤ v.2 := min_le_right _ _
  have hu₄ : (u.2 : ℝ) ≤ max (u.2 : ℝ) (v.2 : ℝ) := le_max_left _ _
  have hv₄ : (v.2 : ℝ) ≤ max (u.2 : ℝ) (v.2 : ℝ) := le_max_right _ _
  have ha : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.2.2
  have hb : 0 ≤ (t:ℝ) := t.2.1
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hu₁),mul_nonneg hb (sub_nonneg.mpr hv₁)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hu₂),mul_nonneg hb (sub_nonneg.mpr hv₂)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hu₃),mul_nonneg hb (sub_nonneg.mpr hv₃)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hu₄),mul_nonneg hb (sub_nonneg.mpr hv₄)]

private theorem integer_cell_endpoint {u v w : ℕ×ℕ}
    (huv : planeAdjacent u v ∨ u = v)
    (hi₀ : min u.1 v.1 ≤ w.1) (hi₁ : w.1 ≤ max u.1 v.1)
    (hr₀ : min u.2 v.2 ≤ w.2) (hr₁ : w.2 ≤ max u.2 v.2) :
    w = u ∨ w = v := by
  rcases huv with (⟨h,hs|hs⟩ | ⟨h,hs|hs⟩) | h
  · have h₁ : w.1 = u.1 := by omega
    have h₂ : w.2 = u.2 ∨ w.2 = v.2 := by omega
    exact h₂.imp (Prod.ext h₁) (Prod.ext (h₁.trans h))
  · have h₁ : w.1 = u.1 := by omega
    have h₂ : w.2 = u.2 ∨ w.2 = v.2 := by omega
    exact h₂.imp (Prod.ext h₁) (Prod.ext (h₁.trans h))
  · have h₁ : w.1 = u.1 ∨ w.1 = v.1 := by omega
    have h₂ : w.2 = u.2 := by omega
    exact h₁.imp (fun hh => Prod.ext hh h₂) (fun hh => Prod.ext hh (h₂.trans h))
  · have h₁ : w.1 = u.1 ∨ w.1 = v.1 := by omega
    have h₂ : w.2 = u.2 := by omega
    exact h₁.imp (fun hh => Prod.ext hh h₂) (fun hh => Prod.ext hh (h₂.trans h))
  · subst v
    exact Or.inl (Prod.ext (by omega) (by omega))

/-- A real intersection between two lattice unit cells implies a common
grid vertex; this includes degenerate singleton cells. -/
private theorem meeting_cells_common_vertex {u v a b : ℕ×ℕ} {z : ℂ}
    (huv : planeAdjacent u v ∨ u = v) (hab : planeAdjacent a b ∨ a = b)
    (hz : cell u v z) (hz' : cell a b z) :
    ∃ w : ℕ×ℕ, (w = u ∨ w = v) ∧ (w = a ∨ w = b) := by
  let w : ℕ × ℕ := (max (min u.1 v.1) (min a.1 b.1), max (min u.2 v.2) (min a.2 b.2))
  have hi₁ : min u.1 v.1 ≤ max a.1 b.1 := by exact_mod_cast hz.1.trans hz'.2.1
  have hi₂ : min a.1 b.1 ≤ max u.1 v.1 := by exact_mod_cast hz'.1.trans hz.2.1
  have hr₁ : min u.2 v.2 ≤ max a.2 b.2 := by exact_mod_cast hz.2.2.1.trans hz'.2.2.2
  have hr₂ : min a.2 b.2 ≤ max u.2 v.2 := by exact_mod_cast hz'.2.2.1.trans hz.2.2.2
  refine ⟨w,integer_cell_endpoint huv ?_ ?_ ?_ ?_,integer_cell_endpoint hab ?_ ?_ ?_ ?_⟩ <;>
    dsimp [w] <;> omega

private noncomputable def gridChord (u v : ℕ×ℕ) : Path (drawPoint u) (drawPoint v) :=
  { toContinuousMap := ⟨fun t => diskChordAt t (drawPoint u) (drawPoint v),by
      unfold diskChordAt
      fun_prop⟩
    source' := diskChordAt_zero ..
    target' := diskChordAt_one .. }

private theorem unfold_walk_draw {m s h k : ℕ} (hs : 2 ≤ s) (hk : k < s)
    {u v : SlitVertex m s h k} (W : (slitGraph h k hs).Walk u v) :
    ∃ f : Path (drawPoint (unfoldPoint h k u.val)) (drawPoint (unfoldPoint h k v.val)),
      ∀ t, ∃ a b, a ∈ W.support ∧ b ∈ W.support ∧
        (planeAdjacent (unfoldPoint h k a.val) (unfoldPoint h k b.val) ∨ a = b) ∧
        cell (unfoldPoint h k a.val) (unfoldPoint h k b.val) (f t) := by
  induction W with
  | @nil u =>
    refine ⟨Path.refl _,fun t => ⟨u,u,by simp,by simp,Or.inr rfl,?_⟩⟩
    have h := chord_cell (unfoldPoint h k u.val) (unfoldPoint h k u.val) 0
    simpa using h
  | @cons u v w H W ih =>
    obtain ⟨f,hf⟩ := ih
    let p := gridChord (unfoldPoint h k u.val) (unfoldPoint h k v.val)
    refine ⟨p.trans f,?_⟩
    intro t
    rw [Path.trans_apply]
    split
    · exact ⟨u,v,by simp,by simp,Or.inl ((unfold_adj_iff hk u.property v.property).mp H),
        chord_cell _ _ _⟩
    · obtain ⟨a,b,ha,hb,hab,hcell⟩ := hf _
      exact ⟨a,b,List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hab,hcell⟩

/-- The genuine annular slit reduction and continuous no-crossing theorem
combine: two vertex-disjoint retained cylindrical walks cannot invert their
linear orders between the two boundary rows after their respective pins.
Touches of the cylinder boundary away from endpoints are permitted. -/
theorem slit_walks_preserve_linear_order {m s h k : ℕ}
    (hs : 2 ≤ s) (hk : k < s) (hh₀ : 0 < h) (hh₁ : h < m-1)
    {u₁ u₂ v₁ v₂ : SlitVertex m s h k}
    (P : (slitGraph h k hs).Walk u₁ v₁) (Q : (slitGraph h k hs).Walk u₂ v₂)
    (hu₁ : u₁.val.1.val = 0) (hu₂ : u₂.val.1.val = 0)
    (hv₁ : v₁.val.1.val = m-1) (hv₂ : v₂.val.1.val = m-1)
    (hdis : Disjoint {u | u ∈ P.support} {u | u ∈ Q.support})
    (ho : u₁.val.2.val < u₂.val.2.val) :
    (unfoldPoint h k v₁.val).2 < (unfoldPoint h k v₂.val).2 := by
  obtain ⟨f,hf⟩ := unfold_walk_draw hs hk P
  obtain ⟨g,hg⟩ := unfold_walk_draw hs hk Q
  have he : ∀ t u, f t ≠ g u := by
    intro t u eq
    obtain ⟨a,b,ha,hb,hab,ht⟩ := hf t
    obtain ⟨c,d,hc,hd,hcd,hu⟩ := hg u
    have hab' : planeAdjacent (unfoldPoint h k a.val) (unfoldPoint h k b.val) ∨
        unfoldPoint h k a.val = unfoldPoint h k b.val :=
      hab.imp id (congrArg (fun v : SlitVertex m s h k => unfoldPoint h k v.val))
    have hcd' : planeAdjacent (unfoldPoint h k c.val) (unfoldPoint h k d.val) ∨
        unfoldPoint h k c.val = unfoldPoint h k d.val :=
      hcd.imp id (congrArg (fun v : SlitVertex m s h k => unfoldPoint h k v.val))
    obtain ⟨w,hw₁,hw₂⟩ := meeting_cells_common_vertex hab' hcd' ht (eq.symm ▸ hu)
    have H (x y : SlitVertex m s h k) (hx : x ∈ P.support) (hy : y ∈ Q.support)
        (hxy : unfoldPoint h k x.val = unfoldPoint h k y.val) : False :=
      Set.disjoint_left.mp hdis hx
        ((Subtype.ext (unfoldPoint_injective h k hxy)) ▸ hy)
    rcases hw₁ with h₁ | h₁ <;> rcases hw₂ with h₂ | h₂
    · exact H a c ha hc (h₁.symm.trans h₂)
    · exact H a d ha hd (h₁.symm.trans h₂)
    · exact H b c hb hc (h₁.symm.trans h₂)
    · exact H b d hb hd (h₁.symm.trans h₂)
  have bound {u v : SlitVertex m s h k}
      {W : (slitGraph h k hs).Walk u v} {F : Path (drawPoint (unfoldPoint h k u.val))
        (drawPoint (unfoldPoint h k v.val))}
      (hF : ∀ t, ∃ a b : SlitVertex m s h k,
        a ∈ W.support ∧ b ∈ W.support ∧
        (planeAdjacent (unfoldPoint h k a.val) (unfoldPoint h k b.val) ∨ a = b) ∧
        cell (unfoldPoint h k a.val) (unfoldPoint h k b.val) (F t))
      (t) : 0 ≤ (F t).im ∧ (F t).im ≤ ((m-1 : ℕ) : ℝ) := by
    obtain ⟨a,b,_,_,_,h⟩ := hF t
    have h₀ : 0 ≤ (min a.val.1.val b.val.1.val : ℝ) := by positivity
    have h₁ : (max a.val.1.val b.val.1.val : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by
      exact_mod_cast max_le (Nat.le_sub_one_of_lt a.val.1.isLt) (Nat.le_sub_one_of_lt b.val.1.isLt)
    exact ⟨h₀.trans h.1,h.2.1.trans h₁⟩
  by_contra! hn
  have hne : (unfoldPoint h k v₂.val).2 ≠ (unfoldPoint h k v₁.val).2 := by
    intro hEq₂
    have h' : unfoldPoint h k v₁.val = unfoldPoint h k v₂.val :=
      Prod.ext (hv₁.trans hv₂.symm) hEq₂.symm
    have hEq : v₁ = v₂ := Subtype.ext (unfoldPoint_injective h k h')
    exact Set.disjoint_left.mp hdis P.end_mem_support (hEq.symm ▸ Q.end_mem_support)
  have ht : (unfoldPoint h k v₂.val).2 < (unfoldPoint h k v₁.val).2 := lt_of_le_of_ne hn hne
  have h₁ : (drawPoint (unfoldPoint h k u₁.val)).im = 0 := by simp [drawPoint,unfoldPoint,hu₁]
  have h₂ : (drawPoint (unfoldPoint h k u₂.val)).im = 0 := by simp [drawPoint,unfoldPoint,hu₂]
  have h₃ : (drawPoint (unfoldPoint h k v₁.val)).im = ((m-1 : ℕ) : ℝ) := by
    simp [drawPoint,unfoldPoint,hv₁]
  have h₄ : (drawPoint (unfoldPoint h k v₂.val)).im = ((m-1 : ℕ) : ℝ) := by
    simp [drawPoint,unfoldPoint,hv₂]
  have hL : (drawPoint (unfoldPoint h k u₁.val)).re < (drawPoint (unfoldPoint h k u₂.val)).re := by
    change ((unfoldPoint h k u₁.val).2 : ℝ) < (unfoldPoint h k u₂.val).2
    rw [unfold_outer_rank _ (by omega),unfold_outer_rank _ (by omega)]
    exact_mod_cast ho
  have hR : (drawPoint (unfoldPoint h k v₂.val)).re < (drawPoint (unfoldPoint h k v₁.val)).re := by
    change ((unfoldPoint h k v₂.val).2 : ℝ) < (unfoldPoint h k v₁.val).2
    exact_mod_cast ht
  have hHeight : 0 < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by omega)
  obtain ⟨_,⟨i,hi⟩,⟨j,hj⟩⟩ := strip_paths_intersect_if_order_flips f g hHeight
    h₁ h₃ h₂ h₄ hL hR (bound hf) (bound hg)
  exact he i j (hi.trans hj.symm)

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.slit_walks_preserve_linear_order

namespace Q23.Repair.AnnularSlit

private theorem mono_fin_equiv_eq {n : ℕ} (f : Fin n ≃ Fin n) (hf : StrictMono f) :
    ∀ i, f i = i := by
  have bound (g : Fin n → Fin n) (h : StrictMono g) :
      ∀ i : Fin n, i.val ≤ (g i).val := by
    cases n with
    | zero => exact fun i => i.elim0
    | succ n =>
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hl : i.castSucc < i.succ := Nat.lt_succ_self _
        have he := h hl
        change (g i.castSucc).val < (g i.succ).val at he
        change i.val ≤ (g i.castSucc).val at ih
        change i.val+1 ≤ (g i.succ).val
        omega
  have hinv : StrictMono f.symm := by
    intro i j hij
    apply lt_of_not_ge
    intro hh
    have he := hf.monotone hh
    rw [f.apply_symm_apply,f.apply_symm_apply] at he
    exact (not_le_of_gt hij) he
  intro i
  have hlo := bound f hf i
  have hhi := bound f.symm hinv (f i)
  rw [f.symm_apply_apply] at hhi
  exact Fin.ext (Nat.le_antisymm hhi hlo)

/-- Exact prescribed pairing on the normalized *slit* cylinder, not just
saturation: if both boundary lists are in increasing order read after their
respective pinned track, the permutation delivered by Menger is the identity.
The hypotheses concern original surviving walks and their supports. -/
theorem slit_forces_prescribed_finite_pairing {m s h n : ℕ}
    (hs : 2 ≤ s) (k : Fin s) (hh₀ : 0 < h) (hh₁ : h < m-1)
    (u v : Fin n → SlitVertex m s h k.val)
    (out : Fin n ≃ Fin n)
    (W : ∀ i, (slitGraph h k.val hs).Walk (u i) (v (out i)))
    (hu : ∀ i, (u i).val.1.val = 0)
    (hv : ∀ i, (v i).val.1.val = m-1)
    (hU : StrictMono (fun i => (u i).val.2.val))
    (hV : StrictMono (fun i => cycleForwardDistance s k (v i).val.2))
    (hdis : ∀ i j, i ≠ j → Disjoint {z | z ∈ (W i).support} {z | z ∈ (W j).support}) :
    ∀ i, out i = i := by
  refine mono_fin_equiv_eq out ?_
  intro i j hij
  have horder := slit_walks_preserve_linear_order hs k.isLt hh₀ hh₁ (W i) (W j)
    (hu i) (hu j) (hv (out i)) (hv (out j)) (hdis i j hij.ne) (hU hij)
  have hne (i : Fin n) : (v i).val.2 ≠ k := by
    have hr : h < (v i).val.1.val := by rw [hv]; exact hh₁
    have hneval : (v i).val.2.val ≠ k.val := by
      have H := (v i).property
      simpa [survives,show ¬ (v i).val.1.val < h by omega,
        show (v i).val.1.val ≠ h by omega] using H
    exact fun e => hneval (congrArg Fin.val e)
  rw [unfold_inner_rank k _ (by rw [hv]; exact hh₁) (hne (out i)),
    unfold_inner_rank k _ (by rw [hv]; exact hh₁) (hne (out j))] at horder
  have h' : cycleForwardDistance s k (v (out i)).val.2 <
      cycleForwardDistance s k (v (out j)).val.2 := by omega
  exact hV.lt_iff_lt.mp h'

end Q23.Repair.AnnularSlit

#print axioms Q23.Repair.AnnularSlit.slit_forces_prescribed_finite_pairing
