import RepairUniformSupplyPorts
import RepairDiskPathCrossing
import RepairCombingData

open Set

namespace Q23.Repair

private theorem uniformSupply_box_corridor_integral
    {L : ℕ} (hL : 1 ≤ L) (a b c d : ℤ) (x y p q : ℝ)
    (hlo : x + (20 * (L:ℝ)) * (a:ℝ) ≤ p)
    (hhi : p ≤ x + (20 * (L:ℝ)) * (a:ℝ) + 20 * (L:ℝ))
    (htr : |q - (y + (20 * (L:ℝ)) * (b:ℝ))| ≤ (L:ℝ)/4)
    (hbox₁ : |p - (x + (20 * (L:ℝ)) * (c:ℝ))| ≤ 2 * (L:ℝ))
    (hbox₂ : |q - (y + (20 * (L:ℝ)) * (d:ℝ))| ≤ 2 * (L:ℝ)) :
    (c = a ∨ c = a + 1) ∧ d = b := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  let D : ℝ := 20 * (L:ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hp := abs_le.mp hbox₁
  have hq := abs_le.mp hbox₂
  have htr' := abs_le.mp htr
  have hc₁ : (c:ℝ) < (a:ℝ) + 2 := by
    apply (mul_lt_mul_iff_of_pos_left hD).mp
    dsimp [D]
    nlinarith only [hhi,hp.1,hL']
  have hc₂ : (a:ℝ) < (c:ℝ) + 1 := by
    apply (mul_lt_mul_iff_of_pos_left hD).mp
    dsimp [D]
    nlinarith only [hlo,hp.2,hL']
  have hd₁ : (d:ℝ) < (b:ℝ) + 1 := by
    apply (mul_lt_mul_iff_of_pos_left hD).mp
    dsimp [D]
    nlinarith only [hq.1,htr'.2,hL']
  have hd₂ : (b:ℝ) < (d:ℝ) + 1 := by
    apply (mul_lt_mul_iff_of_pos_left hD).mp
    dsimp [D]
    nlinarith only [hq.2,htr'.1,hL']
  have hci₁ : c < a + 2 := by exact_mod_cast hc₁
  have hci₂ : a < c + 1 := by exact_mod_cast hc₂
  have hdi₁ : d < b + 1 := by exact_mod_cast hd₁
  have hdi₂ : b < d + 1 := by exact_mod_cast hd₂
  omega

/-- Even the whole corridor, before selecting or trimming a crossing, misses
the closed radius-2L box of every nonincident coarse site. -/
theorem uniformSupply_corridor_box_incident (x u w : Vertex) (L : ℕ) (hL : 1 ≤ L)
    (dir : Fin 2) (p : Plane)
    (hc : p ∈ localLongRectangle (uniformSupplySite L x u) L dir)
    (hb : p ∈ geometricBox (endpointVertexPoint (uniformSupplySite L x w)) (2*(L:ℝ))) :
    w = u ∨ w = uniformSupplyUnitEnd u dir := by
  fin_cases dir
  all_goals
    simp only [localLongRectangle, geometricBox, uniformSupplySite, Set.mem_setOf_eq,
      longCoordinate, transverseCoordinate, endpointVertexPoint, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat] at hc hb
    norm_num at hc hb
  · obtain ⟨h₁,h₂⟩ := uniformSupply_box_corridor_integral hL u.1 u.2 w.1 w.2
      (x.1:ℝ) (x.2:ℝ) p.1 p.2 hc.1 hc.2.1 hc.2.2 hb.1 hb.2
    exact h₁.elim (fun h => Or.inl (Prod.ext h h₂)) (fun h => Or.inr (Prod.ext h h₂))
  · obtain ⟨h₁,h₂⟩ := uniformSupply_box_corridor_integral hL u.2 u.1 w.2 w.1
      (x.2:ℝ) (x.1:ℝ) p.2 p.1 hc.1 hc.2.1 hc.2.2 hb.2 hb.1
    exact h₁.elim (fun h => Or.inl (Prod.ext h₂ h)) (fun h => Or.inr (Prod.ext h₂ h))

/-- Each closed connector trace entirely avoids every other chosen closed
disk, not merely the other circle boundary or the other lattice vertices. -/
theorem UniformSupplyPortNetwork.connector_disjoint_nonincident_disk {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (hL : 1 ≤ L)
    (e : UniformSupplyPatchEdge V) (w : V) (hs : w ≠ e.start) (ht : w ≠ e.finish) :
    Disjoint (N.connector e).trace (N.circle w).circle.disk.closedDisk := by
  apply Set.disjoint_left.mpr
  intro p hp hp'
  have hc := (N.connector e).in_corridor (show p ∈ endpointWalkSection
    (N.connector e).walk (N.connector e).s.val (N.connector e).t.val from hp)
  have hb := uniformSupply_disk_subset_box (N.circle w).circle.disk _ _ (N.circle w).outer hp'
  rcases uniformSupply_corridor_box_incident x e.val.1 w.val L hL e.val.2 p hc hb with h | h
  · exact hs (Subtype.ext h)
  · exact ht (Subtype.ext h)

/-- An exact attachment identity for every edge/site pair in the actual
network. All nonincident closed disks are avoided, and each incident
closed disk meets the connector only at the designated port. -/
theorem UniformSupplyPortNetwork.connector_disk_intersection {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (hL : 1 ≤ L)
    (e : UniformSupplyPatchEdge V) (w : V) :
    (N.connector e).trace ∩ (N.circle w).circle.disk.closedDisk =
      ({endpointVertexPoint (N.port (e,false))} ∩ {_p | w = e.start}) ∪
      ({endpointVertexPoint (N.port (e,true))} ∩ {_p | w = e.finish}) := by
  classical
  have hends : e.start ≠ e.finish := by
    intro h
    have hw := congrArg Subtype.val h
    have hv : e.val.1 = uniformSupplyUnitEnd e.val.1 e.val.2 := hw
    by_cases hd : e.val.2.val = 0
    · have h := congrArg Prod.fst hv
      simp only [uniformSupplyUnitEnd,hd,if_true] at h
      omega
    · have h := congrArg Prod.snd hv
      simp only [uniformSupplyUnitEnd,hd,if_false] at h
      omega
  by_cases hs : w = e.start
  · subst w
    simpa only [UniformSupplyChosenConnector.trace, UniformSupplyPortNetwork.port, Bool.false_eq_true, if_false, if_true, Set.setOf_true, Set.inter_univ, hends, Set.setOf_false,
      Set.inter_empty, Set.union_empty] using (N.connector e).left_contact
  · by_cases ht : w = e.finish
    · subst w
      simpa only [UniformSupplyChosenConnector.trace, UniformSupplyPortNetwork.port, Bool.false_eq_true, if_false, if_true, Set.setOf_true, Set.inter_univ, hends.symm, Set.setOf_false,
        Set.inter_empty, Set.empty_union] using (N.connector e).right_contact
    · simp only [hs, ht, Set.setOf_false, Set.inter_empty, Set.union_empty]
      exact Set.disjoint_iff_inter_eq_empty.mp (N.connector_disjoint_nonincident_disk hL e w hs ht)

/-- There is a cycle edge having neither endpoint among the selected ports.
This is purely a cycle-edge counting statement: each vertex can obstruct at
most the edge entering it and the edge leaving it. -/
theorem uniformSupply_circle_edge_avoids_ports (C : EndpointLatticeCircle)
    (ports : Finset Vertex) (hlen : 2 * ports.card < C.length) :
    ∃ i : Fin C.length, C.vertex i ∉ ports ∧
      C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) i) ∉ ports := by
  classical
  have hpos : 0 < C.length := by have := C.length_ge_four; omega
  letI : NeZero C.length := ⟨hpos.ne'⟩
  have hn (i : Fin C.length) : cycleNext C.length hpos i = i + 1 := by
    apply Fin.ext
    have h1 : (1 : Fin C.length).val = 1 := by have := C.length_ge_four; simp [Nat.mod_eq_of_lt (show 1 < C.length by omega)]
    simp only [cycleNext, Fin.val_mk, Fin.val_add, h1]
  by_contra! h
  let f (i : Fin C.length) : ports ⊕ ports :=
    if hi : C.vertex i ∈ ports then Sum.inl ⟨_,hi⟩
    else Sum.inr ⟨_, h i hi⟩
  have hf : Function.Injective f := by
    intro i j hij
    unfold f at hij
    split at hij <;> split at hij
    · exact C.vertex_injective (congrArg Subtype.val (Sum.inl.inj hij))
    · contradiction
    · contradiction
    · have he := C.vertex_injective (congrArg Subtype.val (Sum.inr.inj hij))
      rw [hn, hn] at he
      exact add_right_cancel he
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe] at hc
  omega

/-- Traverse the entire physical circle but omit its designated cut edge.
Its original vertices are all retained, and each step has exactly the
indicated physical cycle-edge identity and belongs to the open circle. -/
theorem uniformSupply_circle_cut_path (C : EndpointLatticeCircle)
    (ω : Environment) (hopen : C.isOpen ω) (cut : Fin C.length) :
    ∃ d : ℕ, ∃ P : SAW (C.vertex
        (cycleNext C.length (by have := C.length_ge_four; omega) cut)) d,
      d + 1 = C.length ∧ P.vertices (Fin.last d) = C.vertex cut ∧
      Set.range P.vertices = Set.range C.vertex ∧ isOpenWalk ω P ∧
      (∀ e ∈ walkEdges P, ∃ k : Fin C.length, k ≠ cut ∧
        e = edgeOfAdjacent (C.vertex k)
          (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k))
          (C.adjacent k)) := by
  classical
  have hpos : 0 < C.length := by have := C.length_ge_four; omega
  letI : NeZero C.length := ⟨hpos.ne'⟩
  let d := C.length - 1
  have hd : d + 1 = C.length := by dsimp [d]; omega
  let start := cycleNext C.length hpos cut
  let f : Fin (d + 1) → Fin C.length := fun i => start + Fin.cast hd i
  have h1 : (1 : Fin C.length).val = 1 := by
    have := C.length_ge_four
    simp [Nat.mod_eq_of_lt (show 1 < C.length by omega)]
  have hn (i : Fin C.length) : cycleNext C.length hpos i = i + 1 := by
    apply Fin.ext
    simp only [cycleNext, Fin.val_mk, Fin.val_add, h1]
  have hfst : f 0 = start := by simp [f,Fin.cast_zero]
  have hF (i : Fin (d+1)) : (f i - start).val = i.val := by simp [f]
  have hlast : f (Fin.last d) = cut := by
    have he : (Fin.cast hd (Fin.last d) : Fin C.length) = -1 := by
      apply Fin.ext
      rw [Fin.val_neg, h1]
      norm_num [d]; omega
    simp [f, he, start, hn]
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext ((hF i).symm.trans ((congrArg (fun k : Fin C.length => (k-start).val) he).trans (hF j)))
  have hsur : Function.Surjective f := by
    intro i
    refine ⟨Fin.cast hd.symm (i - start),?_⟩
    simp [f,add_comm]
  have hstep (i : Fin d) : f i.succ = cycleNext C.length hpos (f i.castSucc) := by
    apply Fin.ext
    simp only [f, Fin.val_add, Fin.val_cast, Fin.val_castSucc, Fin.val_succ,
      cycleNext, Fin.val_mk, Nat.mod_add_mod, Nat.add_assoc]
  let P : SAW (C.vertex start) d :=
    { vertices := fun i => C.vertex (f i)
      start := congrArg C.vertex hfst
      injective := C.vertex_injective.comp hf
      adjacent := fun i => by rw [hstep]; exact C.adjacent _ }
  have he (e : Edge) (he : e ∈ walkEdges P) : ∃ k : Fin C.length, k ≠ cut ∧
        e = edgeOfAdjacent (C.vertex k)
          (C.vertex (cycleNext C.length hpos k)) (C.adjacent k) := by
    change e ∈ Finset.univ.image (fun i : Fin d =>
      edgeOfAdjacent (P.vertices i.castSucc) (P.vertices i.succ) (P.adjacent i)) at he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hne : f i.castSucc ≠ cut := by
      intro h
      have he := hf (h.trans hlast.symm)
      have hh := congrArg Fin.val he
      simp only [Fin.val_castSucc,Fin.val_last] at hh
      have := i.isLt
      omega
    refine ⟨f i.castSucc,hne,?_⟩
    simpa only [P,hstep] using hi.symm
  refine ⟨d,P,hd,congrArg C.vertex hlast,?_,?_,he⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨f i,rfl⟩
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hsur i
      exact ⟨j,congrArg C.vertex hj⟩
  · intro e h
    obtain ⟨k,_,rfl⟩ := he e h
    exact hopen k

private theorem uniformSupply_walk_fst_bound {v : Vertex} {n : ℕ}
    (P : SAW v n) (i : Fin (n+1)) :
    v.1 - (i.val : ℤ) ≤ (P.vertices i).1 ∧
      (P.vertices i).1 ≤ v.1 + (i.val : ℤ) := by
  induction i using Fin.induction with
  | zero => simp [P.start]
  | succ i ih =>
    have ha := P.adjacent i
    unfold latticeAdj at ha
    have hn : Int.natAbs ((P.vertices i.castSucc).1 - (P.vertices i.succ).1) ≤ 1 := by omega
    have h₁ : |(P.vertices i.castSucc).1 - (P.vertices i.succ).1| ≤ (1 : ℤ) := by
      have h : (Int.natAbs ((P.vertices i.castSucc).1 - (P.vertices i.succ).1) : ℤ) ≤ 1 := by
        exact_mod_cast hn
      simpa only [Int.natCast_natAbs] using h
    have h' := abs_le.mp h₁
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    omega

/-- Strict enclosure of the prescribed geometric box forces enough circle
vertices eventually to delete an edge avoiding at most four ports. -/
theorem uniformSupply_local_circle_length {ω L p}
    (C : UniformSupplyChosenCircle ω L p) : L < C.circle.length := by
  let A := C.circle
  let k : Fin A.length := ⟨0,by have := A.length_ge_four; omega⟩
  let r := A.vertex (cycleNext A.length (by have := A.length_ge_four; omega) k)
  obtain ⟨d,P,hd,_,hv,_,_⟩ := uniformSupply_circle_cut_path A ω C.isOpen k
  have hV (i : Fin A.length) : (r.1:ℝ) - d ≤ (A.vertex i).1 ∧
      ((A.vertex i).1:ℝ) ≤ (r.1:ℝ) + d := by
    obtain ⟨j,hj⟩ := hv.symm ▸ (show A.vertex i ∈ Set.range A.vertex from ⟨i,rfl⟩)
    have he := uniformSupply_walk_fst_bound P j
    have hle : (j.val : ℤ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    rw [hj] at he
    have h₁ : r.1 - (d:ℤ) ≤ (A.vertex i).1 := by linarith only [he.1,hle]
    have h₂ : (A.vertex i).1 ≤ r.1 + (d:ℤ) := by linarith only [he.2,hle]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have hb (z : Plane) (hz : z ∈ A.disk.boundary) :
      (r.1:ℝ) - d ≤ z.1 ∧ z.1 ≤ (r.1:ℝ) + d := by
    rw [← A.trace_eq_boundary] at hz
    obtain ⟨i,⟨a,b,ha,hbb,hab,hz⟩⟩ := hz
    let j := cycleNext A.length (by have := A.length_ge_four; omega) i
    have hh := congrArg Prod.fst hz
    change a * ((A.vertex i).1:ℝ) + b * ((A.vertex j).1:ℝ) = z.1 at hh
    have hi := hV i
    have hj := hV j
    constructor
    · calc
        _ = a * ((r.1:ℝ)-d) + b * ((r.1:ℝ)-d) := by rw [← add_mul,hab,one_mul]
        _ ≤ a * ((A.vertex i).1:ℝ) + b * ((A.vertex j).1:ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hi.1 ha) (mul_le_mul_of_nonneg_left hj.1 hbb)
        _ = z.1 := hh
    · calc
        z.1 = a * ((A.vertex i).1:ℝ) + b * ((A.vertex j).1:ℝ) := hh.symm
        _ ≤ a * ((r.1:ℝ)+d) + b * ((r.1:ℝ)+d) :=
          add_le_add (mul_le_mul_of_nonneg_left hi.2 ha) (mul_le_mul_of_nonneg_left hj.2 hbb)
        _ = _ := by rw [← add_mul,hab,one_mul]
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hUpper := uniformSupply_disk_linear_le A.disk f (1,0) (by rfl) ((r.1:ℝ)+d)
    (fun z hz => (hb z hz).2)
  have hLower := uniformSupply_disk_linear_le A.disk (-f) (-1,0) (by norm_num [f]) (d-(r.1:ℝ))
    (fun z hz => by change -z.1 ≤ _; linarith [(hb z hz).1])
  let z₁ : Plane := ((p.1:ℝ) + L, (p.2:ℝ))
  let z₂ : Plane := ((p.1:ℝ) - L, (p.2:ℝ))
  have hL : (0:ℝ) ≤ L := by positivity
  have hz₁ : z₁ ∈ geometricBox (endpointVertexPoint p) (L:ℝ) := by
    change |(p.1:ℝ) + L - p.1| ≤ (L:ℝ) ∧ |(p.2:ℝ) - p.2| ≤ (L:ℝ)
    rw [add_sub_cancel_left, abs_of_nonneg hL, sub_self, abs_zero]
    exact ⟨le_rfl,hL⟩
  have hz₂ : z₂ ∈ geometricBox (endpointVertexPoint p) (L:ℝ) := by
    change |(p.1:ℝ) - L - p.1| ≤ (L:ℝ) ∧ |(p.2:ℝ) - p.2| ≤ (L:ℝ)
    rw [show (p.1:ℝ) - L - p.1 = -(L:ℝ) by ring,abs_neg,abs_of_nonneg hL,sub_self,abs_zero]
    exact ⟨le_rfl,hL⟩
  have ha := hUpper z₁ (combing_openDisk_subset_closedDisk A.disk (C.inner hz₁))
  have hbb := hLower z₂ (combing_openDisk_subset_closedDisk A.disk (C.inner hz₂))
  change (p.1:ℝ) + L ≤ (r.1:ℝ) + d at ha
  change -((p.1:ℝ) - L) ≤ (d:ℝ) - r.1 at hbb
  have hh : (L:ℝ) ≤ d := by linarith only [ha,hbb]
  have hN : L ≤ d := by exact_mod_cast hh
  change L < A.length
  omega

/-- Coarse site at the named end of a connector. -/
def UniformSupplyPatchEdge.portSite {V : Set Vertex} (e : UniformSupplyPatchEdge V × Bool) : V :=
  if e.2 then e.1.finish else e.1.start

private theorem uniformSupply_unitEnd_injective (dir : Fin 2) :
    Function.Injective (fun u : Vertex => uniformSupplyUnitEnd u dir) := by
  intro u v h
  fin_cases dir
  all_goals
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    simp [uniformSupplyUnitEnd] at ha hb
    exact Prod.ext ha hb

/-- Ports at a site use at most the four directional slots, one in and one
out along each coordinate. The finite set contains precisely its ports. -/
theorem UniformSupplyPortNetwork.local_ports_card {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (w : V) :
    ∃ ports : Finset Vertex, ports.card ≤ 4 ∧
      ∀ p : Vertex, p ∈ ports ↔ ∃ e : UniformSupplyPatchEdge V × Bool,
        UniformSupplyPatchEdge.portSite e = w ∧ N.port e = p := by
  classical
  let S := {e : UniformSupplyPatchEdge V × Bool // UniformSupplyPatchEdge.portSite e = w}
  let f (e : S) : Fin 2 × Bool := (e.val.1.val.2,e.val.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨e,a⟩,he⟩ ⟨⟨g,b⟩,hg⟩ h
    have hd : e.val.2 = g.val.2 := congrArg Prod.fst h
    have hb : a = b := congrArg Prod.snd h
    subst b
    suffices heq : e = g by subst g; rfl
    have hs := he.trans hg.symm
    have hv : e.val.1 = g.val.1 := by
      cases a
      · exact congrArg Subtype.val hs
      · have hn : uniformSupplyUnitEnd e.val.1 e.val.2 =
            uniformSupplyUnitEnd g.val.1 g.val.2 := congrArg Subtype.val hs
        rw [← hd] at hn
        exact uniformSupply_unitEnd_injective _ hn
    exact Subtype.ext (Prod.ext hv hd)
  letI : Finite S := Finite.of_injective f hf
  letI : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S ≤ 4 := by
    simpa using Fintype.card_le_of_injective f hf
  let ports : Finset Vertex := Finset.univ.image (fun e : S => N.port e.val)
  refine ⟨ports,(Finset.card_image_le.trans (by simpa using hcard)),?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp hp
    exact ⟨e.val,e.property,he⟩
  · rintro ⟨e,he,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨e,he⟩,Finset.mem_univ _,rfl⟩

/-- Every coherent chosen local circle at scale L≥8 admits a genuine
open spanning path achieved by deleting one edge not incident to a port. -/
theorem UniformSupplyPortNetwork.local_open_spanning_path {ω x L V}
    (N : UniformSupplyPortNetwork ω x L V) (hL : 8 ≤ L) (w : V) :
    let C := (N.circle w).circle
    ∃ k : Fin C.length, ∃ d : ℕ, ∃ P : SAW (C.vertex
        (cycleNext C.length (by have := C.length_ge_four; omega) k)) d,
      d + 1 = C.length ∧ P.vertices (Fin.last d) = C.vertex k ∧
      Set.range P.vertices = Set.range C.vertex ∧ isOpenWalk ω P ∧
      (∀ e : UniformSupplyPatchEdge V × Bool, UniformSupplyPatchEdge.portSite e = w →
        N.port e ≠ C.vertex k ∧
          N.port e ≠ C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) k)) ∧
      (∀ e ∈ walkEdges P, ∃ j : Fin C.length, j ≠ k ∧
        e = edgeOfAdjacent (C.vertex j)
          (C.vertex (cycleNext C.length (by have := C.length_ge_four; omega) j))
          (C.adjacent j)) := by
  let C := (N.circle w).circle
  change ∃ k : Fin C.length, _
  obtain ⟨ports,hcard,hmem⟩ := N.local_ports_card w
  have hlen := uniformSupply_local_circle_length (N.circle w)
  obtain ⟨k,hsk,htk⟩ := uniformSupply_circle_edge_avoids_ports C ports (by
    change L < C.length at hlen
    omega)
  obtain ⟨d,P,hd,hend,hV,hO,hE⟩ :=
    uniformSupply_circle_cut_path C ω (N.circle w).isOpen k
  exact ⟨k,d,P,hd,hend,hV,hO,fun e he => ⟨
    fun hh => hsk ((hmem _).mpr ⟨e,he,hh⟩),
    fun hh => htk ((hmem _).mpr ⟨e,he,hh⟩)⟩,hE⟩

/-- An actual lattice subpath of a spanning path, with indices inherited from
the full path. It includes both endpoints, even when they coincide. -/
def uniformSupply_saw_interval {v : Vertex} {m : ℕ} (P : SAW v m)
    (i j : Fin (m+1)) (hij : i.val ≤ j.val) : SAW (P.vertices i) (j.val-i.val) :=
  { vertices := fun k => P.vertices ⟨i.val+k.val,by have := k.isLt; have := j.isLt; omega⟩
    start := by apply congrArg P.vertices; apply Fin.ext; simp
    adjacent := by
      intro k
      exact P.adjacent ⟨i.val+k.val,by have := k.isLt; have := j.isLt; omega⟩
    injective := by
      intro k l h
      have h' := congrArg (fun n : Fin (m+1) => n.val) (P.injective h)
      apply Fin.ext
      change i.val + k.val = i.val + l.val at h'
      omega }

theorem uniformSupply_saw_interval_support {v : Vertex} {m : ℕ} (P : SAW v m)
    (i j : Fin (m+1)) (hij : i.val ≤ j.val) :
    let Q := uniformSupply_saw_interval P i j hij
    Q.vertices (Fin.last (j.val-i.val)) = P.vertices j ∧
    Set.range Q.vertices = {v | ∃ k : Fin (m+1), i.val ≤ k.val ∧ k.val ≤ j.val ∧ P.vertices k = v} ∧
    walkEdges Q ⊆ walkEdges P ∧
    endpointWalkTrace Q = endpointWalkSection P i.val j.val := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · apply congrArg P.vertices
    apply Fin.ext
    change i.val + (j.val-i.val) = j.val
    omega
  · ext v
    constructor
    · rintro ⟨k,rfl⟩
      let l : Fin (m+1) := ⟨i.val+k.val,by have := k.isLt; have := j.isLt; omega⟩
      exact ⟨l,by change i.val ≤ i.val+k.val; omega,
        by have := k.isLt; change i.val + k.val ≤ j.val; omega,rfl⟩
    · rintro ⟨k,hki,hkj,rfl⟩
      let l : Fin (j.val-i.val+1) := ⟨k.val-i.val,by omega⟩
      refine ⟨l,congrArg P.vertices (Fin.ext ?_)⟩
      change i.val+(k.val-i.val) = k.val
      omega
  · intro e he
    unfold walkEdges at he ⊢
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    let l : Fin m := ⟨i.val+k.val,by have := k.isLt; have := j.isLt; omega⟩
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
  · ext z
    constructor
    · rintro (⟨k,_,hk,rfl⟩ | ⟨k,_,hk,hz⟩)
      · let l : Fin (m+1) := ⟨i.val+k.val,by have := j.isLt; omega⟩
        exact Or.inl ⟨l,by change i.val ≤ i.val+k.val; omega,
          by change i.val+k.val ≤ j.val; omega,rfl⟩
      · let l : Fin m := ⟨i.val+k.val,by have := j.isLt; omega⟩
        exact Or.inr ⟨l,by change i.val ≤ i.val+k.val; omega,
          by change i.val+k.val < j.val; omega,hz⟩
    · rintro (⟨k,hki,hkj,rfl⟩ | ⟨k,hki,hkj,hz⟩)
      · let l : Fin (j.val-i.val+1) := ⟨k.val-i.val,by omega⟩
        have he : (⟨i.val+l.val,by have := l.isLt; have := j.isLt; omega⟩ : Fin (m+1)) = k :=
          Fin.ext (by change i.val+(k.val-i.val) = k.val; omega)
        exact Or.inl ⟨l,Nat.zero_le _,by change k.val-i.val ≤ j.val-i.val; omega,
          congrArg (fun a => endpointVertexPoint (P.vertices a)) he.symm⟩
      · let l : Fin (j.val-i.val) := ⟨k.val-i.val,by omega⟩
        have h₁ : (⟨i.val+l.castSucc.val,by have := l.castSucc.isLt; have := j.isLt; omega⟩ :
            Fin (m+1)) = k.castSucc :=
          Fin.ext (by change i.val+(k.val-i.val) = k.val; omega)
        have h₂ : (⟨i.val+l.succ.val,by have := l.succ.isLt; have := j.isLt; omega⟩ :
            Fin (m+1)) = k.succ :=
          Fin.ext (by change i.val+(k.val-i.val+1) = k.val+1; omega)
        exact Or.inr ⟨l,Nat.zero_le _,l.isLt,by
          change z ∈ segment ℝ (endpointVertexPoint (P.vertices _)) (endpointVertexPoint (P.vertices _))
          rw [h₁,h₂]
          exact hz⟩

/-- Two open spanning-path intervals with alternating endpoints share an
actual open subpath, not just a common vertex (middle endpoints distinct). -/
theorem uniformSupply_alternating_tree_intervals_share_open {v : Vertex} {m : ℕ}
    (ω : Environment) (P : SAW v m) (hP : isOpenWalk ω P)
    (i j k l : Fin (m+1)) (hij : i.val < j.val) (hjk : j.val < k.val) (hkl : k.val < l.val) :
    ∃ Q : SAW (P.vertices j) (k.val-j.val), isOpenWalk ω Q ∧
      Q.vertices (Fin.last (k.val-j.val)) = P.vertices k ∧
      endpointWalkTrace Q ⊆
        endpointWalkSection P i.val k.val ∩ endpointWalkSection P j.val l.val := by
  let Q := uniformSupply_saw_interval P j k hjk.le
  have h := uniformSupply_saw_interval_support P j k hjk.le
  refine ⟨Q,fun e he => hP e (h.2.2.1 he),h.1,?_⟩
  change endpointWalkTrace Q ⊆ _
  have hQ : endpointWalkTrace Q = endpointWalkSection P j.val k.val := h.2.2.2
  rw [hQ]
  intro z hz
  rcases hz with ⟨a,ha,hb,hz⟩ | ⟨a,ha,hb,hz⟩
  · exact ⟨Or.inl ⟨a,hij.le.trans ha,hb,hz⟩,Or.inl ⟨a,ha,hb.trans hkl.le,hz⟩⟩
  · exact ⟨Or.inr ⟨a,hij.le.trans ha,hb,hz⟩,Or.inr ⟨a,ha,hb.trans_le hkl.le,hz⟩⟩

/-- Physical square crossing, with no simple-path or smoothness hypothesis.
Unlike circular chord crossing this applies directly to the square used to
truncate compass-directed corridors. -/
theorem uniformSupply_square_paths_intersect {a b c d z : ℂ} {R : ℝ}
    (hR : 0 < R) (f : Path a b) (g : Path c d)
    (hf : ∀ t, |(f t).re - z.re| ≤ R ∧ |(f t).im - z.im| ≤ R)
    (hg : ∀ t, |(g t).re - z.re| ≤ R ∧ |(g t).im - z.im| ≤ R)
    (ha : a.re - z.re = -R) (hb : b.re - z.re = R)
    (hc : c.im - z.im = -R) (hd : d.im - z.im = R) :
    ((Set.range f) ∩ (Set.range g)).Nonempty := by
  classical
  by_contra h
  have hne (i j : UnitInterval) : f i ≠ g j := by
    intro he
    exact h ⟨f i,⟨i,rfl⟩,⟨j,he.symm⟩⟩
  let F (s : UnitInterval) : ℂ := z + (((R * (2*(s:ℝ)-1) : ℝ)) : ℂ)
  let G (t : UnitInterval) : ℂ := z + (((R * (2*(t:ℝ)-1) : ℝ)) : ℂ) * Complex.I
  let FM (t s : UnitInterval) := diskChordAt t (f s) (F s)
  let GM (t s : UnitInterval) := diskChordAt t (g s) (G s)
  let H : UnitInterval × ParameterSquare → ℂ := fun (t,(s,u)) => FM t s - GM t u
  have hH : Continuous H := by
    dsimp [H, FM, GM, diskChordAt, F, G]
    fun_prop
  have hFre₀ (t : UnitInterval) : (FM t 0).re - z.re = -R := by
    norm_num [FM,F,diskChordAt,Complex.add_re,Complex.smul_re,Complex.mul_re]
    rw [show a.re = z.re - R by linarith only [ha]]; ring
  have hFre₁ (t : UnitInterval) : (FM t 1).re - z.re = R := by
    norm_num [FM,F,diskChordAt,Complex.add_re,Complex.smul_re,Complex.mul_re]
    rw [show b.re = z.re + R by linarith only [hb]]; ring
  have hGim₀ (t : UnitInterval) : (GM t 0).im - z.im = -R := by
    norm_num [GM,G,diskChordAt,Complex.add_im,Complex.smul_im,Complex.mul_im]
    rw [show c.im = z.im - R by linarith only [hc]]; ring
  have hGim₁ (t : UnitInterval) : (GM t 1).im - z.im = R := by
    norm_num [GM,G,diskChordAt,Complex.add_im,Complex.smul_im,Complex.mul_im]
    rw [show d.im = z.im + R by linarith only [hd]]; ring
  have hGstrict (t u : UnitInterval) (ht : 0 < (t:ℝ)) :
      -R < (GM t u).re - z.re ∧ (GM t u).re - z.re < R := by
    have hT : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.property.2
    have h₁ := abs_le.mp (hg u).1
    have hh₁ := mul_le_mul_of_nonneg_left h₁.1 hT
    have hh₂ := mul_le_mul_of_nonneg_left h₁.2 hT
    have hh₃ := mul_pos ht hR
    simp [GM,G,diskChordAt,Complex.mul_re]
    constructor <;> nlinarith only [hh₁,hh₂,hh₃]
  have hFstrict (t u : UnitInterval) (ht : 0 < (t:ℝ)) :
      -R < (FM t u).im - z.im ∧ (FM t u).im - z.im < R := by
    have hT : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.property.2
    have h₁ := abs_le.mp (hf u).2
    have hh₁ := mul_le_mul_of_nonneg_left h₁.1 hT
    have hh₂ := mul_le_mul_of_nonneg_left h₁.2 hT
    have hh₃ := mul_pos ht hR
    simp [FM,F,diskChordAt]
    constructor <;> nlinarith only [hh₁,hh₂,hh₃]
  have hbnd (t : UnitInterval) (p : ParameterSquare) (hp : squareBoundary p) : H (t,p) ≠ 0 := by
    rcases p with ⟨s,u⟩
    by_cases ht : t = 0
    · subst t
      simpa only [H,FM,GM,diskChordAt_zero,sub_ne_zero] using hne s u
    have ht' : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
    intro hz
    have he : FM t s = GM t u := sub_eq_zero.mp hz
    rcases hp with rfl | rfl | rfl | rfl
    · have hq := hGstrict t u ht'
      rw [← he,hFre₀] at hq
      exact lt_irrefl _ hq.1
    · have hq := hGstrict t u ht'
      rw [← he,hFre₁] at hq
      exact lt_irrefl _ hq.2
    · have hq := hFstrict t s ht'
      rw [he,hGim₀] at hq
      exact lt_irrefl _ hq.1
    · have hq := hFstrict t s ht'
      rw [he,hGim₁] at hq
      exact lt_irrefl _ hq.2
  let p : ParameterSquare := (⟨1/2,by constructor <;> norm_num⟩,⟨1/2,by constructor <;> norm_num⟩)
  let A : ℝ × ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun q => ⟨2*R*q.1, -2*R*q.2⟩
      map_add' := by intro u v; apply Complex.ext <;> simp <;> ring
      map_smul' := by intro s q; apply Complex.ext <;> simp <;> ring }
  have hA : Function.Injective A := by
    intro u v huv
    have hr : 2*R*u.1 = 2*R*v.1 := congrArg Complex.re huv
    have hi : -2*R*u.2 = -2*R*v.2 := congrArg Complex.im huv
    apply Prod.ext
    · exact mul_left_cancel₀ (by positivity : 2*R ≠ 0) hr
    · exact mul_left_cancel₀ (by linarith : -2*R ≠ 0) hi
  have hAff (q : ParameterSquare) : H (1,q) = A ((q.1:ℝ)-(p.1:ℝ),(q.2:ℝ)-(p.2:ℝ)) := by
    simp only [H, FM, GM, diskChordAt_one, F, G]
    apply Complex.ext <;> simp [A,p,Complex.mul_re,Complex.mul_im] <;> ring
  obtain ⟨⟨s,u⟩,hz⟩ := square_homotopy_zero H hH hbnd p
    (by dsimp [p]; norm_num) A hA hAff
  exact hne s u (sub_eq_zero.mp (by simpa only [H,FM,GM,diskChordAt_zero] using hz))

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_corridor_box_incident
#print axioms Q23.Repair.UniformSupplyPortNetwork.connector_disjoint_nonincident_disk
#print axioms Q23.Repair.UniformSupplyPortNetwork.connector_disk_intersection
#print axioms Q23.Repair.uniformSupply_circle_edge_avoids_ports
#print axioms Q23.Repair.uniformSupply_circle_cut_path
#print axioms Q23.Repair.uniformSupply_local_circle_length
#print axioms Q23.Repair.UniformSupplyPortNetwork.local_ports_card
#print axioms Q23.Repair.UniformSupplyPortNetwork.local_open_spanning_path
#print axioms Q23.Repair.uniformSupply_saw_interval_support
#print axioms Q23.Repair.uniformSupply_alternating_tree_intervals_share_open
#print axioms Q23.Repair.uniformSupply_square_paths_intersect
