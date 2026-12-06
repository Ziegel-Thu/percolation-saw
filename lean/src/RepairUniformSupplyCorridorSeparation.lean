import RepairUniformSupplyWindow
import RepairLocalFailureData

namespace Q23.Repair

/-- Coarse coordinates divide physical distances by 20 L, so the transverse
half-width L/4 of a corridor is exactly 1/80. -/
def uniformSupplyNormalizedCorridor (u : Vertex) (dir : Fin 2) : Set Plane :=
  {p | longCoordinate dir (latticePoint u) ≤ longCoordinate dir p ∧
    longCoordinate dir p ≤ longCoordinate dir (latticePoint u) + 1 ∧
    |transverseCoordinate dir p - transverseCoordinate dir (latticePoint u)| ≤ (1 : ℝ)/80}

def uniformSupplyUnitEnd (u : Vertex) (dir : Fin 2) : Vertex :=
  if dir.val = 0 then (u.1+1,u.2) else (u.1,u.2+1)

private theorem integer_close_eq (j k : ℤ) (h₁ : (j : ℝ) < (k : ℝ) + 1)
    (h₂ : (k : ℝ) < (j : ℝ) + 1) : j = k := by
  have hj : j < k + 1 := by exact_mod_cast h₁
  have hk : k < j + 1 := by exact_mod_cast h₂
  omega

private theorem integer_close_either (j k : ℤ) (h₁ : (j : ℝ) < (k : ℝ) + 2)
    (h₂ : (k : ℝ) < (j : ℝ) + 1) : j = k ∨ j = k+1 := by
  have hj : j < k + 2 := by exact_mod_cast h₁
  have hk : k < j + 1 := by exact_mod_cast h₂
  omega

private theorem parallel_corridors_overlap {a b c d : ℤ} {x y : ℝ}
    (h₀ : (a : ℝ) ≤ x ∧ x ≤ (a : ℝ) + 1 ∧ |y - b| ≤ 1/80)
    (h₁ : (c : ℝ) ≤ x ∧ x ≤ (c : ℝ) + 1 ∧ |y - d| ≤ 1/80)
    (hne : (a,b) ≠ (c,d)) :
    b = d ∧ ((a + 1 = c ∧ x = (c : ℝ)) ∨ (c + 1 = a ∧ x = (a : ℝ))) := by
  have hb := abs_le.mp h₀.2.2
  have hd := abs_le.mp h₁.2.2
  have he : b = d := integer_close_eq b d (by linarith) (by linarith)
  have hneq : a ≠ c := fun h => hne (Prod.ext h he)
  have hac : (a : ℝ) ≤ (c : ℝ) + 1 := h₀.1.trans h₁.2.1
  have hca : (c : ℝ) ≤ (a : ℝ) + 1 := h₁.1.trans h₀.2.1
  have hac' : a ≤ c + 1 := by exact_mod_cast hac
  have hca' : c ≤ a + 1 := by exact_mod_cast hca
  refine ⟨he, ?_⟩
  by_cases h : a < c
  · have h' : a + 1 = c := by omega
    have h'' : (a : ℝ) + 1 = (c : ℝ) := by exact_mod_cast h'
    exact Or.inl ⟨h',by linarith [h₀.2.1,h₁.1]⟩
  · have h' : c + 1 = a := by omega
    have h'' : (c : ℝ) + 1 = (a : ℝ) := by exact_mod_cast h'
    exact Or.inr ⟨h',by linarith [h₁.2.1,h₀.1]⟩

private theorem orthogonal_corridors_overlap {a b c d : ℤ} {x y : ℝ}
    (h₀ : (a : ℝ) ≤ x ∧ x ≤ (a : ℝ) + 1 ∧ |y - b| ≤ 1/80)
    (h₁ : (d : ℝ) ≤ y ∧ y ≤ (d : ℝ) + 1 ∧ |x - c| ≤ 1/80) :
    (c = a ∨ c = a+1) ∧ (b = d ∨ b = d+1) ∧ |x - c| ≤ 1/80 ∧ |y - b| ≤ 1/80 := by
  have hb := abs_le.mp h₀.2.2
  have hc := abs_le.mp h₁.2.2
  exact ⟨integer_close_either c a (by linarith [h₀.2.1]) (by linarith [h₀.1]),
    integer_close_either b d (by linarith [h₁.2.1]) (by linarith [h₁.1]), h₁.2.2,h₀.2.2⟩

/-- Any overlap of distinct positively oriented coarse corridors lies in the
tiny box around a shared coarse endpoint. Thus nonincident corridors are
disjoint. The statement includes both coordinate orientations. -/
theorem uniformSupply_normalized_corridors_overlap
    (u v : Vertex) (i j : Fin 2) (hne : (u,i) ≠ (v,j))
    (p : Plane) (hi : p ∈ uniformSupplyNormalizedCorridor u i)
    (hj : p ∈ uniformSupplyNormalizedCorridor v j) :
    ∃ z : Vertex, (z = u ∨ z = uniformSupplyUnitEnd u i) ∧
      (z = v ∨ z = uniformSupplyUnitEnd v j) ∧
      p ∈ geometricBox (latticePoint z) ((1 : ℝ)/80) := by
  fin_cases i <;> fin_cases j
  all_goals simp only [uniformSupplyNormalizedCorridor, Set.mem_setOf_eq, longCoordinate,
    transverseCoordinate, uniformSupplyUnitEnd, latticePoint] at hi hj
  all_goals norm_num at hi hj
  · have hnu : u ≠ v := fun h => hne (by rw [h])
    obtain ⟨he, ⟨h, hp⟩ | ⟨h,hp⟩⟩ := parallel_corridors_overlap hi hj hnu
    · exact ⟨v,Or.inr (Prod.ext h.symm he.symm),Or.inl rfl,
        by simp only [geometricBox, Set.mem_setOf_eq, latticePoint]; rw [hp,sub_self,abs_zero]; exact ⟨by norm_num,hj.2.2⟩⟩
    · exact ⟨u,Or.inl rfl,Or.inr (Prod.ext h.symm he),
        by simp only [geometricBox, Set.mem_setOf_eq, latticePoint]; rw [hp,sub_self,abs_zero]; exact ⟨by norm_num,hi.2.2⟩⟩
  · obtain ⟨ha,hb,hp,hq⟩ := orthogonal_corridors_overlap hi hj
    exact ⟨(v.1,u.2),ha.elim (fun h => Or.inl (Prod.ext h rfl))
        (fun h => Or.inr (Prod.ext h rfl)),
      hb.elim (fun h => Or.inl (Prod.ext rfl h)) (fun h => Or.inr (Prod.ext rfl h)),hp,hq⟩
  · obtain ⟨ha,hb,hp,hq⟩ := orthogonal_corridors_overlap hj hi
    exact ⟨(u.1,v.2),hb.elim (fun h => Or.inl (Prod.ext rfl h))
        (fun h => Or.inr (Prod.ext rfl h)),
      ha.elim (fun h => Or.inl (Prod.ext h rfl)) (fun h => Or.inr (Prod.ext h rfl)),hp,hq⟩
  · have hnu : (u.2,u.1) ≠ (v.2,v.1) := fun h => hne (by
      have he : u = v := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      rw [he])
    obtain ⟨he, ⟨h, hp⟩ | ⟨h,hp⟩⟩ := parallel_corridors_overlap hi hj hnu
    · exact ⟨v,Or.inr (Prod.ext he.symm h.symm),Or.inl rfl,
        by simp only [geometricBox, Set.mem_setOf_eq, latticePoint]; rw [hp,sub_self,abs_zero]; exact ⟨hj.2.2,by norm_num⟩⟩
    · exact ⟨u,Or.inl rfl,Or.inr (Prod.ext he h.symm),
        by simp only [geometricBox, Set.mem_setOf_eq, latticePoint]; rw [hp,sub_self,abs_zero]; exact ⟨hi.2.2,by norm_num⟩⟩

private noncomputable def normalizeSupplyPoint (x : Vertex) (L : ℕ) (p : Plane) : Plane :=
  ((p.1 - (x.1:ℝ))/(20*(L:ℝ)),(p.2 - (x.2:ℝ))/(20*(L:ℝ)))

private theorem uniformSupply_normalize_corridor (x u : Vertex) (L : ℕ) (hL : 1 ≤ L)
    (dir : Fin 2) (p : Plane) (hp : p ∈ localLongRectangle (uniformSupplySite L x u) L dir) :
    normalizeSupplyPoint x L p ∈ uniformSupplyNormalizedCorridor u dir := by
  let D : ℝ := 20 * (L:ℝ)
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hD : 0 < D := by dsimp [D]; positivity
  have hlo (y c t : ℝ) (h : c + D * t ≤ y) : t ≤ (y-c)/D :=
    (le_div_iff₀ hD).mpr (by linarith only [h, mul_comm t D])
  have hhi (y c t : ℝ) (h : y ≤ c + D * t + D) : (y-c)/D ≤ t+1 :=
    (div_le_iff₀ hD).mpr (by linarith only [h, add_mul t 1 D, one_mul D, mul_comm t D])
  have hab (y c t : ℝ) (h : |y - (c + D * t)| ≤ (L:ℝ)/4) :
      |(y-c)/D - t| ≤ 1/80 := by
    have he : (y-c)/D - t = (y - (c + D*t))/D := by field_simp; ring
    rw [he, abs_div, abs_of_pos hD]
    exact (div_le_iff₀ hD).mpr (by dsimp [D]; linarith)
  fin_cases dir
  all_goals
    simp only [localLongRectangle, uniformSupplySite, uniformSupplyNormalizedCorridor,
      longCoordinate, transverseCoordinate, normalizeSupplyPoint, latticePoint,
      endpointVertexPoint, Set.mem_setOf_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Prod.fst, Prod.snd] at hp ⊢
    norm_num at hp ⊢
    exact ⟨hlo _ _ _ hp.1,hhi _ _ _ hp.2.1,hab _ _ _ hp.2.2⟩

/-- One physical translated coarse lattice: any overlap between distinct
corridors lies in the L/4 box of a shared endpoint. -/
theorem uniformSupply_physical_corridors_overlap
    (x u v : Vertex) (L : ℕ) (hL : 1 ≤ L) (i j : Fin 2) (hne : (u,i) ≠ (v,j))
    (p : Plane) (hi : p ∈ localLongRectangle (uniformSupplySite L x u) L i)
    (hj : p ∈ localLongRectangle (uniformSupplySite L x v) L j) :
    ∃ z : Vertex, (z = u ∨ z = uniformSupplyUnitEnd u i) ∧
      (z = v ∨ z = uniformSupplyUnitEnd v j) ∧
      p ∈ geometricBox (latticePoint (uniformSupplySite L x z)) ((L:ℝ)/4) := by
  obtain ⟨z,hu,hv,hp⟩ := uniformSupply_normalized_corridors_overlap u v i j hne _
    (uniformSupply_normalize_corridor x u L hL i p hi)
    (uniformSupply_normalize_corridor x v L hL j p hj)
  refine ⟨z,hu,hv,?_⟩
  let D : ℝ := 20 * (L:ℝ)
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hD : 0 < D := by dsimp [D]; positivity
  have hab (y c t : ℝ) (h : |(y-c)/D - t| ≤ 1/80) :
      |y - (c + D * t)| ≤ (L:ℝ)/4 := by
    have he : (y-c)/D - t = (y - (c + D*t))/D := by field_simp; ring
    rw [he, abs_div, abs_of_pos hD] at h
    have hh := (div_le_iff₀ hD).mp h
    dsimp [D] at hh
    linarith
  simp only [geometricBox, latticePoint, uniformSupplySite, Set.mem_setOf_eq,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Prod.fst, Prod.snd]
  exact ⟨hab _ _ _ hp.1,hab _ _ _ hp.2⟩

/-- After trimming each corridor's trace out of its endpoint boxes, all
distinct traces are disjoint, even when their corridors are incident. -/
theorem uniformSupply_trimmed_corridors_disjoint
    (x u v : Vertex) (L : ℕ) (hL : 1 ≤ L) (i j : Fin 2) (hne : (u,i) ≠ (v,j))
    (S T : Set Plane)
    (hS : S ⊆ localLongRectangle (uniformSupplySite L x u) L i)
    (hT : T ⊆ localLongRectangle (uniformSupplySite L x v) L j)
    (hu : Disjoint S (geometricBox (latticePoint (uniformSupplySite L x u)) ((L:ℝ)/4)))
    (hu' : Disjoint S
      (geometricBox (latticePoint (uniformSupplySite L x (uniformSupplyUnitEnd u i))) ((L:ℝ)/4))) :
    Disjoint S T := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨z,hz,_,hzB⟩ := uniformSupply_physical_corridors_overlap x u v L hL i j hne p (hS hp) (hT hq)
  rcases hz with rfl | rfl
  · exact Set.disjoint_left.mp hu hp hzB
  · exact Set.disjoint_left.mp hu' hp hzB

end Q23.Repair

#print axioms Q23.Repair.uniformSupply_normalized_corridors_overlap
#print axioms Q23.Repair.uniformSupply_physical_corridors_overlap
#print axioms Q23.Repair.uniformSupply_trimmed_corridors_disjoint
