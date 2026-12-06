import RepairUniformSupplyRayFromSide
import RepairUniformSupplyShellGeometry

open Set
namespace Q23.Repair

/-- The true point where the vertical lattice bond crosses a half-level. -/
noncomputable def uniformSupply_rayMidpoint (i j : ℤ) : Plane := ((i:ℝ),(j:ℝ)+1/2)

theorem uniformSupply_cellSide_iff_midpoint (C : EndpointLatticeCircle) (i j : ℤ) :
    C.crossesCellSide i j ↔ uniformSupply_rayMidpoint i j ∈ C.disk.boundary := by
  have hh : uniformSupply_rayMidpoint i j ∈ (Ioo ((i:ℝ)-1) ((i:ℝ)+1)).prod
      (Ioo (j:ℝ) ((j:ℝ)+1)) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> unfold uniformSupply_rayMidpoint <;> dsimp <;> linarith
  rw [C.boundary_in_cell_window i j _ hh]
  exact ⟨fun h => ⟨rfl,h⟩, And.right⟩

theorem uniformSupply_trace_halfLevel_iff {s : Vertex} {n : ℕ} (P : SAW s n) (i j : ℤ) :
    uniformSupply_rayMidpoint i j ∈ endpointWalkTrace P ↔
      ∃ k : Fin n, (P.vertices k.castSucc).1 = i ∧
        uniformSupply_levelCrossing j (P.vertices k.castSucc) (P.vertices k.succ) ≠ 0 := by
  constructor
  · rintro (⟨k,_,_,hk⟩|⟨k,_,_,hk⟩)
    · have h : (j:ℝ)+1/2 = ((P.vertices k).2:ℝ) := congrArg Prod.snd hk
      have hlo : j < (P.vertices k).2 := by
        exact_mod_cast (show (j:ℝ) < ((P.vertices k).2:ℝ) by linarith)
      have hhi : (P.vertices k).2 < j+1 := by
        have hh : ((P.vertices k).2:ℝ) < ((j+1:ℤ):ℝ) := by push_cast; linarith
        exact_mod_cast hh
      omega
    · let u := P.vertices k.castSucc
      let v := P.vertices k.succ
      change uniformSupply_rayMidpoint i j ∈ segment ℝ (endpointVertexPoint u)
        (endpointVertexPoint v) at hk
      obtain ⟨a,b,ha,hb,hab,hp⟩ := hk
      have hp₁ := congrArg Prod.fst hp
      have hp₂ := congrArg Prod.snd hp
      change a*(u.1:ℝ)+b*(v.1:ℝ) = (i:ℝ) at hp₁
      change a*(u.2:ℝ)+b*(v.2:ℝ) = (j:ℝ)+1/2 at hp₂
      have hcross : uniformSupply_levelCrossing j u v ≠ 0 := by
        intro hc
        unfold uniformSupply_levelCrossing uniformSupply_heightIndicator at hc
        by_cases hv : j < v.2
        · by_cases hu : j < u.2
          · have hu' : (j:ℝ)+1 ≤ (u.2:ℝ) := by
              have hh : j+1 ≤ u.2 := by omega
              exact_mod_cast hh
            have hv' : (j:ℝ)+1 ≤ (v.2:ℝ) := by
              have hh : j+1 ≤ v.2 := by omega
              exact_mod_cast hh
            have hh : a*((j:ℝ)+1)+b*((j:ℝ)+1) ≤ a*(u.2:ℝ)+b*(v.2:ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
            rw [← add_mul,hab,one_mul,hp₂] at hh
            linarith
          · simp [hv,hu] at hc
        · by_cases hu : j < u.2
          · simp [hu,hv] at hc
          · have hu' : (u.2:ℝ) ≤ j := by exact_mod_cast (le_of_not_gt hu)
            have hv' : (v.2:ℝ) ≤ j := by exact_mod_cast (le_of_not_gt hv)
            have hh : a*(u.2:ℝ)+b*(v.2:ℝ) ≤ a*(j:ℝ)+b*(j:ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
            rw [← add_mul,hab,one_mul,hp₂] at hh
            linarith
      obtain ⟨x,hh⟩ := (uniformSupply_levelCrossing_xy (P.adjacent k) j).mp hcross
      have hux : u.1 = x := hh.elim (fun h => congrArg Prod.fst h.1) (fun h => congrArg Prod.fst h.1)
      have hvx : v.1 = x := hh.elim (fun h => congrArg Prod.fst h.2) (fun h => congrArg Prod.fst h.2)
      have hxi : (x:ℝ) = i := by rw [hux,hvx,← add_mul,hab,one_mul] at hp₁; exact hp₁
      exact ⟨k,hux.trans (by exact_mod_cast hxi),hcross⟩
  · rintro ⟨k,hk,hcross⟩
    obtain ⟨x,hx⟩ := (uniformSupply_levelCrossing_xy (P.adjacent k) j).mp hcross
    refine Or.inr ⟨k,by omega,k.isLt,?_⟩
    rcases hx with ⟨hu,hv⟩|⟨hu,hv⟩
    all_goals
      have hx : x = i := (congrArg Prod.fst hu).symm.trans hk
      rw [hu,hv,hx]
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      apply Prod.ext
      · change (1/2:ℝ)*i+(1/2:ℝ)*i = i; ring
      · simp only [endpointVertexPoint,uniformSupply_rayMidpoint,Prod.snd,Prod.smul_mk,Prod.mk_add_mk,
          smul_eq_mul,Int.cast_add,Int.cast_one]
        ring

/-- The winding witness from a real east-side path and exclusion of the
other sides at the ray. No assumption about extra excursions in that side
path is needed. -/
theorem uniformSupply_faceCenter_inside_of_midpoint_cover
    (C : EndpointLatticeCircle) (i j right : ℤ) (hr : i < right)
    {s : Vertex} {n : ℕ} (P : SAW s n) (hs : s.2 ≤ j) (hf : j < (P.vertices (Fin.last n)).2)
    (hRight : ∀ p ∈ C.disk.boundary, p.1 ≤ (right:ℝ))
    (hP : ∀ p ∈ endpointWalkTrace P, (i:ℝ) < p.1 ∧ p.1 ≤ (right:ℝ))
    (hCover : ∀ col : ℤ, i < col → col ≤ right →
      (uniformSupply_rayMidpoint col j ∈ C.disk.boundary ↔
        uniformSupply_rayMidpoint col j ∈ endpointWalkTrace P)) :
    latticeFaceCenter i j ∈ C.disk.openDisk := by
  let N := (right-i).toNat
  have hN : (N:ℤ) = right-i := Int.toNat_of_nonneg (by omega)
  have hEnd : latticeFaceCenter (i+(N:ℤ)) j ∉ C.disk.openDisk := by
    intro h
    have h' : latticeFaceCenter (i+(N:ℤ)) j ∈ C.disk.closedDisk := by
      rw [← C.disk.closure_openDisk]
      exact subset_closure h
    have hb := C.disk.closedDisk_fst_le_of_boundary (right:ℝ) hRight _ h'
    change (((i+(N:ℤ):ℤ):ℝ)+1/2) ≤ right at hb
    rw [show i+(N:ℤ)=right by omega] at hb
    linarith
  apply uniformSupply_faceCenter_inside_from_side_path C i j N P hs hf hEnd
  · intro e he
    have hp := hP _ ((uniformSupply_trace_halfLevel_iff P (P.vertices e.castSucc).1 j).mpr
      ⟨e,rfl,he⟩)
    have hlr : (i:ℝ) < ((P.vertices e.castSucc).1:ℝ) := hp.1
    have hhr : ((P.vertices e.castSucc).1:ℝ) ≤ (right:ℝ) := hp.2
    have hl : i < (P.vertices e.castSucc).1 := by exact_mod_cast hlr
    have hh : (P.vertices e.castSucc).1 ≤ right := by exact_mod_cast hhr
    exact ⟨hl,by omega⟩
  · intro k hk
    rw [uniformSupply_cellSide_iff_midpoint, hCover _ (by omega) (by omega),
      uniformSupply_trace_halfLevel_iff]

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_trace_halfLevel_iff
#print axioms Q23.Repair.uniformSupply_faceCenter_inside_of_midpoint_cover
