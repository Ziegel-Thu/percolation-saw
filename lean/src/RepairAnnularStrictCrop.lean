import RepairAnnularSmallerLinkage

open Set
namespace Q23.Repair.AnnularSlit
noncomputable section
variable {G : FiniteMultigraph} {m n : ℕ} {A : AnnularPointGrid G n}

def middleRow (hm : m+1 ≤ n) (i : Fin (2*m+2)) : Fin (2*n+2) :=
  ⟨if i.val = 2*m+1 then 2*n else i.val+1,
    by split_ifs <;> have := i.isLt <;> omega⟩

theorem middleRow_mono (hm : m+1 ≤ n) : StrictMono (middleRow hm) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hh : i.val < j.val := h
  change (if i.val = 2*m+1 then 2*n else i.val+1) <
    (if j.val = 2*m+1 then 2*n else j.val+1)
  split_ifs <;> omega

theorem middleRow_internal (hm : m+1 ≤ n) (r : Fin (2*m+2)) :
    0 < (middleRow hm r).val ∧ (middleRow hm r).val < 2*n+1 := by
  have := r.isLt
  simp only [middleRow]
  split_ifs <;> omega

def loRow (hm : m+1 ≤ n) := middleRow hm 0
def hiRow (hm : m+1 ≤ n) := middleRow hm (Fin.last (2*m+1))

structure InteriorRail (A : AnnularPointGrid G n) (lo hi : Fin (2*n+2)) (t : Fin (2*n+2)) where
  cut : AnnularRailInterval (A.rail t) (A.contact lo t) (A.contact hi t)
  length_eq : cut.path.length = (A.contact hi t).val - (A.contact lo t).val
  aligned : ∀ k : Fin (cut.path.length+1), ∃ j : Fin ((A.rail t).length+1),
    j.val = (A.contact lo t).val + k.val ∧ cut.path.vertex k = (A.rail t).vertex j

theorem interiorRail_exists (A : AnnularPointGrid G n) (lo hi : Fin (2*n+2))
    (h : lo.val ≤ hi.val) (t : Fin (2*n+2)) : Nonempty (InteriorRail A lo hi t) := by
  have h' : (A.contact lo t).val ≤ (A.contact hi t).val := by
    rcases lt_or_eq_of_le h with h | h
    · exact (A.contact_order lo hi t h).le
    · rw [show lo = hi from Fin.ext h]
  obtain ⟨Q,hL,hS,hF,hV,hE,hq⟩ := (A.rail t).interval_aligned _ _ h'
  exact ⟨⟨⟨Q,hS,hF,hV,hE⟩,hL,hq⟩⟩

namespace InteriorRail
variable {lo hi t : Fin (2*n+2)} (F : InteriorRail A lo hi t)

def reindex (i : Fin ((A.rail t).length+1))
    (hl : (A.contact lo t).val ≤ i.val) (hh : i.val ≤ (A.contact hi t).val) :
    Fin (F.cut.path.length+1) :=
  ⟨i.val-(A.contact lo t).val,by rw [F.length_eq]; omega⟩

theorem reindex_vertex (i : Fin ((A.rail t).length+1)) (hl) (hh) :
    F.cut.path.vertex (F.reindex i hl hh) = (A.rail t).vertex i := by
  obtain ⟨j,hj,hv⟩ := F.aligned (F.reindex i hl hh)
  have he : j = i := Fin.ext (by change j.val = (A.contact lo t).val +
    (i.val-(A.contact lo t).val) at hj; omega)
  exact hv.trans (congrArg (A.rail t).vertex he)
end InteriorRail

private theorem jle (hm : m+1 ≤ n) (i j : Fin (2*m+2)) (h : i ≤ j)
    (t : Fin (2*n+2)) :
    (A.contact (middleRow hm i) t).val ≤ (A.contact (middleRow hm j) t).val := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (A.contact_order _ _ _ (middleRow_mono hm h)).le
  · exact le_rfl

def cropRail (hm : m+1 ≤ n) (t : Fin (2*n+2)) :
    InteriorRail A (loRow hm) (hiRow hm) t :=
  Classical.choice (interiorRail_exists A _ _ ((middleRow_mono hm).monotone (Fin.zero_le _)) t)

private def cropContact (hm : m+1 ≤ n) (r : Fin (2*m+2)) (t : Fin (2*n+2)) :
    Fin ((cropRail (A := A) hm t).cut.path.length+1) :=
  (cropRail hm t).reindex (A.contact (middleRow hm r) t)
    (jle hm 0 r (Fin.zero_le _) t) (jle hm r _ (Fin.le_last _) t)

private theorem cropContact_vertex (hm : m+1 ≤ n) (r : Fin (2*m+2)) (t : Fin (2*n+2)) :
    (cropRail (A := A) hm t).cut.path.vertex (cropContact hm r t) = A.point (middleRow hm r) t :=
  (cropRail hm t).reindex_vertex _ _ _

local instance (r : Fin (2*n+2)) : NeZero (A.row r).length :=
  ⟨by have := (A.row r).length_ge_two; omega⟩

def strictCrop (D : AnnularGridCoordinates A) (hm : m+1 ≤ n)
    (f : Fin (2*m+2) ↪o Fin (2*n+2)) : AnnularPointGrid G m where
  row := fun r => rotateCircle (A.row (middleRow hm r)) (D.rowIndex (middleRow hm r) (f 0))
  rail := fun t => (cropRail (A := A) hm (f t)).cut.path
  contact := fun r t => cropContact hm r (f t)
  contact_exact := by
    intro r t
    rw [rotateCircle_vertexSet,cropContact_vertex]
    ext v
    constructor
    · rintro ⟨hv,hw⟩
      exact Set.mem_singleton_iff.mpr (A.row_rail_unique (middleRow hm r) (f t)
        hv ((cropRail hm (f t)).cut.vertex_subset hw))
    · intro hv
      rw [Set.mem_singleton_iff.mp hv]
      exact ⟨A.point_row _ _,⟨cropContact hm r (f t),cropContact_vertex hm r (f t)⟩⟩
  contact_order := by
    intro r q t h
    have h' := A.contact_order _ _ (f t) (middleRow_mono hm h)
    have h0 := jle (A := A) hm 0 r (Fin.zero_le _) (f t)
    change (A.contact (middleRow hm r) (f t)).val - (A.contact (loRow hm) (f t)).val <
      (A.contact (middleRow hm q) (f t)).val - (A.contact (loRow hm) (f t)).val
    exact Nat.sub_lt_sub_right h0 h'
  rows_disjoint := by
    intro r q h
    simp only [rotateCircle_vertexSet]
    exact A.rows_disjoint _ _ ((middleRow_mono hm).injective.ne h)
  rails_disjoint := fun r q h => (A.rails_disjoint _ _ (f.injective.ne h)).mono
    (cropRail hm (f r)).cut.vertex_subset (cropRail hm (f q)).cut.vertex_subset

def strictCropCoords (D : AnnularGridCoordinates A) (hm : m+1 ≤ n)
    (f : Fin (2*m+2) ↪o Fin (2*n+2)) : AnnularGridCoordinates (strictCrop D hm f) where
  rowIndex := fun r t => D.rowIndex (middleRow hm r) (f t) - D.rowIndex (middleRow hm r) (f 0)
  rowPoint := by
    intro r t
    change (A.row (middleRow hm r)).vertex
      (D.rowIndex (middleRow hm r) (f 0) +
        (D.rowIndex (middleRow hm r) (f t)-D.rowIndex (middleRow hm r) (f 0))) =
      (cropRail hm (f t)).cut.path.vertex (cropContact hm r (f t))
    rw [cropContact_vertex]
    simpa using D.rowPoint (middleRow hm r) (f t)
  rowZero := by
    intro r
    change (D.rowIndex (middleRow hm r) (f 0) - D.rowIndex (middleRow hm r) (f 0)).val = 0
    simp
  rowStrict := by
    intro r i j h
    let g := D.rowIndex (middleRow hm r) ∘ f
    have hg : StrictMono g := (D.rowStrict _).comp f.strictMono
    change (g i-g 0).val < (g j-g 0).val
    have hi := hg.monotone (Fin.zero_le i)
    have hj := hg.monotone (Fin.zero_le j)
    rw [Fin.sub_val_of_le hi,Fin.sub_val_of_le hj]
    exact Nat.sub_lt_sub_right hi (hg h)
  railZero := by
    intro t
    apply Fin.ext
    change (A.contact (loRow hm) (f t)).val - (A.contact (loRow hm) (f t)).val = 0
    simp
  railLast := by
    intro t
    apply Fin.ext
    change (A.contact (hiRow hm) (f t)).val - (A.contact (loRow hm) (f t)).val =
      (cropRail hm (f t)).cut.path.length
    exact (cropRail hm (f t)).length_eq.symm

#print axioms strictCropCoords
end
end Q23.Repair.AnnularSlit
