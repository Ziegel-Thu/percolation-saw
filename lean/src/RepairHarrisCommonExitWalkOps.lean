import RepairHarrisCommonExitNamedCuts
import Mathlib.Analysis.Convex.PathConnected

open Set
namespace Q23.RepairPercolation.Harris
namespace OpenTraceWalk
variable {d : Bool} {ω : Environment}

def start (p : OpenTraceWalk d ω) : Vertex := p.vertices 0
def finish (p : OpenTraceWalk d ω) : Vertex := p.vertices (Fin.last p.length)

def reverse (p : OpenTraceWalk d ω) : OpenTraceWalk d ω where
  length := p.length
  vertices i := p.vertices i.rev
  isOpen i := by
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact openAdj_symmetric ω (p.isOpen i.rev)

@[simp] theorem reverse_start (p : OpenTraceWalk d ω) : p.reverse.start = p.finish := by
  change p.vertices ((0 : Fin (p.length+1)).rev) = p.vertices (Fin.last p.length)
  rw [Fin.rev_zero]
@[simp] theorem reverse_finish (p : OpenTraceWalk d ω) : p.reverse.finish = p.start := by
  simp [reverse,start,finish]

theorem carrier_reverse (p : OpenTraceWalk d ω) : p.reverse.carrier = p.carrier := by
  ext x
  simp only [carrier,mem_iUnion,reverse,Fin.rev_castSucc,Fin.rev_succ]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.rev,by rw [segment_symm]; exact hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.rev,by rw [Fin.rev_rev,segment_symm]; exact hi⟩

private def appendVertex (p q : OpenTraceWalk d ω) (i : Fin (p.length+q.length+1)) : Vertex :=
  if h : i.val ≤ p.length then p.vertices ⟨i.val,by omega⟩
  else q.vertices ⟨i.val-p.length,by omega⟩

private theorem appendVertex_left (p q : OpenTraceWalk d ω) (i : Fin (p.length+1)) :
    appendVertex p q ⟨i.val,by have := i.isLt; omega⟩ = p.vertices i :=
  dif_pos (show i.val ≤ p.length by have := i.isLt; omega)

private theorem appendVertex_right (p q : OpenTraceWalk d ω) (e : p.finish = q.start)
    (j : Fin (q.length+1)) :
    appendVertex p q ⟨p.length+j.val,by have := j.isLt; omega⟩ = q.vertices j := by
  by_cases hj : j.val = 0
  · have hj' : j = 0 := Fin.ext hj
    subst j
    change appendVertex p q ⟨p.length + 0, _⟩ = q.start
    unfold appendVertex
    rw [dif_pos (show p.length+0 ≤ p.length by omega)]
    exact e
  · unfold appendVertex
    rw [dif_neg (show ¬ p.length+j.val ≤ p.length by omega)]
    congr 1
    exact Fin.ext (by simp)

def append (p q : OpenTraceWalk d ω) (e : p.finish = q.start) : OpenTraceWalk d ω where
  length := p.length+q.length
  vertices := appendVertex p q
  isOpen i := by
    by_cases hi : i.val < p.length
    · let j : Fin p.length := ⟨i.val,hi⟩
      have h₀ := appendVertex_left p q j.castSucc
      have h₁ := appendVertex_left p q j.succ
      exact h₀.symm ▸ h₁.symm ▸ p.isOpen j
    · let j : Fin q.length := ⟨i.val-p.length,by have := i.isLt; omega⟩
      have e₀ : i.castSucc = ⟨p.length+j.castSucc.val, by have := j.castSucc.isLt; omega⟩ :=
        Fin.ext (by simp [j]; omega)
      have e₁ : i.succ = ⟨p.length+j.succ.val, by have := j.succ.isLt; omega⟩ :=
        Fin.ext (by simp [j]; omega)
      exact e₀.symm ▸ e₁.symm ▸
        (appendVertex_right p q e j.castSucc).symm ▸
          (appendVertex_right p q e j.succ).symm ▸ q.isOpen j

@[simp] theorem append_start (p q : OpenTraceWalk d ω) (e : p.finish = q.start) :
    (p.append q e).start = p.start := appendVertex_left p q 0

@[simp] theorem append_finish (p q : OpenTraceWalk d ω) (e : p.finish = q.start) :
    (p.append q e).finish = q.finish := appendVertex_right p q e (Fin.last q.length)

theorem left_carrier_subset_append (p q : OpenTraceWalk d ω) (e : p.finish = q.start) :
    p.carrier ⊆ (p.append q e).carrier := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let j : Fin (p.append q e).length := ⟨i.val,by have := i.isLt; change i.val < p.length+q.length; omega⟩
  have h₀ : (p.append q e).vertices j.castSucc = p.vertices i.castSucc :=
    appendVertex_left p q i.castSucc
  have h₁ : (p.append q e).vertices j.succ = p.vertices i.succ :=
    appendVertex_left p q i.succ
  refine mem_iUnion.mpr ⟨j,?_⟩
  rw [h₀,h₁]
  exact hi

theorem right_carrier_subset_append (p q : OpenTraceWalk d ω) (e : p.finish = q.start) :
    q.carrier ⊆ (p.append q e).carrier := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let j : Fin (p.append q e).length := ⟨p.length+i.val,by have := i.isLt; change p.length+i.val < p.length+q.length; omega⟩
  have h₀ : (p.append q e).vertices j.castSucc = q.vertices i.castSucc :=
    appendVertex_right p q e i.castSucc
  have h₁ : (p.append q e).vertices j.succ = q.vertices i.succ :=
    appendVertex_right p q e i.succ
  refine mem_iUnion.mpr ⟨j,?_⟩
  rw [h₀,h₁]
  exact hi

/-- Concatenating the given geometric edges yields a continuous path
in their carrier, including the initial vertex in the zero-edge case. -/
theorem geometric {k : ℕ} (f : Fin (k+1) → ExitPlane) :
    ∃ p : Path (f 0) (f (Fin.last k)),
      range p ⊆ {f 0} ∪ ⋃ i : Fin k, segment ℝ (f i.castSucc) (f i.succ) := by
  induction k with
  | zero =>
    have z : Fin.last 0 = 0 := rfl
    rw [z]
    exact ⟨Path.refl _,by rw [Path.refl_range]; exact subset_union_left⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (fun i => f i.castSucc)
    change Path (f 0) (f (Fin.last k).castSucc) at p
    refine ⟨p.trans (Path.segment _ _),?_⟩
    rw [Path.trans_range,Path.range_segment]
    rintro x (hx | hx)
    · obtain hx | hx := hp hx
      · exact Or.inl hx
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨i.castSucc,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨Fin.last k,hx⟩)

end OpenTraceWalk
end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.OpenTraceWalk.left_carrier_subset_append
#print axioms Q23.RepairPercolation.Harris.OpenTraceWalk.right_carrier_subset_append
#print axioms Q23.RepairPercolation.Harris.OpenTraceWalk.carrier_reverse
#print axioms Q23.RepairPercolation.Harris.OpenTraceWalk.geometric
