import RepairHarrisCommonExitProbabilitySpec
import HardInfinite
import Mathlib.Order.KonigLemma

open Set
namespace Q23.RepairPercolation.Harris

/-- Prefixes retain a fixed finite seed label throughout restriction,
rather than only remembering that some starting point existed. -/
@[ext] structure SeededExitPrefix {S : Type*} (root : S → Vertex)
    (A : Vertex → Vertex → Prop) (n : ℕ) where
  seed : S
  vertices : Fin (n+1) → Vertex
  start : vertices 0 = root seed
  simple : Function.Injective vertices
  edge : ∀ i : Fin n, A (vertices i.castSucc) (vertices i.succ)

namespace SeededExitPrefix

variable {S : Type*} {root : S → Vertex} {A : Vertex → Vertex → Prop}

def restrict {i j : ℕ} (h : i ≤ j) (p : SeededExitPrefix root A j) : SeededExitPrefix root A i where
  seed := p.seed
  vertices k := p.vertices ⟨k.val,by have := k.isLt; omega⟩
  start := p.start
  simple := fun k l h => Fin.ext (congrArg (Fin.val : Fin (j+1) → ℕ) (p.simple h))
  edge k := p.edge ⟨k.val,lt_of_lt_of_le k.isLt h⟩

theorem finite_level [Finite S] (hA : ∀ x y, A x y → latticeAdj x y) (n : ℕ) :
    Finite (SeededExitPrefix root A n) := by
  let map (p : SeededExitPrefix root A n) : (s : S) × SAW (root s) n :=
    ⟨p.seed,⟨p.vertices,p.start,fun i => hA _ _ (p.edge i),p.simple⟩⟩
  letI : ∀ s : S, Finite (SAW (root s) n) := fun s => finiteSAW (root s) n
  apply Finite.of_injective map
  intro p q he
  cases p
  cases q
  simp only [map,Sigma.mk.inj_iff] at he
  obtain ⟨rfl,h⟩ := he
  cases eq_of_heq h
  rfl

/-- A coherent sequence of finite simple prefixes with a fixed seed
yields a genuine infinite injective lattice ray. -/
theorem exists_infinite [Finite S] (hA : ∀ x y, A x y → latticeAdj x y)
    (prefixes : ∀ n, Nonempty (SeededExitPrefix root A n)) :
    ∃ (s : S) (f : ℕ → Vertex), f 0 = root s ∧ Function.Injective f ∧
      ∀ k, A (f k) (f (k+1)) := by
  classical
  letI : ∀ n : ℕ, Nonempty (SeededExitPrefix root A n) := prefixes
  letI : ∀ n : ℕ, Finite (SeededExitPrefix root A n) := finite_level hA
  obtain ⟨F,hF⟩ := exists_seq_forall_proj_of_forall_finite
    (α := SeededExitPrefix root A) (fun h p => p.restrict h)
    (by intro i a; ext <;> rfl)
    (by intro i j k hij hjk a; ext <;> rfl)
    (fun i a => Set.toFinite _)
  let f (k : ℕ) := (F k).vertices (Fin.last k)
  have diag (i j : ℕ) (h : i ≤ j) : f i = (F j).vertices ⟨i,by omega⟩ := by
    have he := congrArg (fun p : SeededExitPrefix root A i => p.vertices (Fin.last i)) (hF h)
    exact he.symm
  refine ⟨(F 0).seed,f,(F 0).start,?_,?_⟩
  · intro i j h
    let N := max i j
    have hi : i ≤ N := le_max_left _ _
    have hj : j ≤ N := le_max_right _ _
    rw [diag i N hi,diag j N hj] at h
    exact congrArg Fin.val ((F N).simple h)
  · intro k
    rw [diag k (k+1) (by omega)]
    exact (F (k+1)).edge (Fin.last k)

end SeededExitPrefix

theorem rooted_infinite_open_ray (ω : Environment) (v : Vertex) (hv : inInfiniteCluster ω v) :
    ∃ f : ℕ → Vertex, f 0 = v ∧ Function.Injective f ∧
      ∀ k, openAdj ω (f k) (f (k+1)) := by
  have hA (x y) (h : openAdj ω x y) : latticeAdj x y := h.choose
  have P (n : ℕ) : Nonempty (SeededExitPrefix (fun _ : Unit => v) (openAdj ω) n) := by
    obtain ⟨p,hp⟩ := exists_open_saw_of_infinite ω v n hv
    exact ⟨⟨(),p.vertices,p.start,p.injective,fun i => ⟨p.adjacent i,hp _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩⟩⟩
  obtain ⟨_,f,hf,hs,hh⟩ := SeededExitPrefix.exists_infinite hA P
  exact ⟨f,hf,hs,hh⟩

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.SeededExitPrefix.exists_infinite
#print axioms Q23.RepairPercolation.Harris.rooted_infinite_open_ray
