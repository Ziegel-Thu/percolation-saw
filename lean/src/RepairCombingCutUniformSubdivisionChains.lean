import RepairCombingCutUniformSubdivisionRedraw
import Schoenflies.Graph.PathGraph

open Set unitInterval Schoenflies
open scoped Graph
namespace Q23.Repair
local notation "E" => Schoenflies.Plane

noncomputable def indexedSplitVertex {β : Type*} (a : β → ℝ → E) (e : β) (n i : ℕ) : E :=
  a e ((i:ℝ)/n)

def indexedSliceChain {β : Type*} {G : Graph E β} (e : ↑E(G)) (n i : ℕ) :
    (k : ℕ) → i+k ≤ n → List (IndexedSliceEdge G n)
  | 0, _ => []
  | k+1, hab =>
    (e,⟨i,by omega⟩) :: indexedSliceChain e n (i+1) k (by omega)

theorem indexedSplitVertex_mem {β : Type*} {G : Graph E β} (a : β → ℝ → E)
    (e : ↑E(G)) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    indexedSplitVertex a e.val n i ∈ V(indexedSliceGraph G n a) := by
  rcases lt_or_eq_of_le hi with h|he
  · refine Or.inr (Or.inl ⟨(e,⟨i,h⟩),?_⟩)
    simp [indexedSliceArc,indexedSplitTime,indexedSplitVertex]
  · subst i
    refine Or.inr (Or.inr ⟨(e,⟨n-1,by omega⟩),?_⟩)
    -- The coordinates (n-1)+1 and n are exactly the same numbered endpoint.
    have hh : (((n-1:ℕ):ℝ)+1) = (n:ℝ) := by exact_mod_cast (show n-1+1=n by omega)
    change a e.val ((((n-1:ℕ):ℝ)+1)/n) = a e.val ((n:ℝ)/n)
    rw [hh]

private theorem splitVertex_inj {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) (e : ↑E(G)) {n i j : ℕ} (hn : 0 < n)
    (hi : i ≤ n) (hj : j ≤ n)
    (eq : indexedSplitVertex a e.val n i = indexedSplitVertex a e.val n j) : i = j := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh (k : ℕ) (hk : k ≤ n) : (k:ℝ)/n ∈ I :=
    ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast hk)⟩
  have he := (h.edge_param e.property).2.1 (hh i hi) (hh j hj) eq
  have he' := (div_left_inj' hn'.ne').mp he
  exact_mod_cast he'

/-- Every integer block is an actual simple path in the uniform
subdivision and carries exactly its numbered original-edge positions. -/
theorem indexedSliceChain_path_vertices {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) (e : ↑E(G)) {n : ℕ} (hn : 0 < n)
    (i k : ℕ) (hb : i+k ≤ n) :
    let G' := indexedSliceGraph G n a
    let p := indexedSplitVertex a e.val n
    let l := indexedSliceChain e n i k hb
    G'.IsPath (p i) l (p (i+k)) ∧
      ∀ x, x ∈ G'.walkVertices (p i) l ↔ ∃ j, i ≤ j ∧ j ≤ i+k ∧ p j = x := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero,indexedSliceChain]
    refine ⟨.nil (indexedSplitVertex_mem a e hn (by omega)),?_⟩
    intro x
    rw [Graph.walkVertices_nil,Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨i,le_rfl,le_rfl,rfl⟩
    · rintro ⟨j,h1,h2,he⟩
      have : j = i := by omega
      subst j
      exact he.symm
  | succ k ih =>
    let p := indexedSplitVertex a e.val n
    let G' := indexedSliceGraph G n a
    let q : IndexedSliceEdge G n := (e,⟨i, by omega⟩)
    have hl : G'.IsLink q (p i) (p (i+1)) := by
      apply Or.inl
      constructor
      · simp [q,p,indexedSplitVertex,indexedSliceArc,indexedSplitTime]
      · simp [q,p,indexedSplitVertex,indexedSliceArc,indexedSplitTime]
    obtain ⟨hP,hV⟩ := ih (i+1) (by omega)
    have hFresh : p i ∉ G'.walkVertices (p (i+1)) (indexedSliceChain e n (i+1) k (by omega)) := by
      intro hx
      obtain ⟨j,h1,h2,eq⟩ := (hV (p i)).1 hx
      have ij : j = i := splitVertex_inj h e hn (by omega) (by omega) eq
      omega
    have he : i + (k+1) = i+1+k := by omega
    refine ⟨?_,?_⟩
    · change G'.IsPath (p i) (q :: indexedSliceChain e n (i+1) k (by omega)) (p (i+(k+1)))
      rw [he]
      exact .cons hl hP hFresh
    · intro x
      change x ∈ G'.walkVertices (p i) (q :: indexedSliceChain e n (i+1) k (by omega)) ↔ _
      rw [Graph.walkVertices_cons hl,Set.mem_insert_iff,hV]
      constructor
      · rintro (rfl|⟨j,h1,h2,e⟩)
        · exact ⟨i,le_rfl,by omega,rfl⟩
        · exact ⟨j,by omega,by omega,e⟩
      · rintro ⟨j,h1,h2,e⟩
        by_cases hi : j = i
        · subst j
          exact Or.inl e.symm
        · exact Or.inr ⟨j,by omega,by omega,e⟩

theorem indexedSliceChain_mem_iff {β : Type*} {G : Graph E β}
    (e : ↑E(G)) {n i k : ℕ} (h : i+k ≤ n) (q : IndexedSliceEdge G n) :
    q ∈ indexedSliceChain e n i k h ↔ q.1 = e ∧ i ≤ q.2.val ∧ q.2.val < i+k := by
  induction k generalizing i with
  | zero => simp [indexedSliceChain]
  | succ k ih =>
    change (q ∈ (e,⟨i,by omega⟩) :: indexedSliceChain e n (i+1) k (by omega)) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨h1,h2,h3⟩)
      · exact ⟨rfl,le_rfl,by change i < i+(k+1); omega⟩
      · exact ⟨h1,by omega,by omega⟩
    · rintro ⟨h1,h2,h3⟩
      by_cases he : q.2.val = i
      · exact Or.inl (Prod.ext h1 (Fin.ext he))
      · exact Or.inr ⟨h1,by omega,by omega⟩

/-- The full slice chain of a named old edge is an actual simple path
between its original endpoints and has exactly its unredrawn arc image. -/
theorem indexedSliceChain_full {β : Type*} {G : Graph E β} {a : β → ℝ → E}
    (h : Graph.IsDrawing G a) (e : ↑E(G)) {n : ℕ} (hn : 0 < n) :
    let l := indexedSliceChain e n 0 n (by omega)
    (indexedSliceGraph G n a).IsPath (a e.val 0) l (a e.val 1) ∧
      Graph.edgesCover (indexedSliceArc n a) l = Graph.edgeArc a e.val := by
  let l := indexedSliceChain e n 0 n (by omega)
  obtain ⟨P,_⟩ := indexedSliceChain_path_vertices h e hn 0 n (by omega)
  have hP : (indexedSliceGraph G n a).IsPath (a e.val 0) l (a e.val 1) := by
    simpa [l,indexedSplitVertex,show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne'] using P
  refine ⟨hP,?_⟩
  rw [← indexedSliceArc_iUnion hn e]
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,hm⟩ := Graph.mem_edgesCover_iff.mp hp
    obtain ⟨rfl,_,_⟩ := (indexedSliceChain_mem_iff e (by omega) q).mp hq
    exact mem_iUnion.mpr ⟨q.2,hm⟩
  · intro hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact Graph.mem_edgesCover ((indexedSliceChain_mem_iff e (by omega) (e,j)).mpr
      ⟨rfl,by omega,by simpa using j.isLt⟩) hj

end Q23.Repair
#print axioms Q23.Repair.indexedSliceChain_path_vertices
#print axioms Q23.Repair.indexedSliceChain_full
