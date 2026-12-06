import RepairCombingCutRiverGeometry
import RepairGridCutSubcycle

open Set
namespace Q23.Repair

private theorem annular_distance_cases {n : ℕ} (a b : Fin n) :
    cycleForwardDistance n a b =
      if a.val ≤ b.val then b.val-a.val else b.val+n-a.val := by
  unfold cycleForwardDistance
  split_ifs with h
  · have heq : b.val+n-a.val = n+(b.val-a.val) := by omega
    rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)]

private theorem annular_distance_inj_left {n : ℕ} (a b x : Fin n)
    (h : cycleForwardDistance n a x = cycleForwardDistance n b x) : a = b := by
  apply Fin.ext
  have := a.isLt
  have := b.isLt
  have := x.isLt
  simp only [annular_distance_cases] at h
  split_ifs at h <;> omega

private theorem annular_distance_inj_right {n : ℕ} (a x y : Fin n)
    (h : cycleForwardDistance n a x = cycleForwardDistance n a y) : x = y := by
  apply Fin.ext
  have := a.isLt
  have := x.isLt
  have := y.isLt
  simp only [annular_distance_cases] at h
  split_ifs at h <;> omega

private theorem annular_distance_self {n : ℕ} (x : Fin n) :
    cycleForwardDistance n x x = 0 := by simp [annular_distance_cases]

private theorem annular_distance_pos {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    0 < cycleForwardDistance n a b := by
  by_contra! h
  exact hab (annular_distance_inj_right a a b (by rw [annular_distance_self]; omega))

private theorem annular_distance_sub_left {n : ℕ} (a b x : Fin n)
    (h : cycleForwardDistance n a b ≤ cycleForwardDistance n a x) :
    cycleForwardDistance n b x =
      cycleForwardDistance n a x - cycleForwardDistance n a b := by
  have := a.isLt
  have := b.isLt
  have := x.isLt
  simp only [annular_distance_cases] at h ⊢
  split_ifs at * <;> omega

private theorem annular_distance_sub_right {n : ℕ} (a b x : Fin n)
    (h : cycleForwardDistance n b x ≤ cycleForwardDistance n a x) :
    cycleForwardDistance n a b =
      cycleForwardDistance n a x - cycleForwardDistance n b x := by
  have := a.isLt
  have := b.isLt
  have := x.isLt
  simp only [annular_distance_cases] at h ⊢
  split_ifs at * <;> omega

/-- Oriented cyclic intervals between consecutive true boundary markers.
The identity of the edge at the first marker is not lost. -/
def AnnularContactInterval {n : ℕ} (mark : Set (Fin n)) :=
  {ab : Fin n × Fin n // ab.1 ∈ mark ∧ ab.2 ∈ mark ∧ ab.1 ≠ ab.2 ∧
    ∀ j : Fin n, j ∈ mark → 0 < cycleForwardDistance n ab.1 j →
      cycleForwardDistance n ab.2 j ≠ 0 →
      cycleForwardDistance n ab.1 ab.2 ≤ cycleForwardDistance n ab.1 j}

namespace AnnularContactInterval

variable {n : ℕ} {mark : Set (Fin n)}

def left (P : AnnularContactInterval mark) : Fin n := P.val.1
def right (P : AnnularContactInterval mark) : Fin n := P.val.2

def ContainsEdge (P : AnnularContactInterval mark) (j : Fin n) : Prop :=
  cycleForwardDistance n P.left j < cycleForwardDistance n P.left P.right

def ContainsInnerVertex (P : AnnularContactInterval mark) (j : Fin n) : Prop :=
  0 < cycleForwardDistance n P.left j ∧ P.ContainsEdge j

theorem inner_vertex_is_not_marker (P : AnnularContactInterval mark) {j : Fin n}
    (hj : P.ContainsInnerVertex j) : j ∉ mark := by
  intro hm
  have hn : cycleForwardDistance n P.right j ≠ 0 := by
    intro h
    have heq := annular_distance_inj_right P.right _ _ (h.trans (annular_distance_self _).symm)
    rw [heq] at hj
    exact (lt_irrefl _ hj.2)
  exact (not_le_of_gt hj.2) (P.property.2.2.2 j hm hj.1 hn)

private theorem backward_minimal (P : AnnularContactInterval mark) {j : Fin n}
    (hj : P.ContainsEdge j) (c : Fin n) (hc : c ∈ mark) :
    cycleForwardDistance n P.left j ≤ cycleForwardDistance n c j := by
  by_contra! h
  have hdist := annular_distance_sub_right P.left c j h.le
  have hpos : 0 < cycleForwardDistance n P.left c := by omega
  have hlt : cycleForwardDistance n P.left c < cycleForwardDistance n P.left P.right := by
    unfold ContainsEdge at hj
    omega
  exact P.inner_vertex_is_not_marker ⟨hpos,hlt⟩ hc

/-- A particular indexed PHYSICAL source edge belongs to at most one interval. -/
theorem edge_unique (P Q : AnnularContactInterval mark) {j : Fin n}
    (hp : P.ContainsEdge j) (hq : Q.ContainsEdge j) : P = Q := by
  have hleft := annular_distance_inj_left P.left Q.left j
    (le_antisymm (P.backward_minimal hp Q.left Q.property.1)
      (Q.backward_minimal hq P.left P.property.1))
  have hright : P.right = Q.right := by
    apply annular_distance_inj_right P.left
    apply le_antisymm
    · by_contra! h
      have hp' : P.ContainsInnerVertex Q.right :=
        ⟨annular_distance_pos (show P.left ≠ Q.right from hleft.symm ▸ Q.property.2.2.1),h⟩
      exact P.inner_vertex_is_not_marker hp' Q.property.2.1
    · by_contra! h
      have hq' : Q.ContainsInnerVertex P.right :=
        ⟨annular_distance_pos (show Q.left ≠ P.right from hleft ▸ P.property.2.2.1),
          by unfold ContainsEdge; rwa [← hleft]⟩
      exact Q.inner_vertex_is_not_marker hq' P.property.2.1
  exact Subtype.ext (Prod.ext hleft hright)

/-- Every cyclically indexed physical edge is assigned to a marked interval
when there are at least two different marks. Choose the nearest preceding
mark and then the nearest strictly following mark; no arbitrary reshuffle. -/
theorem exists_interval_of_edge (hm : ∃ a ∈ mark, ∃ b ∈ mark, a ≠ b) (j : Fin n) :
    ∃ P : AnnularContactInterval mark, P.ContainsEdge j := by
  classical
  let M := (Finset.univ : Finset (Fin n)).filter (· ∈ mark)
  have hM (x : Fin n) : x ∈ M ↔ x ∈ mark := by simp [M]
  obtain ⟨m,hm₁,b,hb,hne⟩ := hm
  obtain ⟨a,ha,hminA⟩ := Finset.exists_min_image M (fun x => cycleForwardDistance n x j)
    ⟨m,(hM m).2 hm₁⟩
  have hneM : ∃ x ∈ M, x ≠ a := by
    by_cases h : m = a
    · exact ⟨b,(hM b).2 hb,fun he => hne (h.trans he.symm)⟩
    · exact ⟨m,(hM m).2 hm₁,h⟩
  obtain ⟨q,hq,hminQ⟩ := Finset.exists_min_image (M.erase a) (cycleForwardDistance n a)
    (by rcases hneM with ⟨x,hx,hxa⟩; exact ⟨x,Finset.mem_erase.mpr ⟨hxa,hx⟩⟩)
  have hqa := Finset.mem_erase.mp hq
  let P : AnnularContactInterval mark := ⟨(a,q),(hM a).1 ha,(hM q).1 hqa.2,hqa.1.symm, by
    intro k hk hk₀ _
    apply hminQ k
    refine Finset.mem_erase.mpr ⟨?_,(hM k).2 hk⟩
    intro h
    subst k
    simp [annular_distance_self] at hk₀⟩
  refine ⟨P,?_⟩
  change cycleForwardDistance n a j < cycleForwardDistance n a q
  by_contra! h
  have he := annular_distance_sub_left a q j h
  have hmin := hminA q hqa.2
  have hpos := annular_distance_pos hqa.1.symm
  omega

/-- A generic marked interval is physically a forward arc of the input
cycle, retaining the original edge identities and actual vertex set. -/
noncomputable def path {G : FiniteMultigraph} (S : GraphCycle G)
    {mark : Set (Fin S.length)} (P : AnnularContactInterval mark) : GraphPath G :=
  Classical.choose (graphCycle_forward_arc S P.left P.right P.property.2.2.1)

theorem path_spec {G : FiniteMultigraph} (S : GraphCycle G)
    {mark : Set (Fin S.length)} (P : AnnularContactInterval mark) :
    (P.path S).length = cycleForwardDistance S.length P.left P.right ∧ 0 < (P.path S).length ∧
      (P.path S).start = S.vertex P.left ∧ (P.path S).finish = S.vertex P.right ∧
      (P.path S).vertexSet = {v | ∃ j : Fin S.length, v = S.vertex j ∧
        cycleForwardDistance S.length P.left j ≤ cycleForwardDistance S.length P.left P.right} ∧
      (P.path S).edgeSet = {e | ∃ j : Fin S.length, e = S.edge j ∧ P.ContainsEdge j} :=
  Classical.choose_spec (graphCycle_forward_arc S P.left P.right P.property.2.2.1)

theorem path_edgeSet_subset {G : FiniteMultigraph} (S : GraphCycle G)
    {mark : Set (Fin S.length)} (P : AnnularContactInterval mark) :
    (P.path S).edgeSet ⊆ S.edgeSet := by
  rw [(P.path_spec S).2.2.2.2.2]
  rintro _ ⟨i,rfl,hi⟩
  exact ⟨i,rfl⟩

theorem path_vertexSet_subset {G : FiniteMultigraph} (S : GraphCycle G)
    {mark : Set (Fin S.length)} (P : AnnularContactInterval mark) :
    (P.path S).vertexSet ⊆ S.vertexSet := by
  rw [(P.path_spec S).2.2.2.2.1]
  rintro _ ⟨i,rfl,hi⟩
  exact ⟨i,rfl⟩

theorem path_inner_vertex {G : FiniteMultigraph} (S : GraphCycle G)
    {mark : Set (Fin S.length)} (P : AnnularContactInterval mark)
    {v : G.Vertex} (hv : v ∈ (P.path S).vertexSet \ {(P.path S).start,(P.path S).finish}) :
    ∃ j : Fin S.length, v = S.vertex j ∧ P.ContainsInnerVertex j := by
  have h := hv.1
  rw [(P.path_spec S).2.2.2.2.1] at h
  obtain ⟨j,rfl,hj⟩ := h
  have hleft : P.left ≠ j := by
    intro h
    exact hv.2 (Or.inl ((congrArg S.vertex h).symm.trans (P.path_spec S).2.2.1.symm))
  have hright : j ≠ P.right := by
    intro h
    exact hv.2 (Or.inr ((congrArg S.vertex h).trans (P.path_spec S).2.2.2.1.symm))
  exact ⟨j,rfl,annular_distance_pos hleft,lt_of_le_of_ne hj
    (fun he => hright (annular_distance_inj_right P.left _ _ he))⟩

/-- Distinct extracted paths never share an edge or an internal vertex even
when two marked intervals touch at their endpoints. -/
theorem interiors_disjoint {G : FiniteMultigraph} (S : GraphCycle G)
    {mark : Set (Fin S.length)} (P Q : AnnularContactInterval mark) (hne : P ≠ Q) :
    Disjoint ((P.path S).vertexSet \ {(P.path S).start,(P.path S).finish}) (Q.path S).vertexSet := by
  apply Set.disjoint_left.mpr
  intro v hv hq
  obtain ⟨i,rfl,hi⟩ := P.path_inner_vertex S hv
  rw [(Q.path_spec S).2.2.2.2.1] at hq
  obtain ⟨j,hij,hj⟩ := hq
  have h := S.vertex_injective hij
  subst j
  have hn : i ≠ Q.right := fun he => P.inner_vertex_is_not_marker hi (he.symm ▸ Q.property.2.1)
  exact hne (P.edge_unique Q hi.2 (lt_of_le_of_ne hj
    (fun he => hn (annular_distance_inj_right Q.left _ _ he))))

end AnnularContactInterval

#print axioms AnnularContactInterval.exists_interval_of_edge
#print axioms AnnularContactInterval.edge_unique
#print axioms AnnularContactInterval.interiors_disjoint
end Q23.Repair
