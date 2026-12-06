import RepairDryWellPreparationCrop
import RepairCycleCutArc
import RepairLinkageClip

open Set
namespace Q23.Repair
variable {G : FiniteMultigraph}

/-- Disjoint maximal runs of the actual cycle's selected edges, including
the singleton runs. In the disk case retain precisely runs in the disk. -/
structure ClosedEdgeBranchPartition (Z : Set G.Edge) (S : GraphCycle G) where
  count : ℕ
  branch : Fin count → GraphPath G
  vertices_on_cycle : ∀ i, (branch i).vertexSet ⊆ S.vertexSet
  edges_on_cycle : ∀ i, (branch i).edgeSet ⊆ S.edgeSet ∩ Z
  vertex_disjoint : ∀ i j, i ≠ j → Disjoint (branch i).vertexSet (branch j).vertexSet
  cover_vertices : ∀ v ∈ S.vertexSet, ∃ i, v ∈ (branch i).vertexSet
  cover_edges : ∀ e ∈ S.edgeSet ∩ Z, ∃ i, e ∈ (branch i).edgeSet

private def startsRun (good : ℕ → Prop) (a : ℕ) : Prop := a = 0 ∨ ¬ good (a-1)
private def staysRun (good : ℕ → Prop) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → good i

private noncomputable def runEnd (good : ℕ → Prop) (n a : ℕ) : ℕ :=
  open Classical in Nat.findGreatest (staysRun good a) n

private theorem runEnd_bounds (good : ℕ → Prop) (n a : ℕ) (ha : a ≤ n) :
    a ≤ runEnd good n a ∧ runEnd good n a ≤ n ∧ staysRun good a (runEnd good n a) := by
  classical
  have hs : staysRun good a a := fun i h₁ h₂ => (by omega : False).elim
  exact ⟨Nat.le_findGreatest ha hs,Nat.findGreatest_le _,Nat.findGreatest_spec ha hs⟩

private theorem belongs_run (good : ℕ → Prop) (n k : ℕ) (hk : k ≤ n) :
    ∃ a ≤ k, startsRun good a ∧ k ≤ runEnd good n a := by
  classical
  let a := Nat.findGreatest (startsRun good) k
  have ha : a ≤ k := Nat.findGreatest_le _
  have haS : startsRun good a := Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  have haK : staysRun good a k := by
    intro i hi hik
    by_contra hn
    have hstart : startsRun good (i+1) := Or.inr (by simpa using hn)
    have hbound : i+1 ≤ a := Nat.le_findGreatest (by omega) hstart
    omega
  exact ⟨a,ha,haS,Nat.le_findGreatest hk haK⟩

private theorem runs_disjoint (good : ℕ → Prop) (n a b k : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (haS : startsRun good a) (hbS : startsRun good b)
    (haK : a ≤ k ∧ k ≤ runEnd good n a) (hbK : b ≤ k ∧ k ≤ runEnd good n b) :
    a = b := by
  have dir (u v : ℕ) (hu : u ≤ n) (huv : u < v) (hvS : startsRun good v)
      (hvK : v ≤ k) (hkU : k ≤ runEnd good n u) : False := by
    rcases hvS with h | h
    · omega
    · exact h ((runEnd_bounds good n u hu).2.2 (v-1) (by omega) (by omega))
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hba
  · exact dir a b ha hab hbS hbK.1 haK.2
  · exact dir b a hb hba haS haK.1 hbK.2

private def slicePath (P : GraphPath G) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.length) :
    GraphPath G where
  length := b-a
  vertex j := P.vertex ⟨a+j.val,by have := j.isLt; omega⟩
  edge j := P.edge ⟨a+j.val,by have := j.isLt; omega⟩
  vertex_injective := by
    intro i j h
    have he := congrArg Fin.val (P.vertex_injective h)
    apply Fin.ext
    change a+i.val = a+j.val at he
    omega
  incidence := by
    intro i
    exact P.incidence ⟨a+i.val,by have := i.isLt; omega⟩

private theorem slicePath_vertices (P : GraphPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.length) :
    (slicePath P a b hab hb).vertexSet =
      {u | ∃ i : Fin (P.length+1), a ≤ i.val ∧ i.val ≤ b ∧ P.vertex i = u} := by
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    change i.val < b-a+1 at hi
    refine ⟨⟨a+i.val,by omega⟩,?_,?_,rfl⟩
    · change a ≤ a+i.val
      omega
    · change a+i.val ≤ b
      omega
  · rintro ⟨i,hi,hi',rfl⟩
    let k : Fin (b-a+1) := ⟨i.val-a,by omega⟩
    refine ⟨k,?_⟩
    apply congrArg P.vertex
    apply Fin.ext
    change a+(i.val-a) = i.val
    omega

private theorem slicePath_edges (P : GraphPath G) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ P.length) :
    (slicePath P a b hab hb).edgeSet =
      {e | ∃ i : Fin P.length, a ≤ i.val ∧ i.val < b ∧ P.edge i = e} := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    change i.val < b-a at hi
    refine ⟨⟨a+i.val,by omega⟩,?_,?_,rfl⟩
    · change a ≤ a+i.val
      omega
    · change a+i.val < b
      omega
  · rintro ⟨i,hi,hi',rfl⟩
    let k : Fin (b-a) := ⟨i.val-a,by omega⟩
    refine ⟨k,?_⟩
    apply congrArg P.edge
    apply Fin.ext
    change a+(i.val-a) = i.val
    omega

private def pathGood (P : GraphPath G) (Z : Set G.Edge) (i : ℕ) : Prop :=
  ∃ h : i < P.length, P.edge ⟨i,h⟩ ∈ Z

private abbrev RunStart (P : GraphPath G) (Z : Set G.Edge) :=
  {a : Fin (P.length + 1) // startsRun (pathGood P Z) a.val}

private noncomputable def runPath (P : GraphPath G) (Z : Set G.Edge) (x : RunStart P Z) :
    GraphPath G :=
  let a := x.val.val
  let b := runEnd (pathGood P Z) P.length a
  let h := runEnd_bounds (pathGood P Z) P.length a (Nat.le_of_lt_succ x.val.isLt)
  slicePath P a b h.1 h.2.1

private theorem run_path_on_P (P : GraphPath G) (Z : Set G.Edge) (x : RunStart P Z) :
    (runPath P Z x).vertexSet ⊆ P.vertexSet := by
  unfold runPath
  rw [slicePath_vertices]
  rintro u ⟨i,_,_,hi⟩
  exact ⟨i,hi⟩

private theorem run_path_edges_zero (P : GraphPath G) (Z : Set G.Edge) (x : RunStart P Z) :
    (runPath P Z x).edgeSet ⊆ P.edgeSet ∩ Z := by
  unfold runPath
  rw [slicePath_edges]
  rintro e ⟨i,hlo,hhi,rfl⟩
  have hGood := (runEnd_bounds (pathGood P Z) P.length x.val.val
    (Nat.le_of_lt_succ x.val.isLt)).2.2 i.val hlo hhi
  obtain ⟨_,hz⟩ := hGood
  exact ⟨⟨i,rfl⟩,hz⟩

private theorem run_paths_vertex_disjoint (P : GraphPath G) (Z : Set G.Edge)
    (x y : RunStart P Z) (hne : x ≠ y) :
    Disjoint (runPath P Z x).vertexSet (runPath P Z y).vertexSet := by
  apply Set.disjoint_left.mpr
  intro u hx hy
  unfold runPath at hx hy
  rw [slicePath_vertices] at hx hy
  obtain ⟨i,hix,hix',rfl⟩ := hx
  obtain ⟨j,hjy,hjy',hji⟩ := hy
  have hij := P.vertex_injective hji
  subst j
  exact hne (Subtype.ext (Fin.ext (runs_disjoint (pathGood P Z) P.length x.val.val y.val.val
    i.val (Nat.le_of_lt_succ x.val.isLt) (Nat.le_of_lt_succ y.val.isLt)
    x.property y.property ⟨hix,hix'⟩ ⟨hjy,hjy'⟩)))

private theorem run_paths_cover_vertices (P : GraphPath G) (Z : Set G.Edge)
    (u : G.Vertex) (hu : u ∈ P.vertexSet) :
    ∃ x : RunStart P Z, u ∈ (runPath P Z x).vertexSet := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨a,ha,has,hei⟩ := belongs_run (pathGood P Z) P.length i.val (Nat.le_of_lt_succ i.isLt)
  refine ⟨⟨⟨a,by have := i.isLt; omega⟩,has⟩,?_⟩
  unfold runPath
  rw [slicePath_vertices]
  exact ⟨i,ha,hei,rfl⟩

private theorem run_paths_cover_edges (P : GraphPath G) (Z : Set G.Edge)
    (e : G.Edge) (he : e ∈ P.edgeSet ∩ Z) :
    ∃ x : RunStart P Z, e ∈ (runPath P Z x).edgeSet := by
  obtain ⟨⟨i,rfl⟩,heZ⟩ := he
  obtain ⟨a,ha,has,hei⟩ := belongs_run (pathGood P Z) P.length i.val (Nat.le_of_lt i.isLt)
  let b := runEnd (pathGood P Z) P.length a
  have hlt : i.val < b := by
    by_contra! hle
    have heq : i.val = b := le_antisymm hei hle
    have hall := (runEnd_bounds (pathGood P Z) P.length a (Nat.le_trans ha
      (Nat.le_of_lt i.isLt))).2.2
    have hnext : staysRun (pathGood P Z) a (i.val + 1) := by
      intro j hja hj
      by_cases hj' : j = i.val
      · subst j
        exact ⟨i.isLt,heZ⟩
      · exact hall j hja (by omega)
    classical
    have hbound : i.val + 1 ≤ b := Nat.le_findGreatest i.isLt hnext
    omega
  refine ⟨⟨⟨a,by have := i.isLt; omega⟩,has⟩,?_⟩
  unfold runPath
  rw [slicePath_edges]
  exact ⟨i,ha,hlt,rfl⟩

theorem cutSpanningPath_of_omittedEdge (Z : Set G.Edge) (S : GraphCycle G) (b : Fin S.length)
    (hb : S.edge b ∉ Z) :
    ∃ P : GraphPath G, P.vertexSet = S.vertexSet ∧ P.edgeSet ⊆ S.edgeSet ∧
      S.edgeSet ∩ Z ⊆ P.edgeSet := by
  let a := cycleNext S.length (by have := S.length_ge_two; omega) b
  have hn := S.length_ge_two
  have ha : a.val = (b.val+1)%S.length := rfl
  have hab : a ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      omega
    · have hh : b.val+1=S.length := by have := b.isLt; omega
      rw [hh,Nat.mod_self] at ha
      omega
  have hd : cycleForwardDistance S.length a b = S.length - 1 := by
    unfold cycleForwardDistance
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha,show b.val + S.length - (b.val+1) = S.length - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    · have hh : b.val+1=S.length := by have := b.isLt; omega
      rw [hh,Nat.mod_self] at ha
      rw [ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]
      omega
  obtain ⟨P,_,_,_,_,hV,hE⟩ := graphCycle_forward_arc S a b hab
  refine ⟨P,?_,?_,?_⟩
  · rw [hV]
    ext u
    constructor
    · rintro ⟨i,rfl,_⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i,rfl,?_⟩
      rw [hd]
      unfold cycleForwardDistance
      have hmod := Nat.mod_lt (i.val + S.length - a.val) (show 0 < S.length by omega)
      omega
  · rw [hE]
    rintro e ⟨i,rfl,_⟩
    exact ⟨i,rfl⟩
  · rw [hE]
    rintro e ⟨⟨i,rfl⟩,he⟩
    refine ⟨i,rfl,?_⟩
    rw [hd]
    have hin : i ≠ b := fun h => hb (h ▸ he)
    have hi := i.isLt
    have hb' := b.isLt
    have ha' := a.isLt
    have hne : i.val ≠ b.val := fun h => hin (Fin.ext h)
    unfold cycleForwardDistance
    by_cases h : b.val+1 < S.length
    · rw [Nat.mod_eq_of_lt h] at ha
      rw [ha]
      by_cases hi' : i.val < b.val+1
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show i.val+S.length-(b.val+1) = S.length + (i.val-(b.val+1)) by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
    · have hh : b.val+1=S.length := by omega
      rw [hh,Nat.mod_self] at ha
      rw [ha,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
      omega

private theorem closedBranches_of_cutPath (Z : Set G.Edge) (S : GraphCycle G) (P : GraphPath G)
    (hV : P.vertexSet = S.vertexSet) (hE : P.edgeSet ⊆ S.edgeSet)
    (hZ : S.edgeSet ∩ Z ⊆ P.edgeSet) :
    Nonempty (ClosedEdgeBranchPartition Z S) := by
  classical
  let R := RunStart P Z
  letI : Fintype R := Fintype.ofFinite R
  let E : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let B := fun k => runPath P Z (E k)
  refine ⟨⟨Fintype.card R,B,?_,?_,?_,?_,?_⟩⟩
  · intro x
    rw [← hV]
    exact run_path_on_P P Z (E x)
  · intro x e he
    have h := run_path_edges_zero P Z (E x) he
    exact ⟨hE h.1,h.2⟩
  · intro x y hne
    exact run_paths_vertex_disjoint P Z _ _ (fun h => hne (E.injective h))
  · intro u hu
    obtain ⟨x,hx⟩ := run_paths_cover_vertices P Z u (hV.symm ▸ hu)
    exact ⟨E.symm x,by simpa only [B,Equiv.apply_symm_apply] using hx⟩
  · intro e he
    obtain ⟨x,hx⟩ := run_paths_cover_edges P Z e ⟨hZ he,he.2⟩
    exact ⟨E.symm x,by simpa only [B,Equiv.apply_symm_apply] using hx⟩


/-- Cutting at an omitted edge and taking maximal consecutive runs computes
the actual clipped cycle partition without assuming a planar drawing of S. -/
theorem closedEdgeBranchPartition_of_omittedEdge (Z : Set G.Edge) (S : GraphCycle G)
    (b : Fin S.length) (hb : S.edge b ∉ Z) : Nonempty (ClosedEdgeBranchPartition Z S) := by
  obtain ⟨P, hV, hE, hZ⟩ := cutSpanningPath_of_omittedEdge Z S b hb
  exact closedBranches_of_cutPath Z S P hV hE hZ

#print axioms closedEdgeBranchPartition_of_omittedEdge
end Q23.Repair
