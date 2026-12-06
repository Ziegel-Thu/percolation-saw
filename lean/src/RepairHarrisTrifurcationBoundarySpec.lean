import RepairHarrisUniqueTrifurcationMean

open Set
namespace Q23.RepairPercolation.Harris

def MarkedThreeSeparator {V : Type} (G : SimpleGraph V) (B : Finset V) (v : V) : Prop :=
  v ∉ B ∧ ∃ a : Fin 3 → V,
    (∀ i, a i ∈ B ∧ Relation.ReflTransGen G.Adj v (a i)) ∧
    ∀ i j, i ≠ j →
      ¬ Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v) (a i) (a j)

noncomputable def markedThreeSeparators {V : Type} [Fintype V]
    (G : SimpleGraph V) (B : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (MarkedThreeSeparator G B)

def MarkedThreeSeparatorBound : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (B : Finset V),
    (markedThreeSeparators G B).card ≤ B.card

abbrev TrifurcationBox (n : ℕ) := {x : Vertex // x ∈ originBoxVertices (n+1)}

noncomputable def trifurcationShell (n : ℕ) : Finset (TrifurcationBox n) := by
  classical
  exact Finset.univ.filter (fun x => x.val ∉ originBoxVertices n)

def trifurcationBoxGraph (n : ℕ) (ω : Environment) : SimpleGraph (TrifurcationBox n) where
  Adj x y := openAdj ω x.val y.val
  symm := ⟨fun _ _ h => openAdj_symmetric ω h⟩
  loopless := ⟨fun x h => by obtain ⟨h,_⟩ := h; simp [latticeAdj] at h⟩

theorem trifurcation_originBox_subset (n : ℕ) :
    originBoxVertices n ⊆ originBoxVertices (n+1) := by
  intro x
  simp only [originBoxVertices, Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc]
  push_cast
  omega

def FiniteBoundaryPorts : Prop :=
  ∀ (n : ℕ) (ω : Environment) (v : Vertex) (hv : v ∈ originBoxVertices n),
    Trifurcation ω v →
    MarkedThreeSeparator (trifurcationBoxGraph n ω) (trifurcationShell n)
      ⟨v,trifurcation_originBox_subset n hv⟩

def TrifurcationShellSize : Prop :=
  ∀ n : ℕ, (trifurcationShell n).card ≤ 8*(n+1)

/-- The exact original real inequality follows from the proposed lattice
port, finite marked separator, and shell size leaves. -/
theorem trifurcation_count_boundary_bound_from_marked_graph
    (ports : FiniteBoundaryPorts) (bound : MarkedThreeSeparatorBound)
    (size : TrifurcationShellSize)
    (n : ℕ) (ω : Environment) :
    trifurcationCount n ω ≤ 8 * ((n : ℝ) + 1) := by
  classical
  let S := (originBoxVertices n).filter (Trifurcation ω)
  let T := markedThreeSeparators (trifurcationBoxGraph n ω) (trifurcationShell n)
  let f (x : S) : T := ⟨⟨x.val,trifurcation_originBox_subset n (Finset.mem_filter.mp x.property).1⟩, by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,ports n ω x.val
      (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp x.property).2⟩⟩
  have fc : S.card ≤ T.card := Finset.card_le_card_of_injective
    (f := f) (fun x y he => Subtype.ext (congrArg (fun z : T => z.val.val) he))
  have ht : T.card ≤ (trifurcationShell n).card := bound _ _
  have hc : S.card ≤ 8*(n+1) := fc.trans (ht.trans (size n))
  have count : trifurcationCount n ω = (S.card : ℝ) := by
    symm
    unfold trifurcationCount
    change (S.card : ℝ) = _
    calc
      (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
      _ = _ := by rw [show S = (originBoxVertices n).filter (Trifurcation ω) by rfl, Finset.sum_filter]
  rw [count]
  exact_mod_cast hc

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.trifurcation_count_boundary_bound_from_marked_graph
