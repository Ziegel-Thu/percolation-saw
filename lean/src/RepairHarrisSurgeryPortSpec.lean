import RepairHarrisUniqueExterior
import RepairHarrisUniqueEnergy

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

def strictDiamond (n : ℕ) : Set Vertex :=
  {x | x.1.natAbs + x.2.natAbs < n}

def diamondBoundary (n : ℕ) : Set Vertex :=
  {x | x.1.natAbs + x.2.natAbs = n}

/-- A finite interior graph that reaches exactly the chosen boundary ports
and in which removing one genuine interior vertex separates them. -/
structure DiamondSurgeryFan (n : ℕ) (a : Fin 3 → Vertex) where
  v : Vertex
  adj : Vertex → Vertex → Prop
  symm : Symmetric adj
  v_interior : v ∈ strictDiamond n
  internal : ∀ {x y}, adj x y → latticeAdj x y ∧ x ∈ diamond n ∧ y ∈ diamond n
  ports : ∀ {x y}, adj x y → x ∈ diamondBoundary n → x ∈ range a
  connects : ∀ i, Relation.ReflTransGen adj v (a i)
  separates : ∀ i j, i ≠ j →
    ¬ Relation.ReflTransGen (fun x y => adj x y ∧ x ≠ v ∧ y ≠ v) (a i) (a j)

def DiamondSurgeryFanExists : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ a : Fin 3 → Vertex,
    Function.Injective a → (∀ i, a i ∈ diamondBoundary n) →
    Nonempty (DiamondSurgeryFan n a)

def DiamondSurgeryFanForce : Prop :=
  ∀ (n : ℕ) (a : Fin 3 → Vertex) (F : DiamondSurgeryFan n a) (ω : Environment),
    ∃ I J : Finset Edge, ∀ x y,
      openAdj (forceFinite I (fun e => decide (e ∈ J)) ω) x y ↔
        F.adj x y ∨ exteriorAdj n ω x y

def DiamondSurgeryFanAttach : Prop :=
  ∀ (n : ℕ) (a : Fin 3 → Vertex) (F : DiamondSurgeryFan n a) (ω ω' : Environment),
    (∀ i, a i ∈ diamondBoundary n ∧ (exteriorCluster n ω (a i)).Infinite) →
    (∀ i j, i ≠ j → a j ∉ exteriorCluster n ω (a i)) →
    (∀ x y, openAdj ω' x y ↔ F.adj x y ∨ exteriorAdj n ω x y) →
    Trifurcation ω' F.v

/-- Exact original finite-surgery goal from the three proposed leaves. -/
theorem three_exterior_finite_surgery_from_ports
    (fan : DiamondSurgeryFanExists) (force : DiamondSurgeryFanForce)
    (attach : DiamondSurgeryFanAttach) (n : ℕ) (hn : 0 < n) (ω : Environment)
    (hω : ω ∈ ThreeExterior n) :
    ∃ I J : Finset Edge, ∃ v : Vertex,
      Trifurcation (forceFinite I (fun e => decide (e ∈ J)) ω) v := by
  obtain ⟨a, ha, hdis⟩ := hω
  have ai : Function.Injective a := by
    intro i j he
    by_contra neq
    exact hdis i j neq (he ▸ Relation.ReflTransGen.refl)
  obtain ⟨F⟩ := fan n hn a ai (fun i => (ha i).1)
  obtain ⟨I,J,hIJ⟩ := force n a F ω
  exact ⟨I,J,F.v,attach n a F ω _ ha hdis hIJ⟩

end Q23.RepairPercolation.Harris
#print axioms Q23.RepairPercolation.Harris.three_exterior_finite_surgery_from_ports
