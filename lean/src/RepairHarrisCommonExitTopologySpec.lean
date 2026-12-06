import RepairHarrisCommonExit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

abbrev ExitPlane := ℝ × ℝ

/-- A named witness for the existing actual-exit event, with no added
properness, disjointness, or finite connectivity assumption. -/
structure ActualExitData (n : ℕ) (dual : Bool) (ω : Environment) (s : Fin 4) where
  originVertex : Vertex
  tip : Vertex
  point : ExitPlane
  openStep : openAdj ω originVertex tip
  sector : point ∈ exitArc n s
  onStep : point ∈ openSegment ℝ (exitPoint dual originVertex) (exitPoint dual tip)
  clipped : segment ℝ point (exitPoint dual tip) \ {point} ⊆ (commonClosedDisc n)ᶜ
  ray : ℕ → Vertex
  simple : Function.Injective ray
  atTip : ray 0 = tip
  tail : ∀ i, openAdj ω (ray i) (ray (i+1)) ∧
      segment ℝ (exitPoint dual (ray i)) (exitPoint dual (ray (i+1))) ⊆ (commonClosedDisc n)ᶜ

namespace ActualExitData
variable {n : ℕ} {dual : Bool} {ω : Environment} {s : Fin 4}

def carrier (w : ActualExitData n dual ω s) : Set ExitPlane :=
  segment ℝ w.point (exitPoint dual w.tip) ∪
    ⋃ i : ℕ, segment ℝ (exitPoint dual (w.ray i)) (exitPoint dual (w.ray (i+1)))

def proper (w : ActualExitData n dual ω s) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ m : ℕ, ∀ i : ℕ, m ≤ i →
    segment ℝ (exitPoint dual (w.ray i)) (exitPoint dual (w.ray (i+1))) ⊆
      {p : ExitPlane | R^2 < p.1^2 + p.2^2}

theorem nonempty_of_mem (h : ω ∈ CommonExit n dual s) : Nonempty (ActualExitData n dual ω s) := by
  obtain ⟨a,b,p,hop,hs,hp,hc,f,hsaw,hf,ht⟩ := h
  exact ⟨⟨a,b,p,hop,hs,hp,hc,f,hsaw,hf,ht⟩⟩

end ActualExitData

structure FourActualExits (n : ℕ) (ω : Environment) where
  west : ActualExitData n false ω 0
  north : ActualExitData n true (dualEnvironment ω) 1
  east : ActualExitData n false ω 2
  south : ActualExitData n true (dualEnvironment ω) 3

namespace FourActualExits
variable {n : ℕ} {ω : Environment}

theorem nonempty_of_mem (h : ω ∈ GenuineZhangEvent n) : Nonempty (FourActualExits n ω) := by
  obtain ⟨⟨⟨hw,he⟩,hn⟩,hs⟩ := h
  obtain ⟨w⟩ := ActualExitData.nonempty_of_mem hw
  obtain ⟨e⟩ := ActualExitData.nonempty_of_mem he
  obtain ⟨n⟩ := ActualExitData.nonempty_of_mem hn
  obtain ⟨s⟩ := ActualExitData.nonempty_of_mem hs
  exact ⟨⟨w,n,e,s⟩⟩

def crossDisjoint (out : FourActualExits n ω) : Prop :=
  Disjoint out.west.carrier out.north.carrier ∧
  Disjoint out.west.carrier out.south.carrier ∧
  Disjoint out.east.carrier out.north.carrier ∧
  Disjoint out.east.carrier out.south.carrier

def sameDisjoint (out : FourActualExits n ω) : Prop :=
  Disjoint out.west.carrier out.east.carrier ∧ Disjoint out.north.carrier out.south.carrier

def allProper (out : FourActualExits n ω) : Prop :=
  out.west.proper ∧ out.north.proper ∧ out.east.proper ∧ out.south.proper

end FourActualExits

/-- A connected finite lattice walk, not assumed self avoiding.
The outer-boundary continuous subpath may start and end inside edges. -/
structure OpenTraceWalk (dual : Bool) (ω : Environment) where
  length : ℕ
  vertices : Fin (length+1) → Vertex
  isOpen : ∀ i : Fin length, openAdj ω (vertices i.castSucc) (vertices i.succ)

def OpenTraceWalk.carrier {dual : Bool} {ω : Environment} (w : OpenTraceWalk dual ω) : Set ExitPlane :=
  ⋃ i : Fin w.length, segment ℝ (exitPoint dual (w.vertices i.castSucc)) (exitPoint dual (w.vertices i.succ))

structure OuterOpenPath (dual : Bool) (ω : Environment) (R : ℝ) (a b : ExitPlane) where
  walk : OpenTraceWalk dual ω
  trace : (Icc (0:ℝ) 1) → ExitPlane
  continuous_trace : Continuous trace
  at_zero : trace ⟨0, by norm_num⟩ = a
  at_one : trace ⟨1, by norm_num⟩ = b
  realCarrier : range trace ⊆ walk.carrier
  inside : ∀ t : Icc (0:ℝ) 1, 0 < t.val → t.val < 1 →
    (trace t).1^2 + (trace t).2^2 < R^2

noncomputable def clockwisePoint (R θ : ℝ) : ExitPlane :=
  (R * Real.cos θ, -(R * Real.sin θ))

structure AlternatingOuterPaths (n : ℕ) (ω : Environment) where
  radius : ℝ
  larger : exitRadius n < radius
  angles : Fin 4 → ℝ
  order : StrictMono angles
  single_turn : angles 3 < angles 0 + 2 * Real.pi
  primal : OuterOpenPath false ω radius (clockwisePoint radius (angles 0))
    (clockwisePoint radius (angles 2))
  dual : OuterOpenPath true (dualEnvironment ω) radius (clockwisePoint radius (angles 1))
    (clockwisePoint radius (angles 3))

/-!
The five declarations below are statements awaiting proof. In particular
no properness, cyclic ordering or disjointness is smuggled into CommonExit.
-/

def ActualRayProperness : Prop :=
  ∀ (n : ℕ) (ω : Environment) (out : FourActualExits n ω), out.allProper

def CrossColorExitDisjointness : Prop :=
  ∀ (n : ℕ) (ω : Environment) (out : FourActualExits n ω), out.crossDisjoint

def SameColorTailSeparation : Prop :=
  ∀ (n : ℕ) (ω : Environment) (out : FourActualExits n ω),
    out.allProper → out.crossDisjoint → out.sameDisjoint

/-- Pick the enclosing radius after obtaining the actual finite
same-colour connectors. Strict cyclic order at its boundary is an
output, not a premise on the new inner exits. -/
def AlternatingOuterPathConstruction : Prop :=
  ∀ (n : ℕ) (ω : Environment) (out : FourActualExits n ω),
    out.allProper → out.crossDisjoint → out.sameDisjoint →
    UniqueInfinite ω → UniqueInfinite (dualEnvironment ω) →
    Nonempty (AlternatingOuterPaths n ω)

def FinitePathTopologicalIntersection : Prop :=
  ∀ (n : ℕ) (ω : Environment) (out : AlternatingOuterPaths n ω),
    (range out.primal.trace ∩ range out.dual.trace).Nonempty

def ComplementaryEdgeRealization : Prop :=
  ∀ (ω : Environment) (p : OpenTraceWalk false ω)
    (q : OpenTraceWalk true (dualEnvironment ω)),
    (p.carrier ∩ q.carrier).Nonempty → Nonempty (OpenDualCrossingWitness ω)

theorem genuine_alternate_extract_from_geometric_leaves
    (proper : ActualRayProperness) (crossDisjoint : CrossColorExitDisjointness)
    (sameDisjoint : SameColorTailSeparation) (outer : AlternatingOuterPathConstruction)
    (intersect : FinitePathTopologicalIntersection) (dualEdge : ComplementaryEdgeRealization) :
    GenuineAlternateFiniteExtraction := by
  intro ω n hn he hp hd
  obtain ⟨out⟩ := FourActualExits.nonempty_of_mem he
  have pr := proper n ω out
  have cr := crossDisjoint n ω out
  have sa := sameDisjoint n ω out pr cr
  obtain ⟨large⟩ := outer n ω out pr cr sa hp hd
  obtain ⟨x,h1,h2⟩ := intersect n ω large
  exact dualEdge ω large.primal.walk large.dual.walk
    ⟨x,large.primal.realCarrier h1,large.dual.realCarrier h2⟩

end Q23.RepairPercolation.Harris
namespace Q23.RepairPercolation
open Harris

/-- The exact original parent conclusion, with every revised
geometry and probability obligation visible as a theorem parameter. -/
theorem square_half_no_infinite_from_exit_topology_spec
    (exhaust : CommonExitExhaustion) (symm : CommonExitMarginalSymmetry)
    (corr : CommonExitCorrelation)
    (proper : ActualRayProperness) (crossDisjoint : CrossColorExitDisjointness)
    (sameDisjoint : SameColorTailSeparation) (outer : AlternatingOuterPathConstruction)
    (intersect : FinitePathTopologicalIntersection) (dualEdge : ComplementaryEdgeRealization)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    (percolationMeasure (1 / 2)) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_from_common_exits exhaust symm corr
    (genuine_alternate_extract_from_geometric_leaves proper crossDisjoint sameDisjoint outer intersect dualEdge)
    unique

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.Harris.genuine_alternate_extract_from_geometric_leaves
#print axioms Q23.RepairPercolation.square_half_no_infinite_from_exit_topology_spec
