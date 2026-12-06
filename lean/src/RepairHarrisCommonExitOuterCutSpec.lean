import RepairHarrisCommonExitTopologySpec
import RepairHarrisCommonExitProbabilitySpec

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

def outerStrictDisc (R : ℝ) : Set ExitPlane := {p | p.1^2 + p.2^2 < R^2}

/-- First contact of a named exterior ray with the outer circle. The
clipped initial step and all earlier whole segments lie strictly
inside; this is not a second last-exit assertion. -/
structure FirstOuterCut {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4}
    (w : ActualExitData n d ω s) (R : ℝ) where
  index : ℕ
  hit : ExitPlane
  onCircle : hit.1^2 + hit.2^2 = R^2
  onActualEdge : hit ∈ openSegment ℝ (exitPoint d (w.ray index)) (exitPoint d (w.ray (index+1)))
  clippedInitial : segment ℝ w.point (exitPoint d w.tip) ⊆ outerStrictDisc R
  earlier : ∀ k < index,
    segment ℝ (exitPoint d (w.ray k)) (exitPoint d (w.ray (k+1))) ⊆ outerStrictDisc R
  clippedLast : segment ℝ (exitPoint d (w.ray index)) hit \ {hit} ⊆ outerStrictDisc R

def FirstOuterCut.prefixCarrier {n : ℕ} {d : Bool} {ω : Environment} {s : Fin 4}
    {w : ActualExitData n d ω s} {R : ℝ} (cut : FirstOuterCut w R) : Set ExitPlane :=
  segment ℝ w.point (exitPoint d w.tip) ∪
    (⋃ k < cut.index, segment ℝ (exitPoint d (w.ray k)) (exitPoint d (w.ray (k+1)))) ∪
    segment ℝ (exitPoint d (w.ray cut.index)) cut.hit

/-- The finite same-colour connectors have exactly the two named tips
as endpoints, and the entire connectors fit in the chosen outer disk. -/
structure BoundedSameColorConnectors {n : ℕ} {ω : Environment} (w : FourActualExits n ω) (R : ℝ) where
  primal : OpenTraceWalk false ω
  dual : OpenTraceWalk true (dualEnvironment ω)
  primal_first : primal.vertices 0 = w.west.tip
  primal_last : primal.vertices (Fin.last primal.length) = w.east.tip
  dual_first : dual.vertices 0 = w.north.tip
  dual_last : dual.vertices (Fin.last dual.length) = w.south.tip
  primal_inside : primal.carrier ⊆ outerStrictDisc R
  dual_inside : dual.carrier ⊆ outerStrictDisc R

structure NamedOuterCuts {n : ℕ} {ω : Environment} (w : FourActualExits n ω) where
  radius : ℝ
  larger : exitRadius n < radius
  genericRadius : ∃ m : ℕ, radius = exitRadius m
  west : FirstOuterCut w.west radius
  north : FirstOuterCut w.north radius
  east : FirstOuterCut w.east radius
  south : FirstOuterCut w.south radius
  connectors : BoundedSameColorConnectors w radius

def NamedOuterCuts.hitAt {n : ℕ} {ω : Environment} {w : FourActualExits n ω}
    (cuts : NamedOuterCuts w) (s : Fin 4) : ExitPlane :=
  if s = 0 then cuts.west.hit else if s = 1 then cuts.north.hit
  else if s = 2 then cuts.east.hit else cuts.south.hit

/-- Cutoff existence, including choosing radius after the actual finite
connectors are obtained, not an assumption on the old exit event. -/
def NamedOuterCutConstruction : Prop :=
  ∀ (n : ℕ) (ω : Environment) (w : FourActualExits n ω), w.allProper →
    UniqueInfinite ω → UniqueInfinite (dualEnvironment ω) → Nonempty (NamedOuterCuts w)

/-- Four pairwise disjoint exterior tails preserve the cyclic order
when clipped at the common enclosing circle, including any winding. -/
def OuterCutsPreserveCyclicOrder : Prop :=
  ∀ (n : ℕ) (ω : Environment) (w : FourActualExits n ω),
    w.crossDisjoint → w.sameDisjoint → ∀ cuts : NamedOuterCuts w,
    ∃ θ : Fin 4 → ℝ, StrictMono θ ∧ θ 3 < θ 0 + 2 * Real.pi ∧
      ∀ k, clockwisePoint cuts.radius (θ k) = cuts.hitAt k

/-- Both spanning traces use actual prefixes and open connectors and
are indexed by the exact marked outer exits. Assembly at these endpoints
does not assume a crossing or assume interior paths from just labels. -/
def JoinNamedOuterCutPaths : Prop :=
  ∀ (n : ℕ) (ω : Environment) (w : FourActualExits n ω) (cuts : NamedOuterCuts w),
    ∃ (p : OuterOpenPath false ω cuts.radius cuts.west.hit cuts.east.hit)
      (q : OuterOpenPath true (dualEnvironment ω) cuts.radius cuts.north.hit cuts.south.hit),
      range p.trace ⊆ cuts.west.prefixCarrier ∪ cuts.connectors.primal.carrier ∪ cuts.east.prefixCarrier ∧
      range q.trace ⊆ cuts.north.prefixCarrier ∪ cuts.connectors.dual.carrier ∪ cuts.south.prefixCarrier

theorem alternating_outer_path_construction_from_named_cuts
    (cut : NamedOuterCutConstruction) (cyclic : OuterCutsPreserveCyclicOrder)
    (join : JoinNamedOuterCutPaths) : AlternatingOuterPathConstruction := by
  intro n ω w pr cross same hu hd
  obtain ⟨c⟩ := cut n ω w pr hu hd
  obtain ⟨θ,ord,span,ends⟩ := cyclic n ω w cross same c
  obtain ⟨p,q,hp,hq⟩ := join n ω w c
  refine ⟨⟨c.radius,c.larger,θ,ord,span,?_,?_⟩⟩
  · have p0 := ends 0
    have p2 := ends 2
    change _ = c.west.hit at p0
    change _ = c.east.hit at p2
    exact p0.symm ▸ p2.symm ▸ p
  · have p1 := ends 1
    have p3 := ends 3
    change _ = c.north.hit at p1
    change _ = c.south.hit at p3
    exact p1.symm ▸ p3.symm ▸ q

end Q23.RepairPercolation.Harris
namespace Q23.RepairPercolation
open Harris

/-- The unchanged Harris conclusion using the fully exposed
source-matched split. This checks usage of the leaves, not their truth. -/
theorem square_half_no_infinite_from_named_exit_specs
    (cofinal : CommonDiscCofinal) (cover : LastExitCoversBox)
    (rot : CommonExitQuarterTurnCovariance) (cyl : CommonExitFiniteCylinder)
    (lim : CommonExitProbabilityLimits)
    (proper : ActualRayProperness) (crossDisjoint : CrossColorExitDisjointness)
    (sameDisjoint : SameColorTailSeparation)
    (cut : NamedOuterCutConstruction) (cyclic : OuterCutsPreserveCyclicOrder)
    (join : JoinNamedOuterCutPaths) (intersect : FinitePathTopologicalIntersection)
    (dualEdge : ComplementaryEdgeRealization)
    (unique : ∀ᵐ ω ∂percolationMeasure (1 / 2), UniqueInfinite ω) :
    (percolationMeasure (1 / 2)) {ω | inInfiniteCluster ω (0, 0)} = 0 :=
  square_half_no_infinite_from_exit_topology_spec
    (common_exit_exhaustion_from_box_cover cofinal cover)
    (common_exit_marginal_symmetry_from_covariance rot)
    (common_exit_correlation_from_cutoffs cyl lim)
    proper crossDisjoint sameDisjoint
    (alternating_outer_path_construction_from_named_cuts cut cyclic join)
    intersect dualEdge unique

end Q23.RepairPercolation
#print axioms Q23.RepairPercolation.Harris.alternating_outer_path_construction_from_named_cuts
#print axioms Q23.RepairPercolation.square_half_no_infinite_from_named_exit_specs
