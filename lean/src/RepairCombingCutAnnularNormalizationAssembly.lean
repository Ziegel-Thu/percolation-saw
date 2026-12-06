import RepairCombingCutAnnularNormalizationRows
import RepairCombingCutLocalSection

open Set
namespace Q23.Repair
noncomputable section
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
  {S : GraphCycle G} {R : RailedAnnulus A a s}

/-- Source edges followed by free work edges, except exactly the edges
already contracted. The old labels remain accessible by the section equivalence. -/
def annularNormalizationRetained (R : RailedAnnulus A a s) (S : GraphCycle G) : Set G.Edge :=
  (S.edgeSet \ annularWorkZeroEdges R) ∪ (annularWorkZeroEdges R \ S.edgeSet)

theorem annular_normalization_exists (R : RailedAnnulus A a s) (T : Set G.Vertex)
    (hT : T.Nonempty) (hST : TerminalCycle G T S)
    (hout : ∀ v ∈ T, A.drawing.vertexPoint v ∉ A.closedRegion)
    (hspan : S.vertexSet = univ) :
    ∃ B : ClosedEdgeBranchPartition (annularWorkZeroEdges R) S,
      ∃ X : AnnularContactFiber B, ∃ Q : GraphCycle (B.annularQuotient hspan),
        Q.vertexSet = univ ∧ Q.edgeSet = S.edgeSet \ annularWorkZeroEdges R ∧
        (∀ t (ht : t ∈ T), X.point (B.annularBranchAt t (hST ht)) = A.drawing.vertexPoint t) ∧
        (∀ j : Fin a, 0 < j.val → j.val+1 < a →
          ∃ J : JordanDisk,
            J.boundary = X.map '' (R.circle j).disk.boundary ∧
            J.openDisk = X.map '' (R.circle j).disk.openDisk ∧
            J.closedDisk = X.map '' (R.circle j).disk.closedDisk ∧
            ((∃ e : G.Edge, (R.circle j).cycle.edgeSet \ S.edgeSet = {e} ∧
                (B.annularQuotient hspan).src e = (B.annularQuotient hspan).dst e ∧
                (X.drawing hspan).edgeImage e = J.boundary) ∨
             (∃ C : EmbeddedJordanCycle (X.drawing hspan),
                C.cycle.edgeSet = (R.circle j).cycle.edgeSet \ S.edgeSet ∧ C.disk = J))) := by
  obtain ⟨B,⟨O⟩⟩ := annular_contact_partition_exists R T hT hST hout
  obtain ⟨X⟩ := annular_contact_fiber_exists R B
  refine ⟨B,X,B.annularQuotientSource hspan O,B.annularQuotientSource_spanning hspan O,
    B.annularQuotientSource_edges hspan O,?_,?_⟩
  · intro t ht
    exact X.terminal_point_fixed hspan t (hout t ht)
  · intro j h₁ h₂
    exact X.work_row_image_realized hspan j ⟨h₁,h₂⟩ T hT hST hout

end
end Q23.Repair

#print axioms Q23.Repair.annular_normalization_exists
