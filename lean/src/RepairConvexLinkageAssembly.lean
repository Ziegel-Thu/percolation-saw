import RepairPlane

open Set
namespace Q23.Repair

/-- Adler et al., arXiv:1310.2378v4, §3.2 (i) and (ii.b).
These are the clauses in the proof which come from tightness. -/
def ConvexTightContact {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) : Prop :=
  ∀ (inner outer : Fin n), inner.val = 0 → outer.val + 1 = n →
    ∀ W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
      W ∩ (C.circle inner).disk.openDisk = ∅ ∧
      ∀ i : Fin n, 0 < i.val →
        ∀ X ∈ diskChords W (C.circle i).disk, ∀ j : Fin n, j.val + 1 = i.val →
          (W ∩ (C.circle j).disk.boundary).Nonempty

/-- §3.2 (ii.b) alone. Unlike the zero-chord clause, this requires producing
a forbidden intermediate Jordan cycle from a chord that misses the preceding
circle. Its interface uses precisely the contact demanded by the parent. -/
def ConvexPrecedingContact {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) : Prop :=
  ∀ (outer : Fin n), outer.val + 1 = n →
    ∀ W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
      ∀ i : Fin n, 0 < i.val →
        ∀ X ∈ diskChords W (C.circle i).disk, ∀ j : Fin n, j.val + 1 = i.val →
          (W ∩ (C.circle j).disk.boundary).Nonempty

/-- §3.2 (ii.a,c), proved together at the minimum bad level in Lemma 3.
Keeping the two conclusions together preserves the minimality argument. -/
def ConvexChordShape {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) : Prop :=
  ∀ (outer : Fin n), outer.val + 1 = n →
    ∀ W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
      ∀ i : Fin n, 0 < i.val →
        (diskChords W (C.circle i).disk).Subsingleton ∧
        ∀ X ∈ diskChords W (C.circle i).disk, ∀ j : Fin n, j.val + 1 = i.val →
          ∃ Y Z : Set Plane, Y ≠ Z ∧
            components (X \ (C.circle j).disk.closedDisk) = {Y, Z}

/-- §3.2 (iii), the separate cheaper-linkage argument in Lemma 3. -/
def ConvexSuccessor {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G) : Prop :=
  ∀ (inner outer : Fin n), inner.val = 0 → outer.val + 1 = n →
    ∀ W ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
      ∀ h : Fin n, h.val < outer.val →
        (W ∩ (C.circle h).disk.boundary).Nonempty →
        (∀ k : Fin n, k.val < h.val → W ∩ (C.circle k).disk.boundary = ∅) →
        ∃ W' ∈ diskSegments (L.image D.drawing) (C.circle outer).disk,
          W' ≠ W ∧ W' ⊆ awaySide (C.circle outer).disk.closedDisk W
            (C.circle inner).disk.openDisk ∧
          ∃ next : Fin n, next.val = h.val + 1 ∧
            (W' ∩ (C.circle next).disk.boundary).Nonempty ∧
            ∀ k : Fin n, k.val < next.val → W' ∩ (C.circle k).disk.boundary = ∅

/-- Exact reassembly of the unchanged geometric target, using the three
independent proof stages of Adler's Lemma 3. -/
theorem convexLinkage_of_stages {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {n : ℕ}
    (C : NestedJordanCycles D n) (L : PathLinkage G)
    (ht : ConvexTightContact C L) (hs : ConvexChordShape C L) (hu : ConvexSuccessor C L) :
    ConvexLinkage C L := by
  intro inner outer hi ho W hW
  obtain ⟨hzero, hcontact⟩ := ht inner outer hi ho W hW
  refine ⟨hzero, ?_, hu inner outer hi ho W hW⟩
  intro i hip
  obtain ⟨hunique, hsemi⟩ := hs outer ho W hW i hip
  refine ⟨hunique, ?_⟩
  intro X hx j hj
  exact ⟨hcontact i hip X hx j hj, hsemi X hx j hj⟩

#print axioms convexLinkage_of_stages
end Q23.Repair
