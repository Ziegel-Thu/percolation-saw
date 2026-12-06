import RepairCombingCutMarkedParitySides

open Set Schoenflies
namespace Q23.Repair
local notation "E" => Schoenflies.Plane
local notation "eucl" => Q23.External.planeHomeomorph

/-- The contractible-shell branch: genuine disjoint original frontier
cycles, all separating the same ball center from both protected ends,
give the original marked nested-family interface, with no presupposed
ordering of the shells. -/
theorem annular_marked_nested_family_of_parity_shells {G : FiniteMultigraph} {d : LocalDrawing G}
    (r : ℕ) (C : Fin (r+1) → EmbeddedJordanCycle d) (pieces : Fin (r+1) → List Piece)
    (trace : ∀ i, cover (pieces i) = eucl ⁻¹' (C i).disk.boundary)
    (closed : ∀ i, IsClosedChain (pieces i))
    (boundaryDis : Pairwise (fun i j => Disjoint (C i).disk.boundary (C j).disk.boundary))
    (vertexDis : Pairwise (fun i j => Disjoint (C i).cycle.vertexSet (C j).cycle.vertexSet))
    (dir center hole ext : E) (hDir : Schoenflies.Plane.IsDirection dir)
    (generic : ∀ i, ∀ p ∈ pieces i, hgt dir p.1 ≠ hgt dir p.2)
    (centerOff : ∀ i, center ∉ cover (pieces i))
    (holeOff : ∀ i, hole ∉ cover (pieces i))
    (extOut : ∀ i, eucl ext ∉ (C i).disk.closedDisk)
    (cDiff : ∀ i, parity dir (pieces i) center ≠ parity dir (pieces i) ext)
    (hSame : ∀ i, parity dir (pieces i) hole = parity dir (pieces i) ext) :
    Nonempty (AnnularMarkedNestedFamily d r (eucl hole)) := by
  have side (i : Fin (r+1)) := (C i).disk.parity_pair_places_marked_ring (pieces i)
    (trace i) (closed i) dir center hole ext hDir (generic i)
    (centerOff i) (holeOff i) (extOut i) (cDiff i) (hSame i)
  obtain ⟨σ,order⟩ := exists_strictly_sorted_essential_seams (r+1) (fun i => (C i).disk)
    (eucl center) (fun i => (side i).1) boundaryDis
  exact ⟨⟨fun i => C (σ i),fun i j h => order i j h,
    fun _ _ ne => vertexDis (fun eq => ne (σ.injective eq)),(side (σ (Fin.last r))).2⟩⟩

end Q23.Repair
#print axioms Q23.Repair.annular_marked_nested_family_of_parity_shells
