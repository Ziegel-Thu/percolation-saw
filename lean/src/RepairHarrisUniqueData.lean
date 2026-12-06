import RepairHarrisData

open Set MeasureTheory
namespace Q23.RepairPercolation.Harris

instance countableEdge : Countable Edge := by
  unfold Edge
  infer_instance

/-- Actual distinct infinite components, represented as vertex sets. -/
def infiniteClusters (ω : Environment) : Set (Set Vertex) :=
  {C | ∃ v : Vertex, inInfiniteCluster ω v ∧ C = openCluster ω v}

/-- Extended count: finite values count components, `⊤` means infinitely many. -/
noncomputable def clusterCount (ω : Environment) : ℕ∞ := (infiniteClusters ω).encard

/-- Set finitely many physical edge bits to the prescribed values. -/
noncomputable def forceFinite (I : Finset Edge) (a : Edge → Bool) (ω : Environment) : Environment :=
  fun e => if e ∈ I then a e else ω e

theorem measurable_forceFinite (I : Finset Edge) (a : Edge → Bool) :
    Measurable (forceFinite I a) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ I
  · simpa [forceFinite, he] using (measurable_const : Measurable (fun _ : Environment => a e))
  · simpa [forceFinite, he] using measurable_pi_apply e

@[simp] theorem forceFinite_empty (a : Edge → Bool) (ω : Environment) :
    forceFinite ∅ a ω = ω := by
  funext e
  simp [forceFinite]

@[simp] theorem forceFinite_outside (I : Finset Edge) (a : Edge → Bool)
    (ω : Environment) (e : Edge) (he : e ∉ I) : forceFinite I a ω e = ω e := by
  simp [forceFinite, he]

theorem openAdj_symmetric (ω : Environment) {v w : Vertex} :
    openAdj ω v w → openAdj ω w v := by
  rintro ⟨h, hh⟩
  have hs : latticeAdj w v := by
    unfold latticeAdj at h ⊢
    rw [← Int.natAbs_neg (w.1 - v.1), neg_sub,
      ← Int.natAbs_neg (w.2 - v.2), neg_sub]
    exact h
  refine ⟨hs, ?_⟩
  have he : edgeOfAdjacent w v hs = edgeOfAdjacent v w h := by
    apply Subtype.ext
    exact Sym2.eq_swap
  simpa only [he] using hh

theorem cluster_eq_of_connected (ω : Environment) {v w : Vertex}
    (hvw : w ∈ openCluster ω v) : openCluster ω v = openCluster ω w := by
  letI : Std.Symm (openAdj ω) := ⟨fun _ _ => openAdj_symmetric ω⟩
  have hwv : Relation.ReflTransGen (openAdj ω) w v := symm hvw
  ext x
  constructor
  · intro h
    exact hwv.trans h
  · intro h
    exact hvw.trans h

theorem uniqueInfinite_iff_count_le_one (ω : Environment) :
    UniqueInfinite ω ↔ clusterCount ω ≤ 1 := by
  rw [clusterCount, Set.encard_le_one_iff_subsingleton]
  constructor
  · intro h C hC D hD
    obtain ⟨v, hv, rfl⟩ := hC
    obtain ⟨w, hw, rfl⟩ := hD
    exact cluster_eq_of_connected ω (h v w hv hw)
  · intro h v w hv hw
    have he := h (show openCluster ω v ∈ infiniteClusters ω from ⟨v, hv, rfl⟩)
      (show openCluster ω w ∈ infiniteClusters ω from ⟨w, hw, rfl⟩)
    rw [he]
    exact Relation.ReflTransGen.refl

theorem clusterCount_translate (ω : Environment) (z : Vertex) :
    clusterCount (Q23.RepairTranslation.translateEnvironment z ω) = clusterCount ω := by
  let t : Vertex → Vertex := fun v => v + z
  have ht : Function.Injective t := fun _ _ h => add_right_cancel h
  have himage : Set.image t '' infiniteClusters
      (Q23.RepairTranslation.translateEnvironment z ω) = infiniteClusters ω := by
    ext C
    constructor
    · rintro ⟨D, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v + z, (Q23.RepairTranslation.inInfiniteCluster_translate z ω v).1 hv, ?_⟩
      exact Q23.RepairTranslation.openCluster_translate z ω v
    · rintro ⟨v, hv, rfl⟩
      refine ⟨openCluster (Q23.RepairTranslation.translateEnvironment z ω) (v - z),
        ⟨v - z, ?_, rfl⟩, ?_⟩
      · apply (Q23.RepairTranslation.inInfiniteCluster_translate z ω (v - z)).2
        simpa only [sub_add_cancel] using hv
      · simpa only [sub_add_cancel] using
          Q23.RepairTranslation.openCluster_translate z ω (v - z)
  unfold clusterCount
  rw [← himage, ht.image_injective.encard_image]

/-- Delete a vertex and its incident edges; all paths are still finite paths in
an explicitly specified subrelation of the original open graph. -/
def deletedAdj (ω : Environment) (v : Vertex) (x y : Vertex) : Prop :=
  openAdj ω x y ∧ x ≠ v ∧ y ≠ v

def deletedCluster (ω : Environment) (v x : Vertex) : Set Vertex :=
  {y | Relation.ReflTransGen (deletedAdj ω v) x y}

/-- An encounter/trifurcation vertex has three distinct infinite branches after
its deletion, all belonging to its original component. Finite extra branches
are permitted; they do not affect the boundary-counting argument. -/
def Trifurcation (ω : Environment) (v : Vertex) : Prop :=
  ∃ a : Fin 3 → Vertex,
    (∀ i, a i ∈ openCluster ω v ∧ (deletedCluster ω v (a i)).Infinite) ∧
    ∀ i j, i ≠ j → a j ∉ deletedCluster ω v (a i)

end Q23.RepairPercolation.Harris

#print axioms Q23.RepairPercolation.Harris.uniqueInfinite_iff_count_le_one
#print axioms Q23.RepairPercolation.Harris.measurable_forceFinite
