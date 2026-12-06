import RepairLatticeSegments
import RepairBandData

open Set

namespace Q23.Repair

private theorem latticePoint_injective_supply : Function.Injective latticePoint := by
  intro a b h
  have h₁ : (a.1 : ℝ) = b.1 := congrArg Prod.fst h
  have h₂ : (a.2 : ℝ) = b.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

private theorem lattice_distance_one_supply {a b : Vertex} (h : latticeAdj a b) :
    |(b.1 : ℝ) - a.1| + |(b.2 : ℝ) - a.2| = 1 := by
  unfold latticeAdj at h
  have hz : (Int.natAbs (a.1-b.1) : ℤ) + (Int.natAbs (a.2-b.2) : ℤ) = 1 := by
    exact_mod_cast h
  have hz' : |a.1 - b.1| + |a.2 - b.2| = (1 : ℤ) := by
    simpa only [Int.natCast_natAbs] using hz
  have hr : |(a.1 : ℝ) - b.1| + |(a.2 : ℝ) - b.2| = 1 := by exact_mod_cast hz'
  rwa [abs_sub_comm (b.1 : ℝ), abs_sub_comm (b.2 : ℝ)]

private theorem lattice_adj_symm_supply {a b : Vertex} (h : latticeAdj a b) :
    latticeAdj b a := by
  simpa only [latticeAdj, ← neg_sub a.1 b.1, ← neg_sub a.2 b.2, Int.natAbs_neg] using h

private theorem common_end_supply {a b c : Vertex} {z : Plane}
    (hab : latticeAdj a b) (hac : latticeAdj a c) (hbc : b ≠ c)
    (hb : z ∈ segment ℝ (latticePoint a) (latticePoint b))
    (hc : z ∈ segment ℝ (latticePoint a) (latticePoint c)) : z = latticePoint a := by
  rw [segment_eq_image_lineMap] at hb hc
  obtain ⟨t, ht, htz⟩ := hb
  obtain ⟨u, hu, huz⟩ := hc
  have component (p : Vertex) (r : ℝ) (h : AffineMap.lineMap (k := ℝ)
      (latticePoint a) (latticePoint p) r = z) :
      z.1 - a.1 = r * ((p.1 : ℝ) - a.1) ∧
      z.2 - a.2 = r * ((p.2 : ℝ) - a.2) := by
    rw [AffineMap.lineMap_apply_module] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (1 - r) * (a.1 : ℝ) + r * (p.1 : ℝ) = z.1 at h₁
    change (1 - r) * (a.2 : ℝ) + r * (p.2 : ℝ) = z.2 at h₂
    constructor <;> linarith only [h₁,h₂]
  have distθ (p : Vertex) (r : ℝ) (hr : 0 ≤ r) (hap : latticeAdj a p)
      (h : AffineMap.lineMap (k := ℝ) (latticePoint a) (latticePoint p) r = z) :
      |z.1 - a.1| + |z.2 - a.2| = r := by
    rw [(component p r h).1, (component p r h).2, abs_mul, abs_mul, abs_of_nonneg hr,
      ← mul_add, lattice_distance_one_supply hap, mul_one]
  have htu := (distθ b t ht.1 hab htz).symm.trans (distθ c u hu.1 hac huz)
  subst u
  by_cases h0 : t = 0
  · simpa only [h0, AffineMap.lineMap_apply_zero] using htz.symm
  · have hb₁ := (component b t htz).1.symm.trans (component c t huz).1
    have hb₂ := (component b t htz).2.symm.trans (component c t huz).2
    have h₁ : (b.1 : ℝ) = c.1 := by linarith only [mul_left_cancel₀ h0 hb₁]
    have h₂ : (b.2 : ℝ) = c.2 := by linarith only [mul_left_cancel₀ h0 hb₂]
    exact False.elim (hbc (Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)))

/-- Two distinct physical bonds have no shared interior point in the straight drawing. -/
theorem uniformSupply_lattice_segments_meet_at_ends {a b c d : Vertex} {z : Plane}
    (hab : latticeAdj a b) (hcd : latticeAdj c d)
    (hnot : edgeOfAdjacent a b hab ≠ edgeOfAdjacent c d hcd)
    (hz₁ : z ∈ segment ℝ (latticePoint a) (latticePoint b))
    (hz₂ : z ∈ segment ℝ (latticePoint c) (latticePoint d)) :
    (z = latticePoint a ∨ z = latticePoint b) ∧
      (z = latticePoint c ∨ z = latticePoint d) := by
  have h := lattice_segments_inter_common_endpoint a b c d z hab hcd hz₁ hz₂
  have hnot₁ : ¬(a = c ∧ b = d) := by rintro ⟨rfl,rfl⟩; exact hnot rfl
  have hnot₂ : ¬(a = d ∧ b = c) := by
    rintro ⟨rfl,rfl⟩
    apply hnot
    apply Subtype.ext
    exact Sym2.eq_swap
  rcases h with (rfl | rfl) | (rfl | rfl)
  · have he := common_end_supply hab hcd (fun h => hnot₁ ⟨rfl,h⟩) hz₁ hz₂
    exact ⟨Or.inl he,Or.inl he⟩
  · have he := common_end_supply hab (lattice_adj_symm_supply hcd)
      (fun h => hnot₂ ⟨rfl,h⟩) hz₁ (by rwa [segment_symm])
    exact ⟨Or.inl he,Or.inr he⟩
  · have he := common_end_supply (lattice_adj_symm_supply hab) hcd
      (fun h => hnot₂ ⟨h,rfl⟩) (by rwa [segment_symm]) hz₂
    exact ⟨Or.inr he,Or.inl he⟩
  · have he := common_end_supply (lattice_adj_symm_supply hab) (lattice_adj_symm_supply hcd)
      (fun h => hnot₁ ⟨h,rfl⟩) (by rwa [segment_symm]) (by rwa [segment_symm])
    exact ⟨Or.inr he,Or.inr he⟩

/-- A finite physical lattice graph, using exactly the supplied vertices and
bond identities. Segment geometry is constructed, not taken as a field. -/
structure UniformSupplyLatticeGraph where
  graph : FiniteMultigraph
  vertex : graph.Vertex → Vertex
  vertex_injective : Function.Injective vertex
  adjacent : ∀ e : graph.Edge, latticeAdj (vertex (graph.src e)) (vertex (graph.dst e))
  edge_injective : Function.Injective
    (fun e : graph.Edge => edgeOfAdjacent (vertex (graph.src e)) (vertex (graph.dst e)) (adjacent e))

def UniformSupplyLatticeGraph.arc (P : UniformSupplyLatticeGraph) (e : P.graph.Edge)
    (t : UnitInterval) : Plane :=
  AffineMap.lineMap (k := ℝ) (latticePoint (P.vertex (P.graph.src e)))
    (latticePoint (P.vertex (P.graph.dst e))) t.val

theorem UniformSupplyLatticeGraph.arc_injective (P : UniformSupplyLatticeGraph) (e : P.graph.Edge) :
    Function.Injective (P.arc e) := by
  apply (AffineMap.lineMap_injective ℝ ?_).comp Subtype.val_injective
  intro h
  have hh := latticePoint_injective_supply h
  have ha := P.adjacent e
  simp [latticeAdj,hh] at ha

theorem UniformSupplyLatticeGraph.arc_range (P : UniformSupplyLatticeGraph) (e : P.graph.Edge) :
    range (P.arc e) = segment ℝ (latticePoint (P.vertex (P.graph.src e)))
      (latticePoint (P.vertex (P.graph.dst e))) := by
  rw [segment_eq_image_lineMap]
  ext z
  exact ⟨fun ⟨t,h⟩ => ⟨t.val,t.property,h⟩,
    fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩⟩

theorem UniformSupplyLatticeGraph.arc_start (P : UniformSupplyLatticeGraph) (e : P.graph.Edge) :
    P.arc e intervalZero = latticePoint (P.vertex (P.graph.src e)) :=
  AffineMap.lineMap_apply_zero _ _

theorem UniformSupplyLatticeGraph.arc_end (P : UniformSupplyLatticeGraph) (e : P.graph.Edge) :
    P.arc e intervalOne = latticePoint (P.vertex (P.graph.dst e)) :=
  AffineMap.lineMap_apply_one _ _

def UniformSupplyLatticeGraph.drawing (P : UniformSupplyLatticeGraph) : LocalDrawing P.graph where
  vertexPoint := latticePoint ∘ P.vertex
  vertex_injective := latticePoint_injective_supply.comp P.vertex_injective
  localEdges := univ
  edgeArc := fun e _ => P.arc e
  arc_continuous := by
    intro e _
    unfold UniformSupplyLatticeGraph.arc
    rw [show (fun t : UnitInterval => AffineMap.lineMap (k := ℝ)
      (latticePoint (P.vertex (P.graph.src e))) (latticePoint (P.vertex (P.graph.dst e))) t.val) =
      fun t => (1 - t.val) • latticePoint (P.vertex (P.graph.src e)) +
        t.val • latticePoint (P.vertex (P.graph.dst e)) by
        funext t; exact AffineMap.lineMap_apply_module _ _ _]
    fun_prop
  arc_start := fun e _ => P.arc_start e
  arc_end := fun e _ => P.arc_end e
  arc_simple := fun e _ _ _ h => Or.inl (P.arc_injective e h)
  arc_avoids_vertices := by
    intro e _ t h0 h1 v h
    have hz : latticePoint (P.vertex v) ∈ range (P.arc e) := ⟨t,h⟩
    rw [P.arc_range] at hz
    rcases lattice_vertex_on_segment_endpoint _ _ _ (P.adjacent e) hz with hv|hv
    · exact h0 (P.arc_injective e (h.trans (hv ▸ P.arc_start e).symm))
    · exact h1 (P.arc_injective e (h.trans (hv ▸ P.arc_end e).symm))
  arcs_intersect_at_ends := by
    intro e f _ _ hef t u heq
    have he : P.arc e t ∈ range (P.arc e) := ⟨t,rfl⟩
    have hf : P.arc e t ∈ range (P.arc f) := ⟨u,heq.symm⟩
    rw [P.arc_range] at he hf
    obtain ⟨h,k⟩ := uniformSupply_lattice_segments_meet_at_ends
      (P.adjacent e) (P.adjacent f) (P.edge_injective.ne hef) he hf
    exact ⟨h.imp (fun h => P.arc_injective e (h.trans (P.arc_start e).symm))
      (fun h => P.arc_injective e (h.trans (P.arc_end e).symm)),
      k.imp (fun h => P.arc_injective f (heq.symm.trans (h.trans (P.arc_start f).symm)))
      (fun h => P.arc_injective f (heq.symm.trans (h.trans (P.arc_end f).symm)))⟩

theorem UniformSupplyLatticeGraph.drawing_edgeImage (P : UniformSupplyLatticeGraph)
    (e : P.graph.Edge) :
    P.drawing.edgeImage e = segment ℝ (latticePoint (P.vertex (P.graph.src e)))
      (latticePoint (P.vertex (P.graph.dst e))) := by
  rw [← P.arc_range]
  simp [LocalDrawing.edgeImage, UniformSupplyLatticeGraph.drawing]

end Q23.Repair
#print axioms Q23.Repair.uniformSupply_lattice_segments_meet_at_ends
#print axioms Q23.Repair.UniformSupplyLatticeGraph.drawing
#print axioms Q23.Repair.UniformSupplyLatticeGraph.drawing_edgeImage
