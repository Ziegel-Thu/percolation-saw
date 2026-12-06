import RepairCombingFrameContractGrid

namespace Q23.Repair.CombingSwitch

open Set
noncomputable section

variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable {R : RailedAnnulus A a s} {b : ℕ} {hroom : 2 * (b + 3) + 10 ≤ a}
variable {S : GraphCycle G} {selected : Finset (Fin s)}
variable (F : Frame R b hroom S selected) (Q : FramePhysicalQuotient F)

private theorem qeq_mem (v : G.Vertex) (x : Q.graph.Vertex) :
    Q.q v = x ↔ v ∈ (Q.model.branchPath x).vertexSet := by
  rw [← Q.fiber_exact]
  rfl

private theorem zero_path_subsingleton (p : GraphPath G) (h : p.length = 0)
    (v w : G.Vertex) (hv : v ∈ p.vertexSet) (hw : w ∈ p.vertexSet) : v = w := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,rfl⟩ := hw
  have h' : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  rw [h']

private theorem qeq_contacts {v w : G.Vertex} (h : Q.q v = Q.q w) :
    v = w ∨ ∃ n, v ∈ (F.contact n).vertexSet ∧ w ∈ (F.contact n).vertexSet := by
  have hv := (qeq_mem F Q v (Q.q w)).mp h
  have hw := (qeq_mem F Q w (Q.q w)).mp rfl
  rcases Q.branch_cases (Q.q w) with h0 | ⟨n,hn⟩
  · exact Or.inl (zero_path_subsingleton _ h0 _ _ hv hw)
  · exact Or.inr ⟨n,hn ▸ hv,hn ▸ hw⟩

private def node (n : Grid43Node) : Q.graph.Vertex := Q.q (F.contact n).start

private theorem qcontact (n : Grid43Node) (v : G.Vertex) (h : v ∈ (F.contact n).vertexSet) :
    Q.q v = node F Q n := by
  obtain ⟨x,hx⟩ := Q.contact_quotient n
  have hv := (qeq_mem F Q v x).mpr (hx.symm ▸ h)
  have hs : (F.contact n).start ∈ (F.contact n).vertexSet := ⟨0,rfl⟩
  exact hv.trans ((qeq_mem F Q _ x).mpr (hx.symm ▸ hs)).symm

private theorem mem_contact_of_qcontact (n : Grid43Node) (v : G.Vertex)
    (hv : Q.q v = node F Q n) : v ∈ (F.contact n).vertexSet := by
  obtain ⟨x,hx⟩ := Q.contact_quotient n
  have hs : (F.contact n).start ∈ (F.contact n).vertexSet := ⟨0,rfl⟩
  exact hx ▸ (qeq_mem F Q v x).mp
    (hv.trans ((qeq_mem F Q _ x).mpr (hx.symm ▸ hs)))

private theorem node_inj : Function.Injective (node F Q) := by
  intro n m h
  by_contra hn
  exact disjoint_left.mp (F.contact_disjoint n m hn)
    ⟨0,rfl⟩ (mem_contact_of_qcontact F Q m _ h)

private theorem index_trichotomy (p : GraphPath G) (i : Fin (p.length + 1)) :
    i = 0 ∨ i = Fin.last p.length ∨ (0 < i.val ∧ i.val < p.length) := by
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · by_cases h' : i.val = p.length
    · exact Or.inr (Or.inl (Fin.ext h'))
    · exact Or.inr (Or.inr (by have := i.isLt; omega))

private theorem segment_q_endpoint (seg : Grid43Segment)
    (i : Fin ((F.segment seg).length+1)) (n : Grid43Node)
    (h : Q.q ((F.segment seg).vertex i) = node F Q n) :
    (i = 0 ∧ n = seg.first) ∨ (i = Fin.last _ ∧ n = seg.last) := by
  rcases index_trichotomy (F.segment seg) i with h0 | hL | ⟨hi,hj⟩
  · subst i
    exact Or.inl ⟨rfl,node_inj F Q (h.symm.trans (qcontact F Q _ _ (F.segment_start seg)))⟩
  · subst i
    exact Or.inr ⟨rfl,node_inj F Q (h.symm.trans (qcontact F Q _ _ (F.segment_finish seg)))⟩
  · exact (F.segment_inner_avoids_contacts seg i hi hj n
      (mem_contact_of_qcontact F Q n _ h)).elim

private theorem nodes_endpoints_ne (seg : Grid43Segment) : seg.first ≠ seg.last := by
  cases seg with
  | horizontal r c =>
    intro h
    have h' := congrArg (fun n : Grid43Node => n.2.val) h
    simp [Grid43Segment.first,Grid43Segment.last] at h'
  | vertical r c =>
    intro h
    have h' := congrArg (fun n : Grid43Node => n.1.val) h
    simp [Grid43Segment.first,Grid43Segment.last] at h'

private theorem q_vertex_inj (seg : Grid43Segment) :
    Function.Injective (Q.q ∘ (F.segment seg).vertex) := by
  intro i j h
  rcases qeq_contacts F Q h with he | ⟨n,hi,hj⟩
  · exact (F.segment seg).vertex_injective he
  · rcases segment_q_endpoint F Q seg i n (qcontact F Q n _ hi) with ⟨hi,hn⟩|⟨hi,hn⟩ <;>
    rcases segment_q_endpoint F Q seg j n (qcontact F Q n _ hj) with ⟨hj,hm⟩|⟨hj,hm⟩
    · exact hi.trans hj.symm
    · exact (nodes_endpoints_ne seg (hn.symm.trans hm)).elim
    · exact (nodes_endpoints_ne seg (hm.symm.trans hn)).elim
    · exact hi.trans hj.symm

private theorem raw_incident (P : GraphPath G) (i : Fin P.length) :
    G.src (P.edge i) ≠ G.dst (P.edge i) := by
  have hne : P.vertex i.castSucc ≠ P.vertex i.succ := by
    intro h
    have hv := congrArg Fin.val (P.vertex_injective h)
    simp at hv
  rcases P.incidence i with h|h
  · exact fun he => hne (h.1.symm.trans (he.trans h.2))
  · exact fun he => hne (h.2.symm.trans (he.symm.trans h.1))

private theorem indexed_label_exists (seg : Grid43Segment) (i : Fin (F.segment seg).length) :
    ∃ e, Q.edgeLabel e = (F.segment seg).edge i := by
  apply (Q.edge_survives _).mpr
  refine ⟨?_,raw_incident _ i⟩
  intro h
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (F.contact_segment_edge_disjoint n seg) hn ⟨i,rfl⟩

private def indexedEdge (seg : Grid43Segment) (i : Fin (F.segment seg).length) :
    Q.graph.Edge := Classical.choose (indexed_label_exists F Q seg i)

private theorem indexedEdge_label (seg : Grid43Segment) (i : Fin (F.segment seg).length) :
    Q.edgeLabel (indexedEdge F Q seg i) = (F.segment seg).edge i :=
  Classical.choose_spec (indexed_label_exists F Q seg i)

private def path (seg : Grid43Segment) : GraphPath Q.graph where
  length := (F.segment seg).length
  vertex := Q.q ∘ (F.segment seg).vertex
  edge := indexedEdge F Q seg
  vertex_injective := q_vertex_inj F Q seg
  incidence i := by
    have hsrc := Q.src_label (indexedEdge F Q seg i)
    have hdst := Q.dst_label (indexedEdge F Q seg i)
    rw [indexedEdge_label] at hsrc hdst
    rcases (F.segment seg).incidence i with h|h
    · exact Or.inl ⟨hsrc.symm.trans (congrArg Q.q h.1),hdst.symm.trans (congrArg Q.q h.2)⟩
    · exact Or.inr ⟨hsrc.symm.trans (congrArg Q.q h.1),hdst.symm.trans (congrArg Q.q h.2)⟩

private theorem path_edge_label (seg : Grid43Segment) (e : Q.graph.Edge) :
    e ∈ (path F Q seg).edgeSet ↔ Q.edgeLabel e ∈ (F.segment seg).edgeSet := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,(indexedEdge_label F Q seg i).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Q.edgeLabel.injective ((indexedEdge_label F Q seg i).trans hi)⟩

private theorem path_image (seg : Grid43Segment) :
    (path F Q seg).vertexSet = Q.q '' (F.segment seg).vertexSet := by
  ext x
  exact ⟨fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,hi⟩,fun ⟨_,⟨i,hi⟩,hx⟩ => ⟨i,congrArg Q.q hi |>.trans hx⟩⟩

private theorem intersection_nodes (seg t : Grid43Segment) (hne : seg ≠ t)
    (x : Q.graph.Vertex) (hx : x ∈ (path F Q seg).vertexSet)
    (ht : x ∈ (path F Q t).vertexSet) :
    ∃ n, node F Q n = x ∧ (n = seg.first ∨ n = seg.last) ∧
      (n = t.first ∨ n = t.last) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := ht
  change Q.q ((F.segment seg).vertex i) = x at hi
  change Q.q ((F.segment t).vertex j) = x at hj
  have hex : ∃ n, x = node F Q n := by
    rcases qeq_contacts F Q (hi.trans hj.symm) with h | ⟨n,hn,_⟩
    · rcases index_trichotomy (F.segment seg) i with h0|hL|⟨hi1,hi2⟩
      · subst i
        exact ⟨seg.first,hi.symm.trans (qcontact F Q _ _ (F.segment_start seg))⟩
      · subst i
        exact ⟨seg.last,hi.symm.trans (qcontact F Q _ _ (F.segment_finish seg))⟩
      · exact (F.segment_inner_avoids_segments seg t hne i hi1 hi2 ⟨j,h.symm⟩).elim
    · exact ⟨n,hi.symm.trans (qcontact F Q n _ hn)⟩
  obtain ⟨n,hn⟩ := hex
  refine ⟨n,hn.symm,?_,?_⟩
  · exact (segment_q_endpoint F Q seg i n (hi.trans hn)).imp And.right And.right
  · exact (segment_q_endpoint F Q t j n (hj.trans hn)).imp And.right And.right

private def projectedGrid : Grid43Subdivision Q.graph where
  node := node F Q
  node_injective := node_inj F Q
  segment := path F Q
  segment_positive := F.segment_positive
  segment_start seg := qcontact F Q _ _ (F.segment_start seg)
  segment_finish seg := qcontact F Q _ _ (F.segment_finish seg)
  no_extra_branch seg n := by
    rintro ⟨i,hi⟩
    exact (segment_q_endpoint F Q seg i n hi).imp And.right And.right
  vertex_intersection := intersection_nodes F Q
  edge_disjoint seg t hn := by
    apply disjoint_left.mpr
    intro e hs ht
    exact disjoint_left.mp (F.segment_edge_disjoint seg t hn)
      ((path_edge_label F Q seg e).mp hs) ((path_edge_label F Q t e).mp ht)

/-- Project the original segment paths along the actual marked quotient. -/
theorem frame_labelled_grid : Nonempty (FrameLabelledGrid F Q) :=
  ⟨⟨projectedGrid F Q,path_image F Q,fun _ => rfl,fun _ => rfl,path_edge_label F Q⟩⟩

/-- No topology or alternate cycle enters the subdivision child. -/
theorem frame_grid_image : Nonempty (FrameGridImage F Q) := by
  obtain ⟨B⟩ := frame_labelled_grid F Q
  exact frame_grid_image_of_labelled F Q B

end
end Q23.Repair.CombingSwitch

#print axioms Q23.Repair.CombingSwitch.frame_labelled_grid
#print axioms Q23.Repair.CombingSwitch.frame_grid_image
