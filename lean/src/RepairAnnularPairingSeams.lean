import RepairAnnularContractedSmaller

open Set
namespace Q23.Repair
namespace GridContactCollapse
variable {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G} {a s : ℕ}
variable (R : RailedAnnulus A a s)

/-- Physical row or rail edges in the pairing support are drawn wholly
in that exact closed region. -/
theorem strictOriginalEdge_image_subset {e : G.Edge} (h : e ∈ strictOriginalEdges R) :
    A.drawing.edgeImage e ⊆ A.closedRegion := by
  rcases h with h | h
  · obtain ⟨r,hr⟩ := mem_iUnion.mp h
    exact fun z hz => R.circles_in_annulus r (Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hr,hz⟩⟩))
  · obtain ⟨t,ht⟩ := mem_iUnion.mp h
    exact fun z hz => R.rail_in_annulus t (Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨ht,hz⟩⟩))

private theorem strictOriginalEdges_local {e : G.Edge} (h : e ∈ strictOriginalEdges R) :
    e ∈ A.drawing.localEdges := by
  rcases h with h | h
  · obtain ⟨r,hr⟩ := mem_iUnion.mp h
    exact (R.circle r).edges_local hr
  · obtain ⟨t,ht⟩ := mem_iUnion.mp h
    exact R.rail_edges_local t ht

/-- A nontrivial linkage path supported on strict original grid edges
cannot leave the pairing band. This permits exact outside seams without
requiring it to avoid the two boundary rows altogether. -/
theorem strictOriginal_path_image_subset (P : GraphPath G) (hp : 0 < P.length)
    (he : P.edgeSet ⊆ strictOriginalEdges R) : A.drawing.pathImage P ⊆ A.closedRegion := by
  rintro z (⟨v,⟨i,rfl⟩,rfl⟩ | hz)
  · have vclosed (i : Fin P.length) (j : Fin (P.length+1))
        (h : j = i.castSucc ∨ j = i.succ) :
        A.drawing.vertexPoint (P.vertex j) ∈ A.closedRegion := by
      let e := P.edge i
      have hE : e ∈ strictOriginalEdges R := he ⟨i,rfl⟩
      have hL := strictOriginalEdges_local R hE
      have hs : A.drawing.vertexPoint (G.src e) ∈ A.closedRegion :=
        strictOriginalEdge_image_subset R hE (mem_iUnion.mpr ⟨hL,⟨intervalZero,A.drawing.arc_start _ _⟩⟩)
      have ht : A.drawing.vertexPoint (G.dst e) ∈ A.closedRegion :=
        strictOriginalEdge_image_subset R hE (mem_iUnion.mpr ⟨hL,⟨intervalOne,A.drawing.arc_end _ _⟩⟩)
      rcases P.incidence i with h' | h' <;> rcases h with rfl | rfl
      · exact h'.1 ▸ hs
      · exact h'.2 ▸ ht
      · exact h'.2 ▸ ht
      · exact h'.1 ▸ hs
    refine Fin.cases ?_ (fun j => vclosed j j.succ (Or.inr rfl)) i
    exact vclosed ⟨0,hp⟩ 0 (Or.inl rfl)
  · obtain ⟨e,he'⟩ := mem_iUnion.mp hz
    obtain ⟨he',hz⟩ := mem_iUnion.mp he'
    exact strictOriginalEdge_image_subset R (he he') hz

end GridContactCollapse

/-- If a physical seam touches the pairing band only at the designated
endpoint, it cannot touch any other path in the disjoint pairing family. -/
theorem paired_linkage_seam_exact {G : FiniteMultigraph} {A : LocalAnnulusEmbedding G}
    {ι : Type*} (P : ι → GraphPath G) (w : ι → G.Vertex)
    (hV : ∀ i, w i ∈ (P i).vertexSet)
    (hP : ∀ i, A.drawing.pathImage (P i) ⊆ A.closedRegion)
    (hd : ∀ i j, i ≠ j → Disjoint (P i).vertexSet (P j).vertexSet)
    (S : ι → Set Plane)
    (hs : ∀ i, S i ∩ A.closedRegion ⊆ {A.drawing.vertexPoint (w i)}) :
    (∀ i, S i ∩ A.drawing.pathImage (P i) ⊆ {A.drawing.vertexPoint (w i)}) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (A.drawing.pathImage (P j))) := by
  constructor
  · exact fun i z hz => hs i ⟨hz.1,hP i hz.2⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have he := Set.mem_singleton_iff.mp (hs i ⟨hz,hP j hz'⟩)
    have hw : w i ∈ (P j).vertexSet :=
      (A.drawing.vertex_mem_pathImage_iff _ _).mp (he ▸ hz')
    exact Set.disjoint_left.mp (hd i j hne) (hV i) hw

#print axioms GridContactCollapse.strictOriginal_path_image_subset
#print axioms paired_linkage_seam_exact
end Q23.Repair
