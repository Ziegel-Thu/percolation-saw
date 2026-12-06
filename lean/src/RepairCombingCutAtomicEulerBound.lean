import RepairCombingCutEulerStep
import RepairCombingCutFrontierConnectivity

open Set Metric SimpleGraph Schoenflies
namespace Q23.Repair

local instance (G : FiniteMultigraph) : DecidableEq G.Edge :=
  inferInstanceAs (DecidableEq (Fin G.edgeCount))
local instance (G : FiniteMultigraph) : Fintype G.Edge :=
  inferInstanceAs (Fintype (Fin G.edgeCount))

namespace LabelledAtomicDrawing

variable {G : FiniteMultigraph} {full : List Piece} (A : LabelledAtomicDrawing G full)

include A in
private theorem chord_cycle_from_connected_support
    (clean : CleanAtomicOverlay full) (T : Finset G.Edge)
    (hConn : ∀ u v : (univ : Set G.Vertex),
      (G.frontierConnectorGraph univ (↑T : Set G.Edge)).Reachable u v)
    (e : G.Edge) (he : e ∉ T) :
    ∃ C : GraphCycle G, e ∈ C.edgeFinset ∧ C.edgeFinset ⊆ insert e T := by
  let u : (univ : Set G.Vertex) := ⟨G.src e,mem_univ _⟩
  let v : (univ : Set G.Vertex) := ⟨G.dst e,mem_univ _⟩
  obtain ⟨P,hs,ht,_,hP⟩ := G.frontierConnector_path univ (↑T : Set G.Edge) u v (hConn u v)
  have hN : G.src e ≠ G.dst e := A.no_loop clean e
  have hPos : 0 < P.length := by
    by_contra! h
    have e0 : (0 : Fin (P.length+1)) = Fin.last P.length := by apply Fin.ext; simp; omega
    apply hN
    change P.start = G.src e at hs
    change P.finish = G.dst e at ht
    rw [← hs,← ht]
    exact congrArg P.vertex e0
  have hi : G.Incident e P.finish P.start := Or.inr ⟨hs.symm,ht.symm⟩
  obtain ⟨C,_,hc⟩ := graphCycle_of_path_and_edge P hPos e hi (fun hp => he (hP hp))
  refine ⟨C,C.mem_edgeFinset.mpr (hc.symm ▸ mem_insert e P.edgeSet),?_⟩
  intro f hf
  have hh := C.mem_edgeFinset.mp hf
  rw [hc] at hh
  rcases hh with rfl|hh
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hP hh)

include A in
/-- Euler's lower face budget suffices for the dual cotree theorem and
does not need an equality or a leaf induction. Starting from any
connected spanning old edge support, each new chord is on an old-label
cycle and strictly increases the number of actual complementary faces. -/
theorem atomic_euler_lower_of_connected_support
    (clean : CleanAtomicOverlay full) (T : Finset G.Edge)
    (hConn : ∀ u v : (univ : Set G.Vertex),
      (G.frontierConnectorGraph univ (↑T : Set G.Edge)).Reachable u v) :
    Nat.card ((↑T : Set G.Edge)ᶜ : Set G.Edge) + 1 ≤ Nat.card (OverlayFace full) := by
  have partial_count (K : Finset G.Edge) (hK : Disjoint K T) :
      K.card + 1 ≤ Nat.card (OverlayFace (A.atomicPieces (T ∪ K))) := by
    induction K using Finset.induction_on with
    | empty =>
      haveI : Finite (OverlayFace (A.atomicPieces (T ∪ ∅))) :=
        overlayFace_finite _ (A.atomicPieces_clean _ clean)
      haveI : Nonempty (OverlayFace (A.atomicPieces (T ∪ ∅))) := overlayFace_nonempty _
      exact Nat.card_pos
    | @insert e S he ih =>
      have sep := Finset.disjoint_insert_left.mp hK
      have heold : e ∉ T ∪ S := by simp [sep.1,he]
      obtain ⟨C,heC,hC⟩ := A.chord_cycle_from_connected_support clean T hConn e sep.1
      have hC' : C.edgeFinset ⊆ insert e (T ∪ S) :=
        hC.trans (Finset.insert_subset_insert _ Finset.subset_union_left)
      have hGrow := A.face_count_insert_cycle_edge clean (T ∪ S) e heold C hC' heC
      have hOld := ih sep.2
      have eUnion : insert e (T ∪ S) = T ∪ insert e S := by
        ext f
        simp only [Finset.mem_insert,Finset.mem_union]
        tauto
      have hEq := congrArg (fun S : Finset G.Edge => Nat.card (OverlayFace (A.atomicPieces S))) eUnion
      have hGrow' := hGrow.trans_eq hEq
      rw [Finset.card_insert_of_notMem he]
      omega
  let K : Finset G.Edge := Finset.univ \ T
  have hD : Disjoint K T := Finset.disjoint_sdiff.symm
  have h1 := partial_count K hD
  have eAll : T ∪ K = Finset.univ := by
    ext e
    simp [K]
  rw [eAll] at h1
  have hSet : (↑K : Set G.Edge) = (↑T : Set G.Edge)ᶜ := by
    ext
    simp [K]
  have hCard : Nat.card ((↑T : Set G.Edge)ᶜ : Set G.Edge) = K.card := by
    rw [← hSet]
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have hsub : full ⊆ A.atomicPieces (Finset.univ : Finset G.Edge) := by
    intro p hp
    obtain ⟨e,he⟩ := A.labels.surjective ⟨p,hp⟩
    exact A.mem_atomicPieces.mpr ⟨e,Finset.mem_univ _,congrArg Subtype.val he⟩
  haveI : Finite (OverlayFace full) := overlayFace_finite _ clean
  have hb := Nat.card_le_card_of_surjective _ (OverlayFace.forget_surjective
    (A.atomicPieces_subset_full (Finset.univ : Finset G.Edge)) clean.nondeg)
  rw [hCard]
  exact h1.trans hb

end LabelledAtomicDrawing
end Q23.Repair
#print axioms Q23.Repair.LabelledAtomicDrawing.atomic_euler_lower_of_connected_support
