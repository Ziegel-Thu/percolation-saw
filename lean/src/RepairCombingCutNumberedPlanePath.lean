import Schoenflies.Graph.PathGraph
import Mathlib.Data.List.OfFn

open Set
open scoped Graph
namespace Q23.Repair

/-- The actual numbered vertex range is retained when moving from the
finite indexed Q23 format into the ordered labelled plane-graph format. -/
theorem numbered_graph_path {α β : Type*} (G : Graph α β) {n : ℕ}
    (v : Fin (n+1) → α) (e : Fin n → β)
    (inj : Function.Injective v) (all : ∀ i, v i ∈ V(G))
    (step : ∀ i, G.IsLink (e i) (v i.castSucc) (v i.succ)) :
    G.IsPath (v 0) (List.ofFn e) (v (Fin.last n)) ∧
      G.walkVertices (v 0) (List.ofFn e) = range v := by
  induction n with
  | zero =>
    have last : Fin.last 0 = 0 := by apply Fin.ext; omega
    rw [last,List.ofFn_zero,Graph.walkVertices_nil]
    refine ⟨.nil (all _),?_⟩
    ext p
    constructor
    · intro h
      exact ⟨0,(Set.mem_singleton_iff.mp h).symm⟩
    · rintro ⟨i,rfl⟩
      rw [show i = 0 from by apply Fin.ext; omega]
      exact mem_singleton _
  | succ n ih =>
    let w (i : Fin (n+1)) := v i.succ
    let d (i : Fin n) := e i.succ
    have hcomm (i : Fin n) : i.castSucc.succ = i.succ.castSucc := by
      apply Fin.ext
      rfl
    obtain ⟨P,PV⟩ := ih w d (inj.comp (Fin.succ_injective (n+1))) (fun i => all i.succ)
      (fun i => by simpa only [w,d,hcomm] using step i.succ)
    have h : G.IsLink (e 0) (v 0) (w 0) :=
      step 0
    have h1 : w (Fin.last n) = v (Fin.last (n+1)) := rfl
    have fresh : v 0 ∉ G.walkVertices (w 0) (List.ofFn d) := by
      rw [PV]
      rintro ⟨i,hi⟩
      exact Fin.succ_ne_zero i (inj hi)
    have he : List.ofFn e = e 0 :: List.ofFn d := List.ofFn_succ
    rw [he,← h1,Graph.walkVertices_cons h,PV]
    refine ⟨.cons h P fresh,?_⟩
    ext p
    constructor
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact Or.inl rfl
      · intro j
        exact Or.inr ⟨j,rfl⟩

end Q23.Repair
#print axioms Q23.Repair.numbered_graph_path
