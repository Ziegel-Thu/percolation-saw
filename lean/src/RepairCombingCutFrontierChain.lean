import RepairCombingCutEvenFrontier
import Schoenflies.ParitySplitting

open Set Schoenflies
namespace Q23.Repair

local instance (G : FiniteMultigraph) : DecidableEq G.Vertex :=
  inferInstanceAs (DecidableEq (Fin G.vertexCount))
local instance (G : FiniteMultigraph) : Fintype G.Vertex :=
  inferInstanceAs (Fintype (Fin G.vertexCount))

private theorem sum_frontier_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    (z₁ z₂ : V) (b : V → ZMod 2) :
    (∑ v : V, b v * ((if z₁ = v then 1 else 0) + (if z₂ = v then 1 else 0))) =
      b z₁ + b z₂ := by
  simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq,Finset.sum_ite_eq]
  simp only [Finset.mem_univ,if_true]

/-- Closedness of the actual geometric frontier after all its original
edges have been drawn as endpoint-preserving polylines. Turns at bends
cancel in the edge's chain identity. At original vertices the exact
even degree, not the evenness of an abstract tree, cancels the boundary. -/
theorem evenFrontier_polygonal_closed {G : FiniteMultigraph} (E : Finset G.Edge)
    (hE : ∀ v, frontierDegreeParity E v = 0)
    (point : G.Vertex → Schoenflies.Plane) (pieces : G.Edge → List Piece)
    (hchain : ∀ e ∈ E, IsChainFrom (pieces e) (point (G.src e)) (point (G.dst e))) :
    IsClosedChain (E.toList.flatMap pieces) := by
  classical
  intro f
  rw [sum_map_flatMap]
  rw [Finset.sum_map_toList]
  have he : ∀ e ∈ E, ((pieces e).map (fun p => f p.1 + f p.2)).sum =
       f (point (G.src e)) + f (point (G.dst e)) := fun e h => hchain e h f
  rw [Finset.sum_congr rfl he]
  let inc (v : G.Vertex) (e : G.Edge) : ZMod 2 :=
    (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)
  have hv (v : G.Vertex) : (∑ e ∈ E, inc v e) = 0 := hE v
  have htotal : (∑ v : G.Vertex, ∑ e ∈ E, f (point v) * inc v e) = 0 := by
    simp only [← Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
  rw [Finset.sum_comm] at htotal
  have hs (e : G.Edge) : (∑ v : G.Vertex, f (point v) * inc v e) =
      f (point (G.src e)) + f (point (G.dst e)) :=
    sum_frontier_endpoint (G.src e) (G.dst e) (fun v => f (point v))
  simpa only [hs] using htotal

end Q23.Repair
#print axioms Q23.Repair.evenFrontier_polygonal_closed
