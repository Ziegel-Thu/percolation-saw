# Protected closure recovery: scope and fidelity

Original paper: annular § “从循环回到指定起点的路径”, lines 365–377;
percolation.tex 246–280. This child formalizes the inverse transformation on
the actual finite auxiliary graph, independent of geometry and supply.

1. Every protected synthetic vertex has exactly two incident graph edges.
   Both occur in every cycle visiting all terminals; assigning one half to
   the endpoint it contracts toward does not discard the physical edge label.
2. Take the original cycle's maximal zero-edge paths and preserve its
   cyclic sequence of all remaining edge identities. The coordinate of a
   contracted path is constant, and equal physical coordinates of any two
   cycle vertices imply the same contracted branch: each protected vertex
   meets its physical owner along the forced half edge.
3. Cut the single retained virtual closure edge. The other edges include
   every original nonvirtual noncollapsed edge exactly at its old identity.
   Orient the resulting graph path by the two prescribed lattice endpoint
   labels, then interpret its vertex sequence as a lattice SAW. Its physical
   edge set and vertex set are exact, not inclusions. Exterior segment order
   is not constrained.
4. The graph cannot have only the single retained closure edge on the
   cycle: cutting it would then leave a coordinate-constant path, contrary
   to distinct endpoints. This treats the length-one physical SAW case
   without silently requiring a graph-cycle length greater than two after
   contraction.

The typed composition theorem `recover_of_stages` was compiled and audited
before proving either child. It uses the original concrete recovery result,
not a hypothesis that assumes the lattice SAW. The result
`Q23.Repair.ProtectedCycleEncoding.recover` is clean; it does not claim that
the finite auxiliary embedding, geometry, original selected circle, or
full Q23 theorem have been proved.

An additional concrete child, `ProtectedBuild.initial_cycle`, verifies that
the untouched original walk really supplies at least one terminal cycle in
the declared auxiliary graph. Finite ranks 2i order original path vertices;
rank 2i+1 exists only for a protected midpoint. The final rank is the virtual
closure vertex, whose successor is the original start. Consecutive ranks form
the exact concrete ordinary step, its two halves, or one of the two closure
edges. At least three vertices (two distinct endpoints and the closure)
ensure that reversing the same unoriented graph edge cannot occur twice in
this simple cyclic order. Its typed gate `initial_cycle_of_order` was compiled
before these witnesses; both declarations audit without `sorryAx`.
