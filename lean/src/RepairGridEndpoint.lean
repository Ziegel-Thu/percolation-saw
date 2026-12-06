import RepairGridCore

namespace Q23.Repair

/-- The actual grid node corresponding to a named top/bottom terminal. -/
private def grid43EndpointNode (x : Grid43End) : Grid43Node :=
  (if x.2 then 3 else 0, x.1)

/-- Check the nine concrete routes against all six terminals.  The Boolean
list check ranges over precisely the segments occurring in each actual route. -/
private theorem grid43_endpoint_route_check (choice i : Fin 3) (x : Grid43End) :
    (grid43ChoiceRoutes choice i).all (fun s => decide
      ((grid43EndpointNode x = s.first ∨ grid43EndpointNode x = s.last) →
       (x = (grid43MatchingChoice choice i).1 ∨ x = (grid43MatchingChoice choice i).2))) = true := by
  rcases x with ⟨a,b⟩
  fin_cases choice <;> fin_cases i <;> fin_cases a <;> cases b <;> decide

private theorem grid43_endpoint_route_finite (choice i : Fin 3) (x : Grid43End)
    (s : Grid43Segment) (hs : s ∈ grid43ChoiceRoutes choice i)
    (hn : grid43EndpointNode x = s.first ∨ grid43EndpointNode x = s.last) :
    x = (grid43MatchingChoice choice i).1 ∨ x = (grid43MatchingChoice choice i).2 := by
  have hc := (List.all_eq_true.mp (grid43_endpoint_route_check choice i x)) s hs
  exact (of_decide_eq_true hc) hn

/-- The actual A/B/C route has no unintended one of the SIX named exterior
endpoints. From no-extra-branch on each physical segment plus finite route lists;
no new planarity or path-existence premise is added. -/
theorem grid43_endpoint_mem_route_ends {G : FiniteMultigraph}
    (M : Grid43Subdivision G) (choice i : Fin 3) (x : Grid43End)
    (hx : M.endpoint x ∈ M.routeVertices (grid43ChoiceRoutes choice i)) :
    x = (grid43MatchingChoice choice i).1 ∨ x = (grid43MatchingChoice choice i).2 := by
  obtain ⟨s, hs, hx⟩ := hx
  apply grid43_endpoint_route_finite choice i x s hs
  apply M.no_extra_branch s (grid43EndpointNode x)
  exact hx

end Q23.Repair

#print axioms Q23.Repair.grid43_endpoint_mem_route_ends
