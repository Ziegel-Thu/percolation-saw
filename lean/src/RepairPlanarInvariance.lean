import RepairPlanarInvarianceWork

namespace Q23.Repair

/-- Planar invariance of domain, in the exact open-subspace form required by
JordanDisk: a continuous injection from an open plane region is an open map.
Proved by covering-space phase lifting and the antipodal difference argument
on small closed disks; the source subtype and hypotheses are unchanged. -/
theorem planar_invariance_of_domain (U : Set Plane) (hU : IsOpen U)
    (f : U → Plane) (hf : Continuous f) (hi : Function.Injective f) : IsOpenMap f := by
  exact PlanarInvariance.plane_openMap U hU f hf hi

end Q23.Repair

#print axioms Q23.Repair.planar_invariance_of_domain
