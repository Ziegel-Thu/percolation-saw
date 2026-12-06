# Q23: interstitial check for the physical combing application

This audit concerns `combedDiskData_of_combing` (with the source's abstract
combing theorem supplied), not its downstream theorem with the entire Q23
combing proof as a dependency.

| Manuscript obligation | Lean obligation / check |
| --- | --- |
| percolation.tex:240–252, anchor still on the original walk and one of three closed bands misses both endpoints | `actual_combed_band_choice`: uses the original walk bounds and subset of original defects; both endpoint exclusions hold in the selected closed band. No endpoint-side assumption is substituted. |
| percolation.tex:254–269 and annular.tex:365–378, include P and every inside open bond, split protected outside edges with real midpoint terminals, and close at the same endpoints with a ghost | `CombedProtectedGraph`, `CombedProtectedInput`: exact finite lattice support and protected graph identities, ghost and actual midpoint positions; concrete builder is independently verified before original-name use. Budget charges both physical original-walk vertices and marked midpoints. `combed_outside_step_avoids_support` uses nearest-neighbor integrality for the entire exterior bond. |
| percolation.tex:271–273, apply precise local combing, remove closure and compress protected midpoints back to the actual simple path P★ | `combedDiskData_from_protected_application` calls the supplied `hcombing`; recovery demands the same free endpoint, exact symmetric-difference support, no new defects and whole-point-set trimmed trace, not merely existence of some path. |
| percolation.tex:274–277, select a strict central open circle and show at most two **genuine** crossings, not just at most two components | `actual_combed_central_circle` takes row b+2. Native graph circle and physical endpoint circle have the same Jordan disk and boundary. `PhysicalBand.native_row_contact` obtains each complete connected rail contact and opposite-side neighboring vertices. `combed_row_local_bonds` transports each full actual nearest-neighbor bond by its midpoint, including the neighboring bonds, all inside the strict trimmed annulus. The resulting injective consecutive indices can run either direction, but cannot flip direction; consequently the contacts are complete, pairwise disjoint actual SAW intervals with opposite-side neighbors. |
| percolation.tex:279–288, same infinite root and open reconnection, e removed and support/length controlled | This is on the other side of the application interface: `singleEdge_from_combedDiskData` consumes the same `CombedDiskData`; does not count as physical combing closure by itself. |

Acceptance order: first compile `combedDiskData_from_protected_application`
with the precisely typed choice, graph, and central-circle obligations against
the original binder list and result; then `combed_disk_application_acceptance`
with the narrowed native-crossing obligation; then
`combed_disk_application_of_protected` after real central crossing; only after
the protected finite graph and lifted geometry independently close, replace the
original placeholder and inspect recursive `#print axioms` on the original
theorem name.
