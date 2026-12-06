# Q23 finite frame contraction: scope and fidelity
Target: `Q23.Repair.CombingSwitch.contract_frame` with the original type
`(F : Frame R b hroom S selected) → (T : Set G.Vertex) →
TerminalCycle G T S → Disjoint T F.vertices → Nonempty (ContractedFrame F T)`.
The original fields of `ContractedFrame` have not changed; the definition moved to
`RepairCombingFrameContractSpec.lean` to make the split noncircular.

Correspondence to manuscript `manuscript-tex/annular.tex` 343–353:
- Original frame, chosen consecutive used rails, current central-band row indices,
  and cleared horizontal paths: hypotheses in the existing `Frame`; not inferred
  from their finite quotient and not proved here.
- Line 347, whole circle–rail contact contraction: actual contact paths are distinct
  fibers; all nonsingleton contracted fibers are actual original contacts, with
  their original path orientation in the expansion model. Zero-length contacts
  are included. The old source's exact paid edges retain their existing cyclic
  order; the quotient does not synthesize or merge edge identities.
- Line 348, three vertical lines: exact source/grid intersection on both vertices
  and edges, rather than containment; each of the 17 grid segments has its exact
  physical edge and vertex route support.
- Line 349, unchanged exterior: the quotient identifies physical exterior edges
  and their physical endpoints, including endpoints shared with the frame. This
  assertion describes the input, not the later switched/lifted output.
- Terminal conditions: original terminals become distinct singleton fibers and
  are disjoint from the grid. No generic theorem about arbitrary graph drawings
  or geometric consequences was assumed.
- Filtering original loop edges is harmless: none belongs to a simple original
  source cycle, any simple contact, or any simple frame segment. Parallel edges
  remain distinct; quotient loops outside the selected paths may still occur.
- A switched/lifted cycle, the proof of the frame hypotheses from topology,
  and the complete manuscript theorem are separate work.

Composition-first: `contract_frame_of_stages` was compiled with all four contracts
as explicit hypotheses before filling any of their proofs; its recursive audit
reported only `propext, Classical.choice, Quot.sound`. The independent acceptance
file repeats the old public signature and audits the actual public theorem; a
checkpoint containing an unfinished public theorem is not a finished result.

The grid is represented as a subdivision (eight horizontal and nine vertical
simple paths). Extra degree-two vertices along those paths are not removed from
the physical support and cannot alter the grid's incidence.
