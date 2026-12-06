import RepairDryWellGridCoherence

namespace Q23.Repair

open Set
variable {G : FiniteMultigraph} {D : LocalDiskEmbedding G} {T : Set G.Vertex} {w : ℕ}

/-- Both subdivisions and their physical witness independence. -/
theorem DryWell.two_side_grids (W : DryWell D T w) (i j k : Fin W.legCount)
    (hij : (W.level j).val = (W.level i).val + 1)
    (hjk : (W.level k).val = (W.level j).val + 1)
    (hsubj : W.ordinarySide j ⊂ W.ordinarySide i)
    (hsubk : W.ordinarySide k ⊂ W.ordinarySide j)
    (hroom : (W.level i).val + 7 < w) :
    Nonempty (DryWellTwoSideGrids W i j k) := by
  exact W.two_side_grids_closed i j k hij hjk hsubj hsubk hroom

theorem DryWell.grid_yields_two_lateral_legs (hgrid : GridReroutingStatement)
    (W : DryWell D T w) (i j k : Fin W.legCount)
    (hij : (W.level j).val = (W.level i).val + 1)
    (hjk : (W.level k).val = (W.level j).val + 1)
    (hsubj : W.ordinarySide j ⊂ W.ordinarySide i)
    (hsubk : W.ordinarySide k ⊂ W.ordinarySide j)
    (hroom : (W.level i).val + 7 < w) :
    DryWellLateralWitnesses W i k := by
  obtain ⟨F⟩ := W.two_side_grids i j k hij hjk hsubj hsubk hroom
  obtain ⟨v,hv,hvc⟩ := F.left.extra_vertex_exists hgrid
  obtain ⟨v',hv',hvc'⟩ := F.right.extra_vertex_exists hgrid
  obtain ⟨u,hu,huq,huS,huK⟩ := F.left.lateral_of_extra hij hjk hsubk v hv hvc
  obtain ⟨u',hu',huq',huS',huK'⟩ := F.right.lateral_of_extra hij hjk hsubk v' hv' hvc'
  exact ⟨u,u',huq,huq',huS.le,huS'.le,huK,huK',F.independent v hv v' hv' hvc hvc' u u' hu hu'⟩

#print axioms DryWell.two_side_grids
#print axioms DryWell.grid_yields_two_lateral_legs

end Q23.Repair
