import RepairDryWellPreparationCollapseActual
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget

open Set
namespace Q23.Repair

private theorem connected_preimage_of_closed_monotone {f : Plane → Plane}
    (hc : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f)
    (hconn : ∀ y, IsConnected (f ⁻¹' ({y} : Set Plane)))
    {B : Set Plane} (hB : IsConnected B) : IsConnected (f ⁻¹' B) := by
  let g := B.restrictPreimage f
  have hgcont : Continuous g := hc.restrictPreimage
  have hgcl : IsClosedMap g := hcl.restrictPreimage B
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hs y.val
    exact ⟨⟨x,show f x ∈ B from hx.symm ▸ y.property⟩,Subtype.ext hx⟩
  have hfib (y : B) : IsConnected (g ⁻¹' ({y} : Set B)) := by
    let A := f ⁻¹' ({y.val} : Set Plane)
    let k (x : A) : f ⁻¹' B := ⟨x.val,show f x.val ∈ B from (mem_singleton_iff.mp x.property).symm ▸ y.property⟩
    have hk : Continuous k := continuous_subtype_val.subtype_mk _
    haveI : ConnectedSpace A := isConnected_iff_connectedSpace.mp (hconn y.val)
    have he : k '' (univ : Set A) = g ⁻¹' ({y} : Set B) := by
      ext x
      constructor
      · rintro ⟨z,_,rfl⟩
        exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp z.property))
      · intro hx
        have hx' : f x.val = y.val := congrArg Subtype.val (mem_singleton_iff.mp hx)
        exact ⟨⟨x.val,mem_singleton_iff.mpr hx'⟩,mem_univ _,Subtype.ext rfl⟩
    rw [← he]
    exact isConnected_univ.image k hk.continuousOn
  haveI : ConnectedSpace B := isConnected_iff_connectedSpace.mp hB
  have hh := (hgcl.isQuotientMap hgcont hgs).isCoinducing.isConnected_preimage_of_isClosed
    hfib (isClosed_univ : IsClosed (univ : Set B)) isConnected_univ
  rw [preimage_univ] at hh
  have hImage := hh.image (Subtype.val : f ⁻¹' B → Plane) continuous_subtype_val.continuousOn
  rwa [image_univ,Subtype.range_coe_subtype,setOf_mem_eq] at hImage

private theorem image_componentIn_of_closed_monotone {f : Plane → Plane}
    (hc : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f)
    (hconn : ∀ y, IsConnected (f ⁻¹' ({y} : Set Plane)))
    {B : Set Plane} {x : Plane} (hx : f x ∈ B) :
    f '' connectedComponentIn (f ⁻¹' B) x = connectedComponentIn B (f x) := by
  let V := connectedComponentIn B (f x)
  let W := connectedComponentIn (f ⁻¹' B) x
  have hxV : f x ∈ V := mem_connectedComponentIn hx
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hV : V ⊆ B := connectedComponentIn_subset _ _
  have hi : f '' W ⊆ B := by
    rintro z ⟨y,hy,rfl⟩
    exact (show y ∈ f ⁻¹' B from connectedComponentIn_subset _ _ hy)
  have hI : f '' W ⊆ V :=
    (isPreconnected_connectedComponentIn.image f hc.continuousOn).subset_connectedComponentIn
      ⟨x,hxW,rfl⟩ hi
  have hConn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx
  have hW : f ⁻¹' V ⊆ W :=
    (connected_preimage_of_closed_monotone hc hcl hs hconn hConn).isPreconnected.subset_connectedComponentIn
      hxV (preimage_mono hV)
  change f '' W = V
  apply Subset.antisymm hI
  intro y hy
  obtain ⟨z,rfl⟩ := hs y
  exact ⟨z,hW hy,rfl⟩

/-- The whole actual ordinary side is preserved in both directions by any
proper monotone collapse of a saturated disk/obstacle/inner-domain triple.
Components are taken in the literal closed ambient disk minus the leg. -/
theorem image_awaySide_of_closed_monotone {f : Plane → Plane}
    (hc : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f)
    (hconn : ∀ y, IsConnected (f ⁻¹' ({y} : Set Plane)))
    {A P I : Set Plane} (hA : f ⁻¹' (f '' A) = A) (hP : f ⁻¹' (f '' P) = P)
    (hI : f ⁻¹' (f '' I) = I) :
    f '' awaySide A P I = awaySide (f '' A) (f '' P) (f '' I) := by
  let B := (f '' A) \ (f '' P)
  have hPre : f ⁻¹' B = A \ P := by
    unfold B
    rw [preimage_sdiff,hA,hP]
  have hComp (x : Plane) (hx : x ∈ A \ P) :
      f '' connectedComponentIn (A \ P) x = connectedComponentIn B (f x) := by
    have hx' : f x ∈ B := show x ∈ f ⁻¹' B from hPre.symm ▸ hx
    have h := image_componentIn_of_closed_monotone hc hcl hs hconn hx'
    rwa [hPre] at h
  have hDis (x : Plane) (hx : x ∈ A \ P) :
      Disjoint (connectedComponentIn (A \ P) x) I ↔
        Disjoint (connectedComponentIn B (f x)) (f '' I) := by
    rw [← hComp x hx]
    constructor
    · intro hd
      apply disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩ hzi
      exact disjoint_left.mp hd hz (hI ▸ hzi)
    · intro hd
      apply disjoint_left.mpr
      intro y hy hI
      exact disjoint_left.mp hd ⟨y,hy,rfl⟩ ⟨y,hI,rfl⟩
  have hClosure (V : Set Plane) : f '' closure V = closure (f '' V) :=
    Subset.antisymm (image_closure_subset_closure_image hc)
      (closure_minimal (image_mono subset_closure) (hcl _ isClosed_closure))
  apply Subset.antisymm
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    obtain ⟨hx,hz⟩ := mem_iUnion.mp hx
    obtain ⟨hd,hz⟩ := mem_iUnion.mp hz
    have hx' : f x ∈ B := show x ∈ f ⁻¹' B from hPre.symm ▸ hx
    have hfz : f z ∈ closure (connectedComponentIn B (f x)) := by
      rw [← hComp x hx,← hClosure]
      exact ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨f x,mem_iUnion.mpr ⟨hx',mem_iUnion.mpr ⟨(hDis x hx).mp hd,hfz⟩⟩⟩
  · intro y hy
    obtain ⟨a,ha⟩ := mem_iUnion.mp hy
    obtain ⟨ha,hy⟩ := mem_iUnion.mp ha
    obtain ⟨hd,hy⟩ := mem_iUnion.mp hy
    obtain ⟨x,rfl⟩ := hs a
    have hxa : x ∈ A \ P := hPre ▸ (show x ∈ f ⁻¹' B from ha)
    have hdx := (hDis x hxa).mpr hd
    rw [← hComp x hxa,← hClosure] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨z,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxa,mem_iUnion.mpr ⟨hdx,hz⟩⟩⟩,rfl⟩

#print axioms image_awaySide_of_closed_monotone
end Q23.Repair
