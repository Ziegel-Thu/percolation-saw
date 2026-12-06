import RepairCombedProtectedGraphCore

open Set
namespace Q23.Repair
namespace ProtectedBuild
noncomputable section
set_option linter.unusedSimpArgs false

variable {ω : Environment} {A : ℝ} {n : ℕ} {v : Vertex} {P : RepairWalk v} {e : Edge}
local notation "K" => G ω A n P e

def Vdecode (x : (K).Vertex) : VL A n P e := vFin.symm x
def Edecode (f : (K).Edge) : EL ω A n P e := eFin.symm f
@[simp] theorem Vdecode_gV (x : VL A n P e) : Vdecode (ω := ω) (gV x) = x := vFin.symm_apply_apply _
@[simp] theorem Edecode_gE (f : EL ω A n P e) : Edecode (gE f) = f := eFin.symm_apply_apply _

@[simp] theorem gV_eq (x y : VL A n P e) :
    gV (ω := ω) x = gV (ω := ω) y ↔ x = y := vFin.injective.eq_iff
@[simp] theorem gE_eq (x y : EL ω A n P e) :
    gE x = gE y ↔ x = y := eFin.injective.eq_iff

theorem vcases (x : (K).Vertex) : ∃ y : VL A n P e, x = gV y :=
  ⟨Vdecode x,(vFin.apply_symm_apply x).symm⟩
theorem ecases (f : (K).Edge) : ∃ g : EL ω A n P e, f = gE g :=
  ⟨Edecode f,(eFin.apply_symm_apply f).symm⟩

def orig : Set (K).Vertex := {x | ∃ w : phys A n P e, x = gV (.inl w)}
def noCost : Set (K).Edge := {f | (∃ k : ExteriorWalkStep A n P e, f = gE (mE k false)) ∨ f = gE (zE false)}

@[simp] theorem orig_plain (w : phys A n P e) : gV (ω := ω) (.inl w) ∈ orig := ⟨w,rfl⟩
@[simp] theorem orig_mid (k : ExteriorWalkStep A n P e) : gV (ω := ω) (mV k) ∉ orig := by
  rintro ⟨w,hw⟩
  exact Sum.inr_ne_inl (vFin.injective hw)
@[simp] theorem orig_ghost : gV (ω := ω) (A := A) (n := n) (P := P) (e := e) zV ∉ orig := by
  rintro ⟨w,hw⟩
  exact Sum.inr_ne_inl (vFin.injective hw)
@[simp] theorem orig_pV (i : Fin (P.1+1)) : gV (ω := ω) (A := A) (n := n) (e := e) (pV i) ∈ orig :=
  orig_plain _

def ownerL : VL A n P e → VL A n P e
  | .inl x => .inl x
  | .inr (.inl k) => pV k.val.castSucc
  | .inr (.inr _) => pV (Fin.last P.1)

def halfL (x : VL A n P e) (b : Bool) : EL ω A n P e :=
  match x with
  | .inl _ => zE b
  | .inr (.inl k) => mE k b
  | .inr (.inr _) => zE b

def plainE : Set (K).Edge := {f | ∃ j : ordinary ω A n P e, f = gE (pE j)}

theorem plain_sym (f : (K).Edge) :
    f ∈ (plainE : Set (K).Edge) ↔ (K).src f ∈ orig ∧ (K).dst f ∈ orig := by
  obtain ⟨y,rfl⟩ := ecases f
  rcases y with f|⟨⟨k,b⟩|b⟩
  · simp only [src_gE,dst_gE]
    exact ⟨fun _ => ⟨orig_plain _,orig_plain _⟩,fun _ => ⟨f,rfl⟩⟩
  · cases b
    · exact ⟨fun ⟨j,H⟩ => (Sum.inr_ne_inl (eFin.injective H)).elim,
        fun H => (orig_mid k ((show (K).dst (gE (mE k false)) = gV (mV k) from dst_gE _) ▸ H.2)).elim⟩
    · exact ⟨fun ⟨j,H⟩ => (Sum.inr_ne_inl (eFin.injective H)).elim,
        fun H => (orig_mid k ((show (K).src (gE (mE k true)) = gV (mV k) from src_gE _) ▸ H.1)).elim⟩
  · cases b
    · exact ⟨fun ⟨j,H⟩ => (Sum.inr_ne_inl (eFin.injective H)).elim,
        fun H => (orig_ghost ((show (K).dst (gE (zE false)) = gV zV from dst_gE _) ▸ H.2)).elim⟩
    · exact ⟨fun ⟨j,H⟩ => (Sum.inr_ne_inl (eFin.injective H)).elim,
        fun H => (orig_ghost ((show (K).src (gE (zE true)) = gV zV from src_gE _) ▸ H.1)).elim⟩

theorem plain_inc {f : (K).Edge} {x : (K).Vertex} (h : f ∈ (plainE : Set (K).Edge))
    (hx : (K).IncidentAt f x) : x ∈ orig := by
  have H := (plain_sym f).mp h
  rcases hx with h|h
  · exact h ▸ H.1
  · exact h ▸ H.2

theorem mid_inc (k : ExteriorWalkStep A n P e) (f : (K).Edge)
    (h : (K).IncidentAt f (gV (mV k))) : f = gE (mE k false) ∨ f = gE (mE k true) := by
  obtain ⟨y,rfl⟩ := ecases f
  have H := h
  unfold FiniteMultigraph.IncidentAt at h
  rw [src_gE,dst_gE] at h
  rcases y with w|⟨⟨j,b⟩|b⟩
  · exact (orig_mid k (plain_inc ⟨w,rfl⟩ H)).elim
  · cases b
    · rcases h with h | h
      · exact (Sum.inl_ne_inr (vFin.injective h)).elim
      · have hh : mV j = mV k := vFin.injective h
        have hj : j = k := Sum.inl.inj (Sum.inr.inj hh)
        subst j
        exact Or.inl rfl
    · rcases h with h | h
      · have hh : mV j = mV k := vFin.injective h
        have hj : j = k := Sum.inl.inj (Sum.inr.inj hh)
        subst j
        exact Or.inr rfl
      · exact (Sum.inl_ne_inr (vFin.injective h)).elim
  · cases b
    · rcases h with h | h
      · exact (Sum.inl_ne_inr (vFin.injective h)).elim
      · exact (Sum.inr_ne_inl (Sum.inr.inj (vFin.injective h))).elim
    · rcases h with h | h
      · exact (Sum.inr_ne_inl (Sum.inr.inj (vFin.injective h))).elim
      · exact (Sum.inl_ne_inr (vFin.injective h)).elim

theorem ghost_inc (f : (K).Edge)
    (h : (K).IncidentAt f (gV zV)) : f = gE (zE false) ∨ f = gE (zE true) := by
  obtain ⟨y,rfl⟩ := ecases f
  have H := h
  unfold FiniteMultigraph.IncidentAt at h
  rw [src_gE,dst_gE] at h
  rcases y with w|⟨⟨j,b⟩|b⟩
  · exact (orig_ghost (plain_inc ⟨w,rfl⟩ H)).elim
  · cases b
    · rcases h with h | h
      · exact (Sum.inl_ne_inr (vFin.injective h)).elim
      · exact (Sum.inl_ne_inr (Sum.inr.inj (vFin.injective h))).elim
    · rcases h with h | h
      · exact (Sum.inl_ne_inr (Sum.inr.inj (vFin.injective h))).elim
      · exact (Sum.inl_ne_inr (vFin.injective h)).elim
  · cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem notMem_noCost_mid (k : ExteriorWalkStep A n P e) :
    (gE (ω := ω) (mE k true)) ∉ noCost := by
  simp [noCost,mE,zE,Set.mem_setOf_eq]
private theorem notMem_noCost_ghost :
    (gE (ω := ω) (A := A) (n := n) (P := P) (e := e) (zE true)) ∉ noCost := by
  simp [noCost,mE,zE,Set.mem_setOf_eq]

def enc (hpos : 0 < P.1) : ProtectedCycleEncoding K v (P.2.vertices (Fin.last P.1)) := by
  refine {
    point := fun x => pointL (Vdecode x)
    physical := orig
    point_inj := ?_
    owner := fun x => gV (ownerL (Vdecode x))
    owner_physical := ?_
    owner_point := ?_
    zero := noCost
    zero_point := ?_
    half := fun x _ => gE (halfL (Vdecode x) false)
    paid := fun x _ => gE (halfL (Vdecode x) true)
    half_zero := ?_
    paid_nonzero := ?_
    half_incidence := ?_
    paid_incident := ?_
    degree_two := ?_
    ghost := gV zV
    ghost_not_physical := orig_ghost
    closure_start := gV (pV 0)
    closure_start_physical := orig_pV _
    closure_start_point := by simpa [pV,pointL] using P.2.start
    closure_finish_point := by simp [zV,pointL]
    closure_incidence := ?_
    endpoints_ne := ?_
    label := fun f => labelL (Edecode f)
    label_some_iff := ?_
    label_endpoints := ?_ }
  · intro a ha b hb he
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    simp only [Vdecode_gV,pointL] at he
    exact congrArg gV (congrArg Sum.inl (Subtype.ext he))
  · intro x
    obtain ⟨y,rfl⟩ := vcases x
    rcases y with w|⟨k|z⟩ <;>
      simp [ownerL]
  · intro x
    obtain ⟨y,rfl⟩ := vcases x
    rcases y with w|⟨k|z⟩ <;>
      simp [ownerL,pointL,pV]
  · rintro f (⟨k,rfl⟩|rfl)
    · simp [mE,sL,dL,pV,mV,pointL]
    · simp [zE,sL,dL,pV,zV,pointL]
  · intro x hx
    obtain ⟨y,rfl⟩ := vcases x
    rcases y with w|⟨k|z⟩
    · exact (hx (orig_plain w)).elim
    · simpa only [Vdecode_gV,halfL] using (show gE (mE k false) ∈ (noCost : Set (K).Edge) from Or.inl ⟨k,rfl⟩)
    · simpa only [Vdecode_gV,halfL] using (show gE (zE false) ∈ (noCost : Set (K).Edge) from Or.inr rfl)
  · intro x hx
    obtain ⟨y,rfl⟩ := vcases x
    rcases y with w|⟨k|z⟩
    · exact (hx (orig_plain w)).elim
    · simpa only [Vdecode_gV,halfL] using notMem_noCost_mid (ω := ω) k
    · simpa only [Vdecode_gV,halfL] using (notMem_noCost_ghost (ω := ω) (A := A) (n := n) (P := P) (e := e))
  · intro x hx
    obtain ⟨y,rfl⟩ := vcases x
    rcases y with w|⟨k|z⟩
    · exact (hx (orig_plain w)).elim
    · simp [FiniteMultigraph.Incident,halfL,mE,ownerL,sL,dL,mV]
    · cases z
      simp [FiniteMultigraph.Incident,halfL,zE,ownerL,sL,dL,zV]
  · intro x hx
    obtain ⟨y,rfl⟩ := vcases x
    rcases y with w|⟨k|z⟩
    · exact (hx (orig_plain w)).elim
    · simp [FiniteMultigraph.IncidentAt,halfL,mE,sL,mV]
    · cases z
      simp [FiniteMultigraph.IncidentAt,halfL,zE,sL,zV]
  · intro x hx f hf
    obtain ⟨y,rfl⟩ := vcases x
    rcases y with w|⟨k|z⟩
    · exact (hx (orig_plain w)).elim
    · simpa only [Vdecode_gV,halfL] using mid_inc k f hf
    · cases z
      simpa only [Vdecode_gV,halfL] using ghost_inc f hf
  · simp [FiniteMultigraph.Incident,halfL,zE,sL,dL,zV]
  · intro he
    have H := congrArg Fin.val (P.2.injective (P.2.start.trans he))
    change 0 = P.1 at H
    omega
  · intro f
    obtain ⟨y,rfl⟩ := ecases f
    rcases y with w|⟨⟨k,b⟩|b⟩
    · simp [labelL,noCost,halfL,pE,mE,zE,zV,Set.mem_setOf_eq]
    · cases b <;> simp [labelL,noCost,halfL,mE,zE,zV,Set.mem_setOf_eq] <;> exact ⟨k.val,k.property,rfl⟩
    · cases b <;> simp [labelL,noCost,halfL,mE,zE,zV,Set.mem_setOf_eq]
  · intro f j hf
    obtain ⟨y,rfl⟩ := ecases f
    simpa only [Edecode_gE,src_gE,dst_gE,Vdecode_gV] using
      (labelL_endpoint (show labelL y = some j by simpa only [Edecode_gE] using hf))

end
end ProtectedBuild
end Q23.Repair

#print axioms Q23.Repair.ProtectedBuild.enc
