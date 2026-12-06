import Q23Imports

/-! The square-lattice, bond-percolation and finite self-avoiding-walk model
used in Q23. The environment is sampled on unoriented lattice edges. -/

open MeasureTheory

namespace Q23

/-- The vertices of the square lattice. -/
abbrev Vertex := ℤ × ℤ

/-- Nearest neighbours in the square lattice, in ℓ¹ distance. -/
def latticeAdj (x y : Vertex) : Prop :=
  Int.natAbs (x.1 - y.1) + Int.natAbs (x.2 - y.2) = 1

/-- A genuine unoriented nearest-neighbour edge. -/
def Edge := { e : Sym2 Vertex // ∃ x y, latticeAdj x y ∧ e = s(x, y) }

/-- Classical equality on undirected edges, for finite-set operations. -/
noncomputable instance edgeDecidableEq : DecidableEq Edge := Classical.decEq Edge

/-- The unoriented edge between two adjacent vertices. -/
def edgeOfAdjacent (x y : Vertex) (h : latticeAdj x y) : Edge :=
  ⟨s(x, y), x, y, h, rfl⟩

/-- An edge configuration; `true` means open. -/
abbrev Environment := Edge → Bool

/-- An n-step rooted lattice SAW, with all vertices and steps explicit. -/
structure SAW (v : Vertex) (n : ℕ) where
  vertices : Fin (n + 1) → Vertex
  start : vertices 0 = v
  adjacent : ∀ i : Fin n, latticeAdj (vertices i.castSucc) (vertices i.succ)
  injective : Function.Injective vertices

/-- For fixed root and length there are only finitely many lattice SAWs. -/
theorem finiteSAW (v : Vertex) (n : ℕ) : Finite (SAW v n) := by
  classical
  -- Each step changes either coordinate by at most one.
  have hbounds (γ : SAW v n) (i : Fin (n + 1)) :
      v.1 - (i.val : ℤ) ≤ (γ.vertices i).1 ∧
      (γ.vertices i).1 ≤ v.1 + (i.val : ℤ) ∧
      v.2 - (i.val : ℤ) ≤ (γ.vertices i).2 ∧
      (γ.vertices i).2 ≤ v.2 + (i.val : ℤ) := by
    induction i using Fin.induction with
    | zero => simp [γ.start]
    | succ i ih =>
      have ha := γ.adjacent i
      unfold latticeAdj at ha
      have hn₁ : Int.natAbs ((γ.vertices i.castSucc).1 - (γ.vertices i.succ).1) ≤ 1 := by omega
      have hn₂ : Int.natAbs ((γ.vertices i.castSucc).2 - (γ.vertices i.succ).2) ≤ 1 := by omega
      have h₁ : |(γ.vertices i.castSucc).1 - (γ.vertices i.succ).1| ≤ (1 : ℤ) := by
        have h : (Int.natAbs ((γ.vertices i.castSucc).1 - (γ.vertices i.succ).1) : ℤ) ≤ 1 := by
          exact_mod_cast hn₁
        simpa only [Int.natCast_natAbs] using h
      have h₂ : |(γ.vertices i.castSucc).2 - (γ.vertices i.succ).2| ≤ (1 : ℤ) := by
        have h : (Int.natAbs ((γ.vertices i.castSucc).2 - (γ.vertices i.succ).2) : ℤ) ≤ 1 := by
          exact_mod_cast hn₂
        simpa only [Int.natCast_natAbs] using h
      have h₁' := abs_le.mp h₁
      have h₂' := abs_le.mp h₂
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      omega
  -- All vertices lie in one finite box, hence vertex lists form a finite type.
  let B : Set Vertex :=
    (Set.Icc (v.1 - (n : ℤ)) (v.1 + (n : ℤ))).prod
      (Set.Icc (v.2 - (n : ℤ)) (v.2 + (n : ℤ)))
  have hB : B.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  letI : Finite B := hB
  have hmem (γ : SAW v n) (i : Fin (n + 1)) : γ.vertices i ∈ B := by
    have hi : (i.val : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have hb := hbounds γ i
    change (v.1 - (n : ℤ) ≤ (γ.vertices i).1 ∧ (γ.vertices i).1 ≤ v.1 + (n : ℤ)) ∧
      (v.2 - (n : ℤ) ≤ (γ.vertices i).2 ∧ (γ.vertices i).2 ≤ v.2 + (n : ℤ))
    omega
  let f : SAW v n → (Fin (n + 1) → B) := fun γ i => ⟨γ.vertices i, hmem γ i⟩
  apply Finite.of_injective f
  intro γ δ h
  have hv : γ.vertices = δ.vertices := by
    funext i
    exact congrArg Subtype.val (congrFun h i)
  cases γ with
  | mk γv γs γa γi =>
    cases δ with
    | mk δv δs δa δi =>
      dsimp at hv
      cases hv
      rfl

noncomputable instance (v : Vertex) (n : ℕ) : Fintype (SAW v n) :=
  @Fintype.ofFinite (SAW v n) (finiteSAW v n)

/-- The actual finite set of unoriented edges traversed by a walk. -/
noncomputable def walkEdges {v : Vertex} {n : ℕ} (γ : SAW v n) : Finset Edge :=
  Finset.univ.image fun i : Fin n =>
    edgeOfAdjacent (γ.vertices i.castSucc) (γ.vertices i.succ) (γ.adjacent i)

/-- Every edge used by the walk is open. -/
def isOpenWalk (ω : Environment) {v : Vertex} {n : ℕ} (γ : SAW v n) : Prop :=
  ∀ e ∈ walkEdges γ, ω e = true

/-- The set of closed edges used by the walk. -/
noncomputable def defectEdges (ω : Environment) {v : Vertex} {n : ℕ} (γ : SAW v n) : Finset Edge :=
  (walkEdges γ).filter fun e => ω e = false

/-- Number of n-step open SAWs from v in the fixed environment. -/
noncomputable def sigma (ω : Environment) (v : Vertex) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun γ : SAW v n => isOpenWalk ω γ).card

/-- Number of n-step SAWs from v with exactly k closed edges. -/
noncomputable def defectCount (ω : Environment) (v : Vertex) (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun γ : SAW v n => (defectEdges ω γ).card = k).card

/-- A deterministic straight SAW on the full lattice (not necessarily open). -/
def straightSAW (v : Vertex) (n : ℕ) : SAW v n where
  vertices i := (v.1 + (i.val : ℤ), v.2)
  start := by simp
  adjacent := by
    intro i
    simp [latticeAdj, Fin.val_succ, Fin.val_castSucc, Nat.cast_add]
  injective := by
    intro a b h
    apply Fin.ext
    have h' := congrArg Prod.fst h
    dsimp at h'
    omega

/-- An actual prefix of a longer SAW; no extendability assumption is made. -/
def sawPrefix {v : Vertex} {m N : ℕ} (γ : SAW v m) (hNm : N ≤ m) : SAW v N where
  vertices := fun i => γ.vertices (Fin.castLE (Nat.add_le_add_right hNm 1) i)
  start := by simpa using γ.start
  adjacent := by
    intro i
    exact γ.adjacent (Fin.castLE hNm i)
  injective := by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun x : Fin (m + 1) => x.val) (γ.injective h)
    simpa only [Fin.val_castLE] using hh

/-- Prefixes of open walks are open; there is no assertion in the reverse direction. -/
theorem sawPrefix_open {v : Vertex} {m N : ℕ} (ω : Environment)
    (γ : SAW v m) (hNm : N ≤ m) (hγ : isOpenWalk ω γ) :
    isOpenWalk ω (sawPrefix γ hNm) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  apply hγ
  apply Finset.mem_image.mpr
  refine ⟨Fin.castLE hNm i, Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  rfl

/-- The ℓ∞ closed lattice box of real radius R around x. -/
def box (x : Vertex) (R : ℝ) : Set Vertex :=
  {y | |(y.1 : ℝ) - (x.1 : ℝ)| ≤ R ∧ |(y.2 : ℝ) - (x.2 : ℝ)| ≤ R}

/-- Edges whose two endpoints both lie in B. -/
def innerEdges (B : Set Vertex) : Set Edge :=
  {e | ∀ x ∈ e.val, x ∈ B}

/-- The lexicographically least endpoint of an edge. -/
def edgeAnchor (e : Edge) : Vertex :=
  Sym2.lift ⟨fun x y : Vertex => ofLex (min (toLex x) (toLex y)),
    fun x y => congrArg ofLex (min_comm (toLex x) (toLex y))⟩ e.val

/-- The open graph adjacency relation. -/
def openAdj (ω : Environment) (x y : Vertex) : Prop :=
  ∃ h : latticeAdj x y, ω (edgeOfAdjacent x y h) = true

/-- Vertices reachable from v by a finite sequence of open edges, including v. -/
def openCluster (ω : Environment) (v : Vertex) : Set Vertex :=
  {w | Relation.ReflTransGen (openAdj ω) v w}

/-- Membership in an infinite open connected component. -/
def inInfiniteCluster (ω : Environment) (v : Vertex) : Prop :=
  (openCluster ω v).Infinite

/-- Project an arbitrary real parameter to [0,1]; unchanged for valid parameters. -/
noncomputable def probabilityParameter (p : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one p

/-- The Bernoulli law of one unoriented edge, open with probability clamped p. -/
noncomputable def edgeMeasure (p : ℝ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (probabilityParameter p)

instance edgeMeasure_isProbabilityMeasure (p : ℝ) : IsProbabilityMeasure (edgeMeasure p) := by
  unfold edgeMeasure
  infer_instance

/-- Independent Bernoulli bond percolation, without conditioning on a cluster. -/
noncomputable def percolationMeasure (p : ℝ) : Measure Environment :=
  Measure.infinitePi (fun _ : Edge => edgeMeasure p)

instance percolationMeasure_isProbabilityMeasure (p : ℝ) :
    IsProbabilityMeasure (percolationMeasure p) := by
  unfold percolationMeasure
  infer_instance

/-- Clamping does not change any admissible Bernoulli parameter. -/
theorem probabilityParameter_coe {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (probabilityParameter p : ℝ) = p := by
  unfold probabilityParameter
  rw [Set.projIcc_of_mem zero_le_one hp]

/-- The one-edge law really assigns open probability p on [0,1]. -/
theorem edgeMeasure_open {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (edgeMeasure p).real {true} = p := by
  rw [edgeMeasure, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    (probabilityParameter p) (measurableSet_singleton true) (by simp) (by simp)]
  exact probabilityParameter_coe hp

/-- A coordinate of the actual product environment has the declared Bernoulli law. -/
theorem percolationMeasure_map_eval (p : ℝ) (e : Edge) :
    (percolationMeasure p).map (fun ω => ω e) = edgeMeasure p := by
  exact Measure.infinitePi_map_eval (fun _ : Edge => edgeMeasure p) e

/-- The actual edge coordinates form an independent family. -/
theorem percolationMeasure_iIndepFun (p : ℝ) :
    ProbabilityTheory.iIndepFun (fun e (ω : Environment) => ω e) (percolationMeasure p) := by
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : Edge => edgeMeasure p) (X := fun _ x => x) (fun _ => measurable_id)

/-- The Boltzmann partition sum over actual n-step lattice SAWs, (5.1). -/
noncomputable def softPartition (ω : Environment) (v : Vertex) (n : ℕ) (β : ℝ) : ℝ :=
  ∑ γ : SAW v n, Real.exp (-β * ((defectEdges ω γ).card : ℝ))

/-- The soft log-partition function. -/
noncomputable def softLog (ω : Environment) (v : Vertex) (n : ℕ) (β : ℝ) : ℝ :=
  Real.log (softPartition ω v n β)

/-- Expectation under unconditioned independent bond percolation. -/
noncomputable def meanSoftLog (p : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  ∫ ω : Environment, softLog ω (0, 0) n β ∂percolationMeasure p

/-- Lₙ = log(n+e), not log(n+2), as used in §5.4 and §6. -/
noncomputable def logScale (n : ℕ) : ℝ := Real.log ((n : ℝ) + Real.exp 1)

/-- The actual diagonal cooling schedule βₙ = Lₙ⁷. -/
noncomputable def coolingBeta (n : ℕ) : ℝ := (logScale n) ^ 7

/-- Kₙ = floor(n/Lₙ⁶), the low-defect cutoff. -/
noncomputable def hardDefectCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) / (logScale n) ^ 6⌋₊

/-- sₙ = ceil(C Kₙ Lₙ⁴), including the ceiling error. -/
noncomputable def hardWindowRadius (C : ℝ) (n : ℕ) : ℕ :=
  ⌈C * (hardDefectCutoff n : ℝ) * (logScale n) ^ 4⌉₊

/-- The full integer length window; natural subtraction is truncated. -/
noncomputable def hardLengthWindow (C : ℝ) (n : ℕ) : Finset ℕ :=
  Finset.Icc (n - hardWindowRadius C n) (n + hardWindowRadius C n)

/-- The forward-shifted centre N+ceil(N/log(N+e)), equation (6.11). -/
noncomputable def shiftedWindowCenter (N : ℕ) : ℕ :=
  N + ⌈(N : ℝ) / logScale N⌉₊

/-- Same-root outputs of arbitrary nonnegative length, including zero. -/
abbrev RepairWalk (v : Vertex) := Σ m : ℕ, SAW v m

/-- The support radius of Theorem 1.2 uses log(n+2)². -/
noncomputable def repairRadius (A : ℝ) (n : ℕ) : ℕ :=
  ⌈A * (Real.log ((n : ℝ) + 2)) ^ 2⌉₊

/-- Inner edges of boxes anchored at the given original defect edges. -/
def repairSupportAt (R : ℕ) (K : Finset Edge) : Set Edge :=
  {e | ∃ f ∈ K, e ∈ innerEdges (box (edgeAnchor f) (R : ℝ))}

noncomputable def repairSupport (A : ℝ) (n : ℕ) (K : Finset Edge) : Set Edge :=
  repairSupportAt (repairRadius A n) K

/-- Both removed and added edges are included in the edit set. -/
noncomputable def repairWalkDiff {v : Vertex} {n : ℕ}
    (γ : SAW v n) (η : RepairWalk v) : Finset Edge :=
  (walkEdges γ \ walkEdges η.2) ∪ (walkEdges η.2 \ walkEdges γ)

/-- The actual finite fiber at fixed original n, root v, defect count k, output η. -/
noncomputable def repairFiber (ω : Environment) (n : ℕ) (v : Vertex) (k : ℕ)
    (Φ : SAW v n → RepairWalk v) (η : RepairWalk v) : Finset (SAW v n) := by
  classical
  exact Finset.univ.filter fun γ => (defectEdges ω γ).card = k ∧ Φ γ = η

/-- The normalized hard log-count, total at n=0 by Lean's real conventions. -/
noncomputable def hardLogRate (ω : Environment) (v : Vertex) (n : ℕ) : ℝ :=
  Real.log (sigma ω v n : ℝ) / (n : ℝ)

/-- The real n-th-root expression, with the correct real exponent. -/
noncomputable def hardRootRate (ω : Environment) (v : Vertex) (n : ℕ) : ℝ :=
  (sigma ω v n : ℝ) ^ (1 / (n : ℝ))

end Q23

-- Kernel audit of every substantive foundational theorem and representative definitions.
#print axioms Q23.finiteSAW
#print axioms Q23.straightSAW
#print axioms Q23.sawPrefix
#print axioms Q23.sawPrefix_open
#print axioms Q23.edgeMeasure_isProbabilityMeasure
#print axioms Q23.percolationMeasure_isProbabilityMeasure
#print axioms Q23.percolationMeasure
#print axioms Q23.probabilityParameter_coe
#print axioms Q23.edgeMeasure_open
#print axioms Q23.percolationMeasure_map_eval
#print axioms Q23.percolationMeasure_iIndepFun
#print axioms Q23.sigma
#print axioms Q23.defectCount
#print axioms Q23.softPartition
#print axioms Q23.repairFiber

