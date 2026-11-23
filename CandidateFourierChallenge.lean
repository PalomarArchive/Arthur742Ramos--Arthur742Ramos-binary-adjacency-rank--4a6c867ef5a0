module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Ring

public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank

/-! Concrete statement definitions. This exact block is inlined into the
Mathlib-only Challenge modules so compiler-generated auxiliary declarations
are shared in the same order on both sides of protected comparison. -/

/-- Number of neighbors of `v` in the specified vertex set. -/
@[expose] noncomputable def degreeOn {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (v : Fin N) : ℕ := by
  classical
  exact (s.filter (G.Adj v)).card

/-- The induced subgraph on `s` has a common integer degree. -/
@[expose] def IsRegularOn {N : ℕ} (G : SimpleGraph (Fin N)) (s : Finset (Fin N)) : Prop :=
  ∃ k : ℕ, ∀ v ∈ s, degreeOn G s v = k

/-- Largest order of a regular induced subgraph, including independent sets and cliques. -/
@[expose] noncomputable def reg {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (IsRegularOn G)).sup Finset.card

/-- Rank of the actual zero-diagonal adjacency matrix over the binary field. -/
@[expose] noncomputable def binaryRank {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ :=
  (G.adjMatrix (ZMod 2)).rank

/-- Adjacency rank of the induced graph on a chosen vertex set, without relabeling. -/
@[expose] noncomputable def binaryRankOn {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) : ℕ :=
  ((G.adjMatrix (ZMod 2)).submatrix
    (fun v : {x // x ∈ s} => v.val) (fun v : {x // x ∈ s} => v.val)).rank

/-- Minimum rank over every binary diagonal completion, with off-diagonal entries fixed. -/
@[expose] noncomputable def minimumBinaryRank {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ :=
  sInf {r : ℕ | ∃ D : Fin N → ZMod 2,
    (G.adjMatrix (ZMod 2) + Matrix.diagonal D).rank = r}

/-- Number of directed off-diagonal errors; asymmetry of the model is allowed. -/
@[expose] noncomputable def offDiagonalErrors {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin N × Fin N =>
    p.1 ≠ p.2 ∧ A p.1 p.2 ≠ G.adjMatrix (ZMod 2) p.1 p.2).card

/-- Rank parameter with the manuscript's cutoff at one. -/
@[expose] noncomputable def rankFactor (N d : ℕ) : ℝ :=
  max 1 ((d : ℝ) / Real.log N)

/-- The uniform conclusion for a chosen rank invariant. The constants and threshold
are chosen before the graph and its order. -/
@[expose] def UniformBound (rank : {N : ℕ} → SimpleGraph (Fin N) → ℕ) (b c : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
    rankFactor N (rank G) ≤ c * (Real.log (Real.log N)) ^ (1 / 3 : ℝ) →
      (Real.log N) ^ (1 + b / rankFactor N (rank G)) < (reg G : ℝ)

/-- The bilinear form with the graph's actual binary adjacency matrix. -/
@[expose] noncomputable def adjacencyForm {N : ℕ} (G : SimpleGraph (Fin N)) :
    LinearMap.BilinForm (ZMod 2) (Fin N → ZMod 2) :=
  (G.adjMatrix (ZMod 2)).toBilin'

/-- The graph's adjacency form is symmetric. -/
theorem adjacencyForm_isSymm {N : ℕ} (G : SimpleGraph (Fin N)) :
    (adjacencyForm G).IsSymm := by
  exact (Matrix.isSymm_toBilin'_iff_isSymm).mpr (G.isSymm_adjMatrix)

/-- The binary label space is the radical quotient from §2. -/
abbrev LabelSpace {N : ℕ} (G : SimpleGraph (Fin N)) :=
  (Fin N → ZMod 2) ⧸ LinearMap.ker (adjacencyForm G)

/-- The alternating form induced on the radical quotient. -/
@[expose] noncomputable def labelForm {N : ℕ} (G : SimpleGraph (Fin N)) :
    LinearMap.BilinForm (ZMod 2) (LabelSpace G) :=
  LinearMap.IsRefl.liftQ₂ (adjacencyForm G) (LinearMap.ker (adjacencyForm G))
    (adjacencyForm_isSymm G).isRefl le_rfl

/-- A physical vertex is labeled by the class of its coordinate basis vector.
The map is not assumed injective. -/
@[expose] noncomputable def vertexLabel {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) : LabelSpace G := Submodule.Quotient.mk (Pi.single v 1)

/-- The radical quotient is a finite binary group, available for finite Fourier
sums. This does not identify or discard physical vertices with repeated labels. -/
noncomputable instance labelSpaceFintype {N : ℕ} (G : SimpleGraph (Fin N)) :
    Fintype (LabelSpace G) := Fintype.ofFinite _

/-- Actual affine dimension of the selected label values. Distinct vertices
with equal labels remain distinct in the finite vertex set. -/
@[expose] noncomputable def labelAffineDimension {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] (f : V → E) (X : Finset V) : ℕ :=
  Module.finrank (ZMod 2) (affineSpan (ZMod 2) (f '' (X : Set V))).direction

/-- Fourier coefficient of the uniform physical-vertex law. This average counts
each vertex once even when several vertices have the same label. -/
@[expose] noncomputable def binaryFourier {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (L : E →ₗ[ZMod 2] ZMod 2) : ℝ :=
  (∑ v ∈ X, if L (f v) = 0 then (1 : ℝ) else -1) / X.card

/-- Recenter labels in the direction of their own affine hull. Values outside
the selected physical set are irrelevant and are assigned zero. -/
@[expose] noncomputable def recenteredLabels {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (a : E)
    (ha : a ∈ affineSpan (ZMod 2) (f '' (X : Set V))) (v : V) :
    (affineSpan (ZMod 2) (f '' (X : Set V))).direction :=
  if hv : v ∈ X then
    ⟨f v - a, AffineSubspace.vsub_mem_direction
      (subset_affineSpan (ZMod 2) _ ⟨v, hv, rfl⟩) ha⟩
  else 0

/-- The bias thresholds lose a factor two after each squaring. This concrete
formula records the exponential-in-stage exponent, avoiding an implicit
recurrence whose quantitative dependence could be lost. -/
@[expose] noncomputable def dualityBiasThreshold (ε : ℝ) (i : ℕ) : ℝ :=
  2 * (ε / 2) ^ (2 ^ i)

/-- The stopping-stage energy parameter evaluated at the terminal threshold. -/
@[expose] noncomputable def dualityStoppingQ (η : ℝ) (n : ℕ) (K : ℝ) (t : ℕ) : ℝ :=
  ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K

/-- The corresponding BSG doubling parameter. -/
@[expose] noncomputable def dualityStoppingR (η : ℝ) (n : ℕ) (K : ℝ) (t : ℕ) : ℝ :=
  2 ^ (14 : ℕ) * dualityStoppingQ η n K t ^ (6 : ℕ)

/-- Relative row fraction, including the initial common-sign half, in the
finite small-spectrum estimate. -/
@[expose] noncomputable def dualityRowFraction (η : ℝ) (n : ℕ) (K : ℝ) (t : ℕ) : ℝ :=
  ((η / 2 * (1 / (128 * dualityStoppingQ η n K t * dualityStoppingR η n K t ^ (12 : ℕ)))) *
    ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t)) / 2

/-- Relative physical-column fraction in the finite small-spectrum estimate. -/
@[expose] noncomputable def dualityColumnFraction (η : ℝ) (n : ℕ) (K : ℝ) (t : ℕ) : ℝ :=
  (dualityBiasThreshold (η / 2) t ^ 2 /
    (4 * dualityStoppingR η n K t ^ (12 : ℕ))) / (2 ^ t : ℝ)

/-- A common upper bound for the negative logarithms of both relative
fractions. The geometric exponent is explicit. -/
@[expose] noncomputable def dualityLogLoss (η : ℝ) (n : ℕ) (K : ℝ) (t : ℕ) : ℝ :=
  200 * (((t : ℝ) + 1) * Real.log (n + 2) + (2 : ℝ) ^ t * Real.log (4 / η) + Real.log K)

/-- The integer stage used in the manuscript, written with natural logarithms
rather than a separate base-two logarithm. -/
@[expose] noncomputable def dualityStage (n : ℕ) (K : ℝ) : ℕ :=
  2 + ⌈(n : ℝ) * Real.log 2 / Real.log K⌉₊

/-- The absolute Fourier spectrum of the physical-vertex law. Enumeration of
the finite dual space does not identify physical vertices with equal labels. -/
@[expose] noncomputable def binarySpectrum {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (η : ℝ) : Finset (Module.Dual (ZMod 2) E) :=
  let : Finite (Module.Dual (ZMod 2) E) :=
    @Module.finite_of_finite (ZMod 2) (Module.Dual (ZMod 2) E) _ _ _ _
      (Subspace.instModuleDualFiniteDimensional (K := ZMod 2) (V := E))
  let : Fintype (Module.Dual (ZMod 2) E) := Fintype.ofFinite _
  Finset.univ.filter (fun L => η ≤ |binaryFourier f X L|)

/-- A named scalar commutation proof keeps the concrete trace definition
independent of file-local sharing of generated proof declarations. -/
theorem binaryScalarSmulCommClass : SMulCommClass (ZMod 2) (ZMod 2) (ZMod 2) := by
  constructor
  intro a b c
  change a * (b * c) = b * (a * c)
  exact mul_left_comm a b c

/-- Restriction of the adjacency linear functional to an affine-hull direction. -/
@[expose] noncomputable def traceLinearForm {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Submodule (ZMod 2) (LabelSpace G)) (y : Fin N) : U →ₗ[ZMod 2] ZMod 2 :=
  letI : SMulCommClass (ZMod 2) (ZMod 2) (ZMod 2) := binaryScalarSmulCommClass
  (labelForm G (vertexLabel G y)).comp U.subtype

/-- Constant term of the adjacency row after recentering at `a`. -/
@[expose] noncomputable def traceConstant {N : ℕ} (G : SimpleGraph (Fin N))
    (a : LabelSpace G) (y : Fin N) : ZMod 2 := labelForm G (vertexLabel G y) a

/-- The real-valued character of the binary additive group. -/
@[expose] def binarySign (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Number of ordered representations of a group element as a sum of two
members of a finite set. The diagonal pairs are included. -/
@[expose] noncomputable def sumRepresentationCount {E : Type*} [AddCommGroup E]
    (A : Finset E) (s : E) : ℕ :=
  ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 = s)).card

/-- Protection means that the row subspace meets the spectrum difference
set only at zero. In a binary module the difference and sum sets agree. -/
@[expose] def IsProtected {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) (S : Finset A) : Prop :=
  (D : Set A) ∩ ((S + S : Finset A) : Set A) = {0}

/-- Evaluation of the row forms in D at an ambient label. -/
@[expose] noncomputable def restrictedEvaluation {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (u : E) : Module.Dual (ZMod 2) D :=
  (Module.Dual.eval (ZMod 2) E u).comp D.subtype

/-- The physical trace cell with prescribed linear trace α. Repeated label
values remain separate physical positions in X. -/
@[expose] noncomputable def traceCell {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) (α : Module.Dual (ZMod 2) D) : Finset V :=
  X.filter (fun v => restrictedEvaluation D (f v) = α)

/-- Convolution of real weights with counting measure, without a factor
of the group cardinality. This is the normalization in Lemma 3. -/
@[expose] noncomputable def countingConvolution {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) (x : E) : ℝ := ∑ y : E, μ y * ν (x - y)

/-- Counting convolution powers, with the point mass at zero as power zero. -/
@[expose] noncomputable def countingConvolutionPower {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) : ℕ → E → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => countingConvolution (countingConvolutionPower μ n) μ

/-- The physical empirical law as a real mass function on the label space.
Equal labels retain their full physical multiplicity. -/
@[expose] noncomputable def physicalBinaryLaw {V E : Type*} (f : V → E) (X : Finset V)
    (x : E) : ℝ := ((X.filter (fun v => f v = x)).card : ℝ) / X.card

/-- Linear row variations with zero total label. -/
@[expose] noncomputable def sumZeroRowSpace {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E] : Submodule (ZMod 2) (I → E) :=
  (∑ i : I, (LinearMap.proj i : (I → E) →ₗ[ZMod 2] E)).ker

/-- Common row tests, which vanish on all zero-sum row variations. -/
@[expose] def diagonalRowTests {I E : Type*} [AddCommGroup E] [Module (ZMod 2) E] :
    Submodule (ZMod 2) (I → Module.Dual (ZMod 2) E) where
  carrier := {T | ∀ i j, T i = T j}
  zero_mem' := by intro i j; rfl
  add_mem' := by intro T U hT hU i j; simp only [Pi.add_apply, hT i j, hU i j]
  smul_mem' := by intro c T hT i j; simp only [Pi.smul_apply, hT i j]

/-- Restrict a family of row tests to the zero-sum variation space. -/
@[expose] noncomputable def rowTestMap {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] :
    (I → Module.Dual (ZMod 2) E) →ₗ[ZMod 2] Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) :=
  letI : SMulCommClass (ZMod 2) (ZMod 2) (ZMod 2) := binaryScalarSmulCommClass
  (sumZeroRowSpace (I := I) (E := E)).dualRestrict.comp
    (LinearMap.lsum (ZMod 2) (fun _ : I => E) (ZMod 2)).toLinearMap



/-- Internal construction data for the completed reserve. Every field is
an actual finite graph property used by physical installation or correction. -/
structure SourceReservePattern (r : ℝ) (t h M : ℕ) where
  Q : Type
  [fintypeQ : Fintype Q]
  [decidableEqQ : DecidableEq Q]
  R : Type
  [fintypeR : Fintype R]
  [decidableEqR : DecidableEq R]
  target : ℕ
  target_even : Even target
  selected_even : Even (h+t+Fintype.card R)
  H : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q)
  main_empty : ∀ p p', ¬H.Adj (.inl p) (.inl p')
  baseline : R → Q
  baseline_injective : Function.Injective baseline
  baseline_reserve_degree : ∀ a, (H.comap (Sum.map id baseline)).degree (.inr a)=target
  baseline_row_zero : ∀ q,
    (∑ a ∈ (Finset.univ.image (Sum.inl : (Fin t ⊕ Fin h) → (Fin t ⊕ Fin h) ⊕ Q)) ∪
        ((Finset.univ.image baseline).image Sum.inr), H.adjMatrix (ZMod 2) (.inr q) a)=0
  ordinary_calibration : ∀ o : Fin h,
    |(((h:ℝ)+t-1)/2+(H.comap (Sum.map id baseline)).degree (.inl (.inr o)))-(target:ℝ)| ≤ 3
  controller_mean : ℝ
  target_calibration : |(target:ℝ)-(((h:ℝ)+t-1)/2+controller_mean)| ≤ 1
  controller_calibration : ∀ c : Fin t,
    |((H.comap (Sum.map id baseline)).degree (.inl (.inl c)):ℝ)-controller_mean| ≤
      4*Real.log t+128*(M:ℝ)/t+1
  reserve_card_bound : (Fintype.card Q:ℝ) ≤ Real.exp ((85/100:ℝ)*Real.log r)
  selected_card_bound : (Fintype.card R:ℝ) ≤ Real.exp ((85/100:ℝ)*Real.log r)
  correction : ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
    ∃ s : R → Q, Function.Injective s ∧
      (∀ a, (H.comap (Sum.map id s)).degree (.inr a)=target) ∧
      (∀ o : Fin h, (H.comap (Sum.map id s)).degree (.inl (.inr o))=
        (H.comap (Sum.map id baseline)).degree (.inl (.inr o))) ∧
      ∀ c : Fin t, ((H.comap (Sum.map id s)).degree (.inl (.inl c)):ℤ)=
        ((H.comap (Sum.map id baseline)).degree (.inl (.inl c)):ℤ)+u c

attribute [instance] SourceReservePattern.fintypeQ SourceReservePattern.decidableEqQ
  SourceReservePattern.fintypeR SourceReservePattern.decidableEqR



noncomputable abbrev canonicalBankDirection {N : ℕ} (G : SimpleGraph (Fin N)) (X : Finset (Fin N)) :=
  (affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))).direction

noncomputable abbrev canonicalBankRaw {N : ℕ} (G : SimpleGraph (Fin N)) (X : Finset (Fin N))
    (a : LabelSpace G) (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))) :
    Fin N → canonicalBankDirection G X := recenteredLabels (vertexLabel G) X a ha

noncomputable abbrev canonicalReserveSpan {N : ℕ} (G : SimpleGraph (Fin N)) (X : Finset (Fin N))
    {Q : Type*} (v : Q → Fin N) := Submodule.span (ZMod 2)
      (Set.range (fun q => traceLinearForm G (canonicalBankDirection G X) (v q)))

/-- One canonical graph restriction and one bank partition retain all
spectral data while physically installing the completed reserve. -/
structure CanonicalReserveData {N : ℕ} (G : SimpleGraph (Fin N))
    {r : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M) (c₀ C₁ κ F : ℝ) where
  X : Finset (Fin N)
  X_nonempty : X.Nonempty
  X_large : Real.exp ((9/10:ℝ)*Real.log N) ≤ (X.card:ℝ)
  a : LabelSpace G
  ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))
  S : Finset (Module.Dual (ZMod 2) (canonicalBankDirection G X))
  spectrum_eq : S=binarySpectrum (canonicalBankRaw G X a ha) X
    (Real.exp (-((c₀/F)*Real.log N*Real.exp (-C₁*F^2))))
  dimension_bound : Module.finrank (ZMod 2) (canonicalBankDirection G X) ≤ binaryRank G
  affine_mass : ∀ (A : AffineSubspace (ZMod 2) (canonicalBankDirection G X)) (j : ℕ),
    j+Module.finrank (ZMod 2) A.direction ≤ Module.finrank (ZMod 2) (canonicalBankDirection G X) →
    ((X.filter (fun v => canonicalBankRaw G X a ha v ∈ A)).card:ℝ)/X.card ≤ Real.exp (-(c₀/F)*j)
  fourier_gap : ∀ L : Module.Dual (ZMod 2) (canonicalBankDirection G X), L ≠ 0 →
    |binaryFourier (canonicalBankRaw G X a ha) X L| ≤ 2*Real.exp (-(c₀/F))-1
  form_multiplicity : ∀ L : Module.Dual (ZMod 2) (canonicalBankDirection G X),
    (X.filter (fun y => traceLinearForm G (canonicalBankDirection G X) y=L)).card ≤ 2*reg G
  spectrum_size : (S.card:ℝ) ≤ Real.exp (κ*Real.log N)
  B : ((Fin t ⊕ Fin h) ⊕ pattern.Q) → Finset (Fin N)
  bank_subset : ∀ i, B i ⊆ X
  bank_disjoint : Pairwise (fun i j => Disjoint (B i) (B j))
  bank_cover : ∀ v ∈ X, ∃! i, v ∈ B i
  bank_data : ∀ i, (B i).Nonempty ∧
    |((B i).card:ℝ)-X.card/Fintype.card ((Fin t ⊕ Fin h) ⊕ pattern.Q)| ≤
      (Real.exp (-Real.log N/10)/4)*X.card/Fintype.card ((Fin t ⊕ Fin h) ⊕ pattern.Q) ∧
    (X.card:ℝ) ≤ 2*Fintype.card ((Fin t ⊕ Fin h) ⊕ pattern.Q)*(B i).card ∧
    ∀ L : Module.Dual (ZMod 2) (canonicalBankDirection G X),
      |binaryFourier (canonicalBankRaw G X a ha) (B i) L-
        binaryFourier (canonicalBankRaw G X a ha) X L| ≤ Real.exp (-Real.log N/10)
  reserve : pattern.Q → Fin N
  reserve_injective : Function.Injective reserve
  reserve_bank : ∀ q, reserve q ∈ B (.inr q)
  reserve_independent : LinearIndependent (ZMod 2)
    (fun q => traceLinearForm G (canonicalBankDirection G X) (reserve q))
  reserve_protected : IsProtected (canonicalReserveSpan G X reserve) S
  reserve_matrix : ∀ q q', G.adjMatrix (ZMod 2) (reserve q) (reserve q')=
    pattern.H.adjMatrix (ZMod 2) (.inr q) (.inr q')
  α : (Fin t ⊕ Fin h) → Module.Dual (ZMod 2) (canonicalReserveSpan G X reserve)
  main_base : (Fin t ⊕ Fin h) → Fin N
  main_cell : ∀ p, main_base p ∈ traceCell (canonicalBankRaw G X a ha) (B (.inl p))
    (canonicalReserveSpan G X reserve) (α p)
  main_bank : ∀ p, main_base p ∈ B (.inl p)
  main_reserve_matrix : ∀ p x,
    x ∈ traceCell (canonicalBankRaw G X a ha) (B (.inl p))
      (canonicalReserveSpan G X reserve) (α p) →
    ∀ q, G.adjMatrix (ZMod 2) (reserve q) x=pattern.H.adjMatrix (ZMod 2) (.inr q) (.inl p)



noncomputable abbrev sourceDensity (r z : ℝ) := min (z/r) (1/10:ℝ)
noncomputable abbrev sourceGroupExpression (r z F C : ℝ) :=
  (sourceDensity r z)^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8
noncomputable abbrev sourceCorrectionBudget (r : ℝ) (g m : ℕ) : ℕ :=
  ⌈((g*m:ℕ):ℝ)*(Real.log r)^2⌉₊
noncomputable abbrev sourceFourierScale (c C z F : ℝ) := (c/F)*z*Real.exp (-C*F^2)

/-- Literal rounded source positions, with the uniform quantitative
bounds used by the reserve, reference and packet constructions. -/
structure SourceScales (r z F c C b τ : ℝ) where
  ell : ℕ
  g : ℕ
  m : ℕ
  ell_literal : ell=⌊sourceGroupExpression r z F C⌋₊
  g_literal : g=⌊2*r/(ell:ℝ)⌋₊
  ell_pos : 0 < ell
  g_pos : 0 < g
  m_pos : 0 < m
  m_even : Even m
  t_even : Even (g*m)
  m_round : |(m:ℝ)-Real.sqrt r*(Real.log r)^6| ≤ 1
  m_le_t : m ≤ g*m
  r_pos : 0 < r
  log_r_ge_one : 1 ≤ Real.log r
  z_ge_one : 1 ≤ z
  F_ge_one : 1 ≤ F
  F_log_r : F^3 ≤ Real.log r
  F_log_z : F^3 ≤ Real.log z
  density_pos : 0 < sourceDensity r z
  density_upper : sourceDensity r z ≤ 1/10
  density_lower : (1/10:ℝ)*Real.exp (-(b/F)*Real.log r) ≤ sourceDensity r z
  density_order_lower : sourceDensity r z*r ≤ z
  density_order_upper : z ≤ 20*sourceDensity r z*r
  group_floor_lower : sourceGroupExpression r z F C/2 ≤ (ell:ℝ)
  group_floor_upper : (ell:ℝ) ≤ sourceGroupExpression r z F C
  group_lower : Real.exp ((97/100:ℝ)*Real.log r) ≤ (ell:ℝ)
  group_upper : (ell:ℝ) ≤ r/100
  ordinary_large : r < ((g*ell:ℕ):ℝ)
  ordinary_upper : ((g*ell:ℕ):ℝ) ≤ 2*r
  groups_upper : (g:ℝ) ≤ Real.exp ((4/100:ℝ)*Real.log r)
  groups_le_r : (g:ℝ) ≤ r
  packet_lower : Real.exp ((49/100:ℝ)*Real.log r) ≤ (m:ℝ)
  packet_upper : (m:ℝ) ≤ Real.exp ((51/100:ℝ)*Real.log r)
  controller_upper : ((g*m:ℕ):ℝ) ≤ Real.exp ((55/100:ℝ)*Real.log r)
  correction_upper : (sourceCorrectionBudget r g m:ℝ) ≤ Real.exp ((56/100:ℝ)*Real.log r)
  full_main_upper : ((g*ell+g*m:ℕ):ℝ) ≤ 3*r
  z_lower : Real.exp ((1-b)*Real.log r) ≤ z
  z_lower_power : Real.exp ((99/100:ℝ)*Real.log r) ≤ z
  z_upper : z ≤ 2*r
  fourier_lower : Real.exp ((94/100:ℝ)*Real.log r) ≤ sourceFourierScale c C z F
  mixing_lower : Real.exp ((98/100:ℝ)*Real.log r) ≤ (c/F)*r
  quadratic_budget : 2*C*F^2 ≤ τ*Real.log r/(4*F)



noncomputable abbrev canonicalMainCell {N : ℕ} {G : SimpleGraph (Fin N)}
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} {pattern : SourceReservePattern r t h M}
    (data : CanonicalReserveData G pattern c₀ C₁ κ F) (p : Fin t ⊕ Fin h) : Finset (Fin N) :=
  traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B (.inl p))
    (canonicalReserveSpan G data.X data.reserve) (data.α p)

noncomputable abbrev canonicalReferenceConfigurations {N : ℕ} {G : SimpleGraph (Fin N)}
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} {pattern : SourceReservePattern r t h M}
    (data : CanonicalReserveData G pattern c₀ C₁ κ F) :=
  ∀ p : Fin t ⊕ Fin h, canonicalMainCell data p

noncomputable abbrev canonicalReferenceValid {N : ℕ} {G : SimpleGraph (Fin N)}
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} {pattern : SourceReservePattern r t h M}
    (data : CanonicalReserveData G pattern c₀ C₁ κ F) : Finset (canonicalReferenceConfigurations data) :=
  Finset.univ.filter (fun x => (∑ p, vertexLabel G (x p).val)+
    ∑ a : pattern.R, vertexLabel G (data.reserve (pattern.baseline a))=0)

noncomputable abbrev canonicalReferenceLaw {N : ℕ} {G : SimpleGraph (Fin N)}
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} {pattern : SourceReservePattern r t h M}
    (data : CanonicalReserveData G pattern c₀ C₁ κ F) (x : canonicalReferenceConfigurations data) : ℝ :=
  if x ∈ canonicalReferenceValid data then 1/(canonicalReferenceValid data).card else 0

theorem affine_row_domain_card {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (x₀ : I → V) (W : V) (hx₀ : (∑ i, x₀ i) = W) :
    Nat.card {x : I → V // (∑ i, x i) = W ∧ ∀ i φ, φ ∈ D → φ (x i) = φ (x₀ i)} =
      2 ^ ((Fintype.card I - 1) * (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D)) := by
  sorry


theorem coefficient_quotient_dual_coannihilator_equiv {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    [Module.Finite (ZMod 2) E]
    (e : V ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E) (K : Submodule (ZMod 2) V) :
    Nonempty ((V ⧸ K) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator) := by
  sorry


theorem physical_affine_incidence_fibre {A I J V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (L : A → J → Module.Dual (ZMod 2) V) (c : A → J → ZMod 2)
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (g : (J → ZMod 2) →ₗ[ZMod 2] (Module.Dual (ZMod 2) V × ZMod 2))
    (hreg : ∀ a v, v ∈ K → (∑ j, v j • (L a j, c a j)) = g v)
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ v row, e v row = ∑ j, v j * row j)
    (x x₀ : I → V) (W : V) (hW : (∑ i, x i) = W)
    (htrace : ∀ i v, v ∈ K → (g v).1 (x i) = (g v).1 (x₀ i))
    (parity : J → ZMod 2)
    (hp : ∀ a j, L a j W + (Fintype.card I : ZMod 2) * c a j = parity j)
    (a a₀ : A) :
    (∑ i, (fun j => L a j (x i) + c a j)) = parity ∧
      ∀ i φ, φ ∈ K.map e.toLinearMap →
        φ (fun j => L a j (x i) + c a j) = φ (fun j => L a₀ j (x₀ i) + c a₀ j) := by
  sorry


theorem quotient_row_character_equiv {I B E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    (e : B ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E) :
    Nonempty (((I → B) ⧸ LinearMap.range
      (LinearMap.pi (fun _ : I => (LinearMap.id : B →ₗ[ZMod 2] B)))) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E))) := by
  sorry


theorem exists_exceptional_coefficient_witnesses {V B E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup B] [Module (ZMod 2) B]
    [Module.Finite (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    (π : V →ₗ[ZMod 2] B) (L : V →ₗ[ZMod 2] E) (S : Set E) (q : ℕ)
    (hq : q ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (π '' {v : V | L v ∈ S}))) :
    ∃ c : Fin q → V, LinearIndependent (ZMod 2) c ∧ ∀ i, L (c i) ∈ S := by
  sorry


theorem finite_joint_target_set_bound {I Ω A : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype A] [DecidableEq A]
    (μ : Ω → ℝ) (f : Ω → I → A) (S : Finset A) (p : ℝ)
    (hbound : ∀ a : I → A, (∑ x : Ω, if ∀ i, f x i = a i then μ x else 0) ≤ p) :
    (∑ x : Ω, if ∀ i, f x i ∈ S then μ x else 0) ≤ (S.card : ℝ) ^ Fintype.card I * p := by
  sorry


theorem finite_conditional_exponential_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (S : Finset Ω)
    (P : Ω → Prop) [DecidablePred P] (A B : ℝ)
    (hS : Real.exp (-A) ≤ ∑ x ∈ S, μ x)
    (hP : (∑ x : Ω, if P x then μ x else 0) ≤ Real.exp (-B)) :
    (∑ x ∈ S, if P x then μ x else 0) / (∑ x ∈ S, μ x) ≤ Real.exp (A - B) := by
  sorry


theorem exceptional_quotient_span_mass_bound (m q : ℕ) {Ω E B : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup B] [Module (ZMod 2) B] [Module.Finite (ZMod 2) B]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hp : 0 ≤ p)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j)) (S : Finset E)
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] B)
    [DecidablePred (fun ω : Fin m → Ω => q ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S})))] :
    (∑ ω : Fin m → Ω, if q ≤ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))
      then ∏ j, μ j (ω j) else 0) ≤ (2 : ℝ) ^ (m * q) * (S.card : ℝ) ^ q * p ^ q := by
  sorry


theorem conditional_exceptional_span_tail (m q : ℕ) {Ω E Q : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (A u c z H : ℝ)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j)) (S : Finset E)
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (hS : (S.card : ℝ) ≤ Real.exp A)
    (hbudget : (m : ℝ) * Real.log 2 + A ≤ (u - c) * z)
    (T : Finset (Fin m → Ω)) (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    [DecidablePred (fun ω : Fin m → Ω => q ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S})))] :
    (∑ ω ∈ T, if q ≤ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))
      then ∏ j, μ j (ω j) else 0) / (∑ ω ∈ T, ∏ j, μ j (ω j)) ≤
        Real.exp (H - c * z * q) := by
  sorry


theorem exceptional_positive_dimension_exponential_bound {Ω V E Q : Type*}
    [Fintype Ω] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (F : Ω → V →ₗ[ZMod 2] E)
    (π : V →ₗ[ZMod 2] Q) (S : Finset E) (A B u c z : ℝ)
    (hanti : ∀ v, π v ≠ 0 → ∀ a, (∑ x : Ω, if F x v = a then μ x else 0) ≤ 2 * Real.exp (-u * z))
    (hN : (Fintype.card V : ℝ) ≤ Real.exp A) (hS : (S.card : ℝ) ≤ Real.exp B)
    (hbudget : A + B + Real.log 2 ≤ (u - c) * z)
    [DecidablePred (fun x : Ω => 0 < Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : V | F x v ∈ S})))] :
    (∑ x : Ω, if 0 < Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π '' {v : V | F x v ∈ S})) then μ x else 0) ≤ Real.exp (-c * z) := by
  sorry


theorem terminal_candidate_law {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (T : Finset Ω)
    (hT : 0 < ∑ x ∈ T, μ x) :
    (∀ x, 0 ≤ (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0)) ∧
    (∑ x : Ω, if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) = 1 := by
  sorry


theorem paired_terminal_linear_atom_bound {Ω Ξ A V W : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Ξ] [DecidableEq Ξ]
    [AddCommGroup A] [DecidableEq A]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (T : Finset Ω) (U : Finset Ξ)
    (hT : 0 < ∑ x ∈ T, μ x) (hU : 0 < ∑ y ∈ U, ν y)
    (f : Ω → V → A) (g : Ξ → W → A)
    (c : Ω → V → ZMod 2) (d : Ξ → W → ZMod 2)
    (K : Set V) (L : Set W) (p : ℝ)
    (hf : ∀ v, v ∉ K → ∀ a b,
      (∑ x ∈ T, if (f x v, c x v) = (a,b) then μ x else 0) ≤ p * (∑ x ∈ T, μ x))
    (hg : ∀ w, w ∉ L → ∀ a b,
      (∑ y ∈ U, if (g y w, d y w) = (a,b) then ν y else 0) ≤ p * (∑ y ∈ U, ν y))
    (v : V) (w : W) (h : v ∉ K ∨ w ∉ L) (a : A) :
    (∑ xy : Ω × Ξ, if f xy.1 v + g xy.2 w = a then
      (if xy.1 ∈ T then μ xy.1 / (∑ x ∈ T, μ x) else 0) *
      (if xy.2 ∈ U then ν xy.2 / (∑ y ∈ U, ν y) else 0) else 0) ≤ 2 * p := by
  sorry


theorem terminal_exceptional_dimension_moment (m q₀ : ℕ) {Ω E Q : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u a b c z H B t : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u * z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset E) (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ v, π v ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω v, C ω v) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a * z) * (∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (S.card : ℝ) ≤ Real.exp B)
    (hsmall : (m : ℝ) * Real.log 2 + B + Real.log 2 ≤ (a - c) * z)
    (hlarge : (m : ℝ) * Real.log 2 + B ≤ (u - b) * z)
    (ht : 0 ≤ t) (hdecay : 1 ≤ b * z - t)
    (hcz : 8 ≤ c * z) (hcost : t * q₀ ≤ c * z / 4)
    (hcut : H - (b * z - t) * (q₀ + 1 : ℕ) ≤ -c * z) :
    let W := fun ω : Fin m → Ω => Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))
    let ν := fun ω : Fin m → Ω =>
      if ω ∈ T then (∏ j, μ j (ω j)) / (∑ η ∈ T, ∏ j, μ j (η j)) else 0
    (∑ ω, if 0 < W ω then ν ω * Real.exp (t * W ω) else 0) ≤ Real.exp (-c * z / 2) := by
  sorry


theorem exists_registered_quotient_forms {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (K : Submodule (ZMod 2) V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (L : V →ₗ[ZMod 2] Module.Dual (ZMod 2) E)
    (hK : ∀ v ∈ K, L v ∈ D) :
    ∃ φ : (V ⧸ K) →ₗ[ZMod 2] Module.Dual (ZMod 2) D.dualCoannihilator,
      ∀ v x, φ (K.mkQ v) x = L v x.val := by
  sorry


theorem classified_fourier_magnitude_sum {Λ : Type*} [Fintype Λ]
    (ell a w : ℕ) (level : Λ → Fin (ell + 1)) (F : Λ → ℝ)
    (M δ e : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2)
    (hcount₀ : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤ (2 : ℝ) ^ (w * (ell - 1)))
    (hcount : ∀ j : Fin ell,
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
        (ell.choose (j.val + 1) : ℝ) * (2 : ℝ) ^ (w * (ell - 1) + a * (j.val + 1)))
    (hF₀ : ∀ L, level L = 0 → |F L| ≤ 1)
    (hF : ∀ L, level L ≠ 0 → |F L| ≤ M * δ ^ (level L).val + e) :
    (∑ L, |F L|) ≤ (2 : ℝ) ^ (w * (ell - 1)) +
      2 * (2 : ℝ) ^ (w * (ell - 1)) * M * ell * (2 : ℝ) ^ a * δ +
      Fintype.card Λ * e := by
  sorry


theorem majority_classified_atom_upper {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ell a w : ℕ) (level : Module.Dual (ZMod 2) E → Fin (ell + 1))
    (M δ e ε : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2)
    (hcount₀ : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤ (2 : ℝ) ^ (w * (ell - 1)))
    (hcount : ∀ j : Fin ell,
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
        (ell.choose (j.val + 1) : ℝ) * (2 : ℝ) ^ (w * (ell - 1) + a * (j.val + 1)))
    (hF : ∀ L, level L ≠ 0 →
      |∑ x : E, μ x * binarySign (L x)| ≤ M * δ ^ (level L).val + e)
    (hbudget : 2 * M * ell * (2 : ℝ) ^ a * δ + Fintype.card E * e ≤ ε) (v : E) :
    μ v ≤ (2 : ℝ) ^ (w * (ell - 1)) * (1 + ε) / Fintype.card E := by
  sorry


theorem majority_classified_zero_dimension_atom {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ell a : ℕ) (level : Module.Dual (ZMod 2) E → Fin (ell + 1))
    (M δ e ε : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2)
    (hcount₀ : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤ 1)
    (hcount : ∀ j : Fin ell,
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
        (ell.choose (j.val + 1) : ℝ) * (2 : ℝ) ^ (a * (j.val + 1)))
    (hF : ∀ L, level L ≠ 0 →
      |∑ x : E, μ x * binarySign (L x)| ≤ M * δ ^ (level L).val + e)
    (hbudget : 2 * M * ell * (2 : ℝ) ^ a * δ + Fintype.card E * e ≤ ε) (v : E) :
    |(Fintype.card E : ℝ) * μ v - 1| ≤ ε := by
  sorry

end BinaryAdjacencyRank
