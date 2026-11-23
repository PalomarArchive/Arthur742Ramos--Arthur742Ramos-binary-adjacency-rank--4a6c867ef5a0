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

theorem sparse_error_reduction {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) (d e : ℕ)
    (hrank : A.rank ≤ d) (herrors : offDiagonalErrors G A ≤ e) :
    ∃ s : Finset (Fin N),
      (N : ℝ) ^ (2 : ℕ) / (2 * (N : ℝ) + 4 * (e : ℝ)) ≤ (s.card : ℝ) ∧
      (binaryRankOn G s ≤ d + 1 ∨ binaryRankOn Gᶜ s ≤ d + 1) := by
  sorry

theorem adjacencyForm_isAlt {N : ℕ} (G : SimpleGraph (Fin N)) :
    (adjacencyForm G).IsAlt := by
  sorry

theorem adjacencyForm_ker_eq {N : ℕ} (G : SimpleGraph (Fin N)) :
    LinearMap.ker (adjacencyForm G) = LinearMap.ker (G.adjMatrix (ZMod 2)).mulVecLin := by
  sorry

theorem labelSpace_finrank {N : ℕ} (G : SimpleGraph (Fin N)) :
    Module.finrank (ZMod 2) (LabelSpace G) = binaryRank G := by
  sorry

theorem labelForm_mk {N : ℕ} (G : SimpleGraph (Fin N)) (x y : Fin N → ZMod 2) :
    labelForm G (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = adjacencyForm G x y := by
  sorry

theorem labelForm_isAlt {N : ℕ} (G : SimpleGraph (Fin N)) :
    (labelForm G).IsAlt := by
  sorry

theorem labelForm_isSymm {N : ℕ} (G : SimpleGraph (Fin N)) :
    (labelForm G).IsSymm := by
  sorry

theorem labelForm_nondegenerate {N : ℕ} (G : SimpleGraph (Fin N)) :
    (labelForm G).Nondegenerate := by
  sorry

theorem adjacency_eq_labelForm {N : ℕ} (G : SimpleGraph (Fin N)) (x y : Fin N) :
    G.adjMatrix (ZMod 2) x y = labelForm G (vertexLabel G x) (vertexLabel G y) := by
  sorry

theorem zero_sum_labels_even_degrees {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (hs : ∑ y ∈ s, vertexLabel G y = 0) (x : Fin N) :
    Even (degreeOn G s x) := by
  sorry

theorem equal_labels_card_le_reg {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (u : LabelSpace G)
    (hlabels : ∀ v ∈ s, vertexLabel G v = u) : s.card ≤ reg G := by
  sorry

theorem binaryFourier_gap_of_cell_bounds {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (L : E →ₗ[ZMod 2] ZMod 2) (ρ : ℝ)
    (h₀ : ((X.filter (fun v => L (f v) = 0)).card : ℝ) / X.card ≤ ρ)
    (h₁ : ((X.filter (fun v => L (f v) ≠ 0)).card : ℝ) / X.card ≤ ρ) :
    |binaryFourier f X L| ≤ 2 * ρ - 1 := by
  sorry

theorem affine_fiber_direction_finrank {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) (a : E) :
    1 + Module.finrank (ZMod 2) (AffineSubspace.mk' a L.ker).direction =
      Module.finrank (ZMod 2) E := by
  sorry

theorem binaryFourier_gap_on_recentered_subspace {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (U : Submodule (ZMod 2) E) (a : E) (u : V → U)
    (hu : ∀ v ∈ X, (u v : E) = f v - a)
    (hdim : labelAffineDimension f X = Module.finrank (ZMod 2) U)
    (L : U →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    |binaryFourier u X L| ≤ 2 * Real.exp (-lam) - 1 := by
  sorry

theorem binaryFourier_gap_recentered {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (a : E) (ha : a ∈ affineSpan (ZMod 2) (f '' (X : Set V)))
    (L : (affineSpan (ZMod 2) (f '' (X : Set V))).direction →ₗ[ZMod 2] ZMod 2)
    (hL : L ≠ 0) :
    |binaryFourier (recenteredLabels f X a ha) X L| ≤ 2 * Real.exp (-lam) - 1 := by
  sorry

theorem pfr_small_span_subset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (A : Finset E) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hdouble : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ A' : Finset E, A' ⊆ A ∧
      (A.card : ℝ) / (2 * K ^ (12 : ℕ)) ≤ (A'.card : ℝ) ∧
      (Nat.card (Submodule.span (ZMod 2) (A' : Set E)) : ℝ) ≤
        4 * K ^ (12 : ℕ) * A'.card := by
  sorry

theorem bsg_subset_of_pair_concentration {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E]
    (A S : Finset E) (hA : A.Nonempty) (K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (hpairs : (A.card : ℝ) ^ 2 ≤ K * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card)
    (hsmall : (S.card : ℝ) ≤ C * A.card) :
    ∃ A' : Finset E, A' ⊆ A ∧ A'.Nonempty ∧
      (A.card : ℝ) / (16 * (K ^ 2 * C)) ≤ (A'.card : ℝ) ∧
      ((A' + A').card : ℝ) ≤ 2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ) * A'.card := by
  sorry

theorem small_span_subset_of_pair_concentration {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E]
    (A S : Finset E) (hA : A.Nonempty) (K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (hpairs : (A.card : ℝ) ^ 2 ≤ K * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card)
    (hsmall : (S.card : ℝ) ≤ C * A.card) :
    ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) / (32 * (K ^ 2 * C) * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ)) ≤
        (B.card : ℝ) ∧
      (Nat.card (Submodule.span (ZMod 2) (B : Set E)) : ℝ) ≤
        4 * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ) * B.card := by
  sorry

theorem sum_binarySign_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (L : E →ₗ[ZMod 2] ZMod 2) :
    ∑ x : E, binarySign (L x) = if L = 0 then (Fintype.card E : ℝ) else 0 := by
  sorry

theorem binary_pairing_parseval_collisions {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (Y : Finset F) :
    (∑ x : E, (∑ y ∈ Y, binarySign (B x y)) ^ 2) =
      (Fintype.card E : ℝ) *
        ((Y ×ˢ Y).filter (fun yz => B.flip yz.1 = B.flip yz.2)).card := by
  sorry

theorem small_span_spectral_duality {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (ε : ℝ) (hε : 0 ≤ ε)
    (hspec : ∀ x ∈ A, ε * (Y.card : ℝ) ≤ |∑ y ∈ Y, binarySign (B x y)|) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧ A.card ≤ 2 * A'.card ∧
      ε ^ 2 * A.card * Y.card / (Nat.card (Submodule.span (ZMod 2) (A : Set E)) : ℝ) ≤
        (Y'.card : ℝ) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  sorry

theorem approximate_duality_base_from_pair_concentration {E F : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (A S : Finset E) (Y : Finset F) (hA : A.Nonempty) (hY : Y.Nonempty)
    (K C ε : ℝ) (hK : 0 < K) (hC : 0 < C) (hε : 0 ≤ ε)
    (hpairs : (A.card : ℝ) ^ 2 ≤ K * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card)
    (hsmall : (S.card : ℝ) ≤ C * A.card)
    (hspec : ∀ x ∈ A, ε * (Y.card : ℝ) ≤ |∑ y ∈ Y, binarySign (B x y)|) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      (A.card : ℝ) / (64 * (K ^ 2 * C) * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ)) ≤
        (A'.card : ℝ) ∧
      ε ^ 2 * Y.card / (4 * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ)) ≤
        (Y'.card : ℝ) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  sorry

theorem exists_sum_representation_bin {E : Type*} [AddCommGroup E]
    (A S : Finset E) (n : ℕ) (hcard : A.card ≤ 2 ^ n)
    (hpairs : ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).Nonempty) :
    ∃ (j : ℕ) (T : Finset E), j ≤ n ∧ T ⊆ S ∧ T.Nonempty ∧
      (∀ s ∈ T, 2 ^ j ≤ sumRepresentationCount A s ∧
        sumRepresentationCount A s < 2 ^ (j + 1)) ∧
      ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card ≤
        (n + 1) * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).card ∧
      ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).card ≤ 2 ^ (j + 1) * T.card := by
  sorry

theorem many_positive_bias_pairs {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hY : Y.Nonempty) (ε : ℝ) (hε : 0 ≤ ε)
    (hbias : ε * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|) :
    ε ^ 2 / 2 * (A.card : ℝ) ^ 2 ≤
      (((A ×ˢ A).filter (fun p => ε ^ 2 / 2 * Y.card ≤
        ∑ y ∈ Y, binarySign (B (p.1 + p.2) y))).card : ℝ) := by
  sorry

theorem exists_biased_dyadic_chain {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (ε : ℝ) (hε : 0 < ε)
    (hbias : ε * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|) :
    ∃ (X : ℕ → Finset E) (j : ℕ → ℕ), X 0 = A ∧
      (∀ i, (X i).Nonempty) ∧
      (∀ i, dualityBiasThreshold ε i * (X i).card * Y.card ≤
        |∑ a ∈ X i, ∑ y ∈ Y, binarySign (B a y)|) ∧
      (∀ i, j i ≤ n ∧
        X (i + 1) ⊆ ((X i) ×ˢ (X i)).image (fun p => p.1 + p.2) ∧
        (∀ s ∈ X (i + 1), 2 ^ (j i) ≤ sumRepresentationCount (X i) s ∧
          sumRepresentationCount (X i) s < 2 ^ (j i + 1)) ∧
        (∀ s ∈ X (i + 1), dualityBiasThreshold ε (i + 1) * Y.card ≤
          ∑ y ∈ Y, binarySign (B s y)) ∧
        dualityBiasThreshold ε (i + 1) * ((X i).card : ℝ) ^ 2 ≤
          (n + 1 : ℝ) * (((X i) ×ˢ (X i)).filter
            (fun p => p.1 + p.2 ∈ X (i + 1))).card) := by
  sorry

theorem duality_pullback_from_dyadic_bin {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (A S T : Finset E) (Y : Finset F) (hTS : T ⊆ S)
    (hT : T.Nonempty) (hY : Y.Nonempty) (j : ℕ)
    (hrep : ∀ s ∈ S, 2 ^ j ≤ sumRepresentationCount A s ∧
      sumRepresentationCount A s < 2 ^ (j + 1))
    (α : ℝ) (hα : 0 ≤ α) (hsize : α * S.card ≤ (T.card : ℝ))
    (c : ZMod 2) (hrect : ∀ s ∈ T, ∀ y ∈ Y, B s y = c) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      α * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card ≤
        2 * (A.card : ℝ) * A'.card ∧
      Y.card ≤ 2 * Y'.card ∧
      ∃ c' : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c' := by
  sorry

theorem duality_rollback {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (X : ℕ → Finset E) (j : ℕ → ℕ) (θ : ℕ → ℝ)
    (hX : ∀ i, (X i).Nonempty) (hθ : ∀ i, 0 ≤ θ i)
    (hrep : ∀ i, ∀ s ∈ X (i + 1), 2 ^ (j i) ≤ sumRepresentationCount (X i) s ∧
      sumRepresentationCount (X i) s < 2 ^ (j i + 1))
    (hdense : ∀ i, θ i * ((X i).card : ℝ) ^ 2 ≤
      (((X i) ×ˢ (X i)).filter (fun p => p.1 + p.2 ∈ X (i + 1))).card)
    (t : ℕ) (T : Finset E) (Y : Finset F) (hT : T.Nonempty) (hY : Y.Nonempty)
    (hTX : T ⊆ X t) (α : ℝ) (hα : 0 ≤ α) (hsize : α * (X t).card ≤ (T.card : ℝ))
    (c : ZMod 2) (hrect : ∀ s ∈ T, ∀ y ∈ Y, B s y = c) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ X 0 ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      α * (∏ i ∈ Finset.range t, θ i / 2) * (X 0).card ≤ (A'.card : ℝ) ∧
      Y.card ≤ 2 ^ t * Y'.card ∧
      ∃ c' : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c' := by
  sorry

theorem duality_loss_product (ε : ℝ) (n t : ℕ) :
    (∏ k ∈ Finset.range t, dualityBiasThreshold ε (k + 1) / (2 * (n + 1))) =
      (ε / 2) ^ (2 ^ (t + 1) - 2) / (n + 1 : ℝ) ^ t := by
  sorry

theorem exists_large_same_sign_bias {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (ε : ℝ)
    (hspec : ∀ a ∈ A, ε * Y.card ≤ |∑ y ∈ Y, binarySign (B a y)|) :
    ∃ S : Finset E, S ⊆ A ∧ S.Nonempty ∧ A.card ≤ 2 * S.card ∧
      ε * S.card * Y.card ≤ |∑ a ∈ S, ∑ y ∈ Y, binarySign (B a y)| := by
  sorry

theorem approximate_duality_absolute_spectrum {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hspec : ∀ a ∈ A, ε * Y.card ≤ |∑ y ∈ Y, binarySign (B a y)|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (1 / (128 * Q * R ^ (12 : ℕ))) *
         ((ε / 2) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold ε t ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤
         (2 ^ t : ℝ) * Y'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  sorry

theorem approximate_duality_global_bias {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hbias : η * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
         ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold (η / 2) t ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤
         (2 ^ t : ℝ) * Y'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  sorry

theorem approximate_duality_indexed {E F V : Type*} [Fintype V] [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (f : V → F) (I : Finset V)
    (hA : A.Nonempty) (hI : I.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hbias : η * A.card * I.card ≤ |∑ a ∈ A, ∑ v ∈ I, binarySign (B a (f v))|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (A' : Finset E) (I' : Finset V), A' ⊆ A ∧ I' ⊆ I ∧
      A'.Nonempty ∧ I'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
         ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold (η / 2) t ^ 2 * I.card / (4 * R ^ (12 : ℕ)) ≤
         (2 ^ t : ℝ) * I'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ v ∈ I', B x (f v) = c := by
  sorry

theorem rectangle_annihilator {E V : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (A : Finset (Module.Dual (ZMod 2) E)) (hA : A.Nonempty)
    (f : V → E) (I : Finset V) (c : ZMod 2)
    (hrect : ∀ L ∈ A, ∀ v ∈ I, L (f v) = c) :
    ∃ (j : ℕ) (Q : AffineSubspace (ZMod 2) E),
      j + Module.finrank (ZMod 2) Q.direction = Module.finrank (ZMod 2) E ∧
      A.card ≤ 2 ^ j ∧ ∀ v ∈ I, f v ∈ Q := by
  sorry

theorem small_spectrum_finite_bound {E V : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (lam : ℝ) (hlam : 0 < lam)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (A : Finset (Module.Dual (ZMod 2) E)) (hA : A.Nonempty)
    (n : ℕ) (hdim : Module.finrank (ZMod 2) E ≤ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hspec : ∀ L ∈ A, η * X.card ≤ |∑ v ∈ X, binarySign (L (f v))|)
    (K : ℝ) (hK : 0 < K) (t : ℕ)
    (hpower : (2 : ℝ) ^ Module.finrank (ZMod 2) E < K ^ t) :
    let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
    let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
    let p := (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
      ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t)
    let q := (dualityBiasThreshold (η / 2) t ^ 2 / (4 * R ^ (12 : ℕ))) / (2 ^ t : ℝ)
    (A.card : ℝ) ≤ Real.exp ((-Real.log q / lam) * Real.log 2) / (p / 2) := by
  sorry

theorem affine_mass_recentered {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (a : E) (ha : a ∈ affineSpan (ZMod 2) (f '' (X : Set V)))
    (Q : AffineSubspace (ZMod 2) (affineSpan (ZMod 2) (f '' (X : Set V))).direction)
    (j : ℕ) (hcod : j + Module.finrank (ZMod 2) Q.direction ≤
      Module.finrank (ZMod 2) (affineSpan (ZMod 2) (f '' (X : Set V))).direction) :
    ((X.filter (fun v => recenteredLabels f X a ha v ∈ Q)).card : ℝ) / X.card ≤
      Real.exp (-lam * j) := by
  sorry

theorem duality_neg_logs_le (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (n : ℕ)
    (K : ℝ) (hK : 1 ≤ K) (t : ℕ) :
    -Real.log (dualityRowFraction η n K t) ≤ dualityLogLoss η n K t ∧
      -Real.log (dualityColumnFraction η n K t) ≤ dualityLogLoss η n K t := by
  sorry

theorem dualityStage_power (m n : ℕ) (hmn : m ≤ n) (K : ℝ) (hK : 1 < K) :
    (2 : ℝ) ^ m < K ^ dualityStage n K := by
  sorry

theorem eventually_uniform_geometric_error_lt (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
      Real.exp (C * F ^ 2) * F / z < ε := by
  sorry

theorem exists_uniform_spectrum_budget (c₀ κ : ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ᶠ z : ℝ in atTop, ∀ (F : ℝ) (n : ℕ), 1 ≤ F → F ^ 3 ≤ Real.log z →
        (n : ℝ) ≤ z * F →
        (let lam := c₀ / F
         let θ := lam * z * Real.exp (-C₁ * F ^ 2)
         let K := Real.exp (c₁ * lam * z)
         dualityLogLoss (Real.exp (-θ)) n K (dualityStage n K) *
           (1 + Real.log 2 / lam) ≤ κ * z) := by
  sorry

theorem exists_uniform_graph_small_spectrum (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ z₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F →
        (let lam := c₀ / F
         let θ := lam * Real.log N * Real.exp (-C₁ * F ^ 2)
         ∃ (X : Finset (Fin N)) (a : LabelSpace G)
           (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
           X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
           (∀ v : Fin N, vertexLabel G v ∈
             affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))) ↔ v ∈ X) ∧
           (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
            let u := recenteredLabels (vertexLabel G) X a ha
            Module.finrank (ZMod 2) U ≤ binaryRank G ∧
            (∀ (Q : AffineSubspace (ZMod 2) U) (j : ℕ),
              j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
              ((X.filter (fun v => u v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j)) ∧
            (∀ L : Module.Dual (ZMod 2) U, L ≠ 0 →
              |binaryFourier u X L| ≤ 2 * Real.exp (-lam) - 1) ∧
            (∀ L : Module.Dual (ZMod 2) U,
              (X.filter (fun y => traceLinearForm G U y = L)).card ≤ 2 * reg G) ∧
            ((binarySpectrum u X (Real.exp (-θ))).card : ℝ) ≤ Real.exp (κ * Real.log N))) := by
  sorry


theorem protected_coset_unique {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) (S : Finset A) (hD : IsProtected D S)
    (L h k : A) (hh : h ∈ D) (hk : k ∈ D)
    (hLS : L + h ∈ S) (hKS : L + k ∈ S) : h = k := by
  sorry


theorem traceCell_character_expansion {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    [Fintype D] (α : Module.Dual (ZMod 2) D) (L : Module.Dual (ZMod 2) E) :
    (Fintype.card D : ℝ) * (∑ v ∈ traceCell f X D α, binarySign (L (f v))) =
      ∑ h : D, binarySign (α h) * ∑ v ∈ X, binarySign ((L + h.val) (f v)) := by
  sorry


theorem traceCell_mass_error {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ δ) :
    |(Fintype.card D : ℝ) * (traceCell f X D α).card / X.card - 1| ≤
      Fintype.card D * δ := by
  sorry


theorem traceCell_fourier_gap {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : ∀ M ≠ 0, |binaryFourier f X M| ≤ γ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (L : Module.Dual (ZMod 2) E) (hL : L ∉ D) :
    |binaryFourier f (traceCell f X D α) L| ≤
      (γ + (Fintype.card D : ℝ) * δ) / (1 - (Fintype.card D : ℝ) * δ) := by
  sorry


theorem traceCell_affineSpan_eq {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (v₀ : V) (hv₀ : v₀ ∈ traceCell f X D α)
    (hgap : ∀ L ∉ D, |binaryFourier f (traceCell f X D α) L| < 1) :
    affineSpan (ZMod 2) (f '' (traceCell f X D α : Set V)) =
      AffineSubspace.mk' (f v₀) D.dualCoannihilator := by
  sorry


theorem traceCell_translated_fourier_gap {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : ∀ M ≠ 0, |binaryFourier f X M| ≤ γ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (a : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f X D α, (u v : E) = f v - a)
    (L : Module.Dual (ZMod 2) D.dualCoannihilator) (hL : L ≠ 0) :
    |binaryFourier u (traceCell f X D α) L| ≤
      (γ + (Fintype.card D : ℝ) * δ) / (1 - (Fintype.card D : ℝ) * δ) := by
  sorry


theorem protected_traceCell_structure {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : ∀ L ≠ 0, |binaryFourier f X L| ≤ γ)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ δ)
    (hbudget : γ + 2 * ((Fintype.card D : ℝ) * δ) < 1) :
    let T := traceCell f X D α
    let ε := (Fintype.card D : ℝ) * δ
    let W := D.dualCoannihilator
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / X.card - 1| ≤ ε ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ ε / (1 - ε)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 →
          |binaryFourier u T L| ≤ (γ + ε) / (1 - ε)) := by
  sorry


theorem protected_sup_span_singleton {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) (S : Finset A) (hD : IsProtected D S) (hS : 0 ∈ S)
    (x : A) (havoid : ∀ d ∈ D, x + d ∉ S + S) :
    x ∉ D ∧ IsProtected (D ⊔ (ZMod 2) ∙ x) S := by
  sorry


theorem exists_protected_row_extension {V A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [FiniteDimensional (ZMod 2) A] (f : V → A) (X : Finset V)
    (D : Submodule (ZMod 2) A) [Fintype D] (S : Finset A)
    (hD : IsProtected D S) (hS : 0 ∈ S) (M : ℕ)
    (hfiber : ∀ a, (X.filter (fun v => f v = a)).card ≤ M)
    (hlarge : M * (Fintype.card D * S.card ^ 2) < X.card) :
    ∃ v ∈ X, f v ∉ D ∧ IsProtected (D ⊔ (ZMod 2) ∙ (f v)) S ∧
      Module.finrank (ZMod 2) (D ⊔ (ZMod 2) ∙ (f v) : Submodule (ZMod 2) A) = Module.finrank (ZMod 2) D + 1 := by
  sorry


theorem traceCell_restriction_fraction_le {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (α : Module.Dual (ZMod 2) D) (ε M : ℝ) (hε : ε < 1) (hM : 0 ≤ M)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f X D α).card / X.card - 1| ≤ ε)
    (p : V → Prop) [DecidablePred p]
    (hp : ((X.filter p).card : ℝ) / X.card ≤ M) :
    (((traceCell f X D α).filter p).card : ℝ) / (traceCell f X D α).card ≤
      (Fintype.card D : ℝ) / (1 - ε) * M := by
  sorry


theorem traceCell_exception_count {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V)
    (D : Submodule (ZMod 2) E) [Fintype D] (S : Finset E)
    (M : ℕ) (hfiber : ∀ x, (X.filter (fun v => f v = x)).card ≤ M) :
    (X.filter (fun v => f v ∈ (Finset.univ.image (Subtype.val : D → E)) + S)).card ≤
      M * (Fintype.card D * S.card) := by
  sorry


theorem protected_bank_traceCell_structure {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ η e : ℝ) (hγ : 0 ≤ γ) (hη : 0 ≤ η) (he : 0 ≤ e)
    (happrox : ∀ L, |binaryFourier f B L - binaryFourier f X L| ≤ e)
    (hgap : ∀ L ≠ 0, |binaryFourier f X L| ≤ γ)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ η)
    (hbudget : γ + e + 2 * ((Fintype.card D : ℝ) * (η + e)) < 1) :
    let T := traceCell f B D α
    let ε := (Fintype.card D : ℝ) * (η + e)
    let W := D.dualCoannihilator
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / B.card - 1| ≤ ε ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ ε / (1 - ε)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 →
          |binaryFourier u T L| ≤ (γ + e + ε) / (1 - ε)) := by
  sorry


theorem exists_fourier_banks {V E C : Type*} [Fintype V] [Fintype C] [Nonempty C]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hbudget : 2 * (Fintype.card C : ℝ) * ((2 : ℝ) ^ Module.finrank (ZMod 2) E + 1) *
      Real.exp (- (ε * X.card / Fintype.card C) ^ 2 / (2 * X.card)) < 1) :
    ∃ B : C → Finset V,
      (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
      (∀ i, (B i).Nonempty ∧
        |((B i).card : ℝ) - X.card / Fintype.card C| ≤ ε * X.card / Fintype.card C ∧
        (X.card : ℝ) ≤ 2 * Fintype.card C * (B i).card ∧
        ∀ L : Module.Dual (ZMod 2) E, |binaryFourier f (B i) L - binaryFourier f X L| ≤ 4 * ε) := by
  sorry


theorem fourier_bank_budget_of_exponential_bounds (N P z : ℝ) (d : ℕ)
    (hz : 1000 ≤ z) (hN : Real.exp ((9 / 10 : ℝ) * z) ≤ N)
    (hP₀ : 0 < P) (hP : P ≤ Real.exp (z / 20))
    (hd : (d : ℝ) ≤ Real.exp (z / 20)) :
    2 * P * ((2 : ℝ) ^ d + 1) *
      Real.exp (- ((Real.exp (-z / 10) / 4) * N / P) ^ 2 / (2 * N)) < 1 := by
  sorry


theorem exists_uniform_fourier_banks (a : ℕ) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ (z F : ℝ), z₀ ≤ z → 1 ≤ F → F ^ 3 ≤ Real.log z →
      ∀ {V E C : Type*} [Fintype V] [Fintype C] [Nonempty C]
        [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E],
      ∀ (f : V → E) (X : Finset V), X.Nonempty →
        Real.exp ((9 / 10 : ℝ) * z) ≤ (X.card : ℝ) →
        (Fintype.card C : ℝ) ≤ z ^ a → (Module.finrank (ZMod 2) E : ℝ) ≤ z * F →
        ∃ B : C → Finset V,
          (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
          (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
          (∀ i, (B i).Nonempty ∧
            |((B i).card : ℝ) - X.card / Fintype.card C| ≤
              (Real.exp (-z / 10) / 4) * X.card / Fintype.card C ∧
            (X.card : ℝ) ≤ 2 * Fintype.card C * (B i).card ∧
            ∀ L : Module.Dual (ZMod 2) E,
              |binaryFourier f (B i) L - binaryFourier f X L| ≤ Real.exp (-z / 10)) := by
  sorry


theorem exists_uniform_graph_fourier_banks (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ z₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F →
        ∀ {C : Type*} [Fintype C] [Nonempty C],
        (Fintype.card C : ℝ) ≤ (Real.log N) ^ a₀ →
        (let lam := c₀ / F
         let θ := lam * Real.log N * Real.exp (-C₁ * F ^ 2)
         ∃ (X : Finset (Fin N)) (a : LabelSpace G)
           (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
           X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
           (∀ v : Fin N, vertexLabel G v ∈
             affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))) ↔ v ∈ X) ∧
           (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
            let u := recenteredLabels (vertexLabel G) X a ha
            Module.finrank (ZMod 2) U ≤ binaryRank G ∧
            (∀ (Q : AffineSubspace (ZMod 2) U) (j : ℕ),
              j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
              ((X.filter (fun v => u v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j)) ∧
            (∀ L : Module.Dual (ZMod 2) U, L ≠ 0 →
              |binaryFourier u X L| ≤ 2 * Real.exp (-lam) - 1) ∧
            (∀ L : Module.Dual (ZMod 2) U,
              (X.filter (fun y => traceLinearForm G U y = L)).card ≤ 2 * reg G) ∧
            ((binarySpectrum u X (Real.exp (-θ))).card : ℝ) ≤ Real.exp (κ * Real.log N) ∧
            ∃ B : C → Finset (Fin N),
              (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
              (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
              (∀ i, (B i).Nonempty ∧
                |((B i).card : ℝ) - X.card / Fintype.card C| ≤
                  (Real.exp (-Real.log N / 10) / 4) * X.card / Fintype.card C ∧
                (X.card : ℝ) ≤ 2 * Fintype.card C * (B i).card ∧
                ∀ L : Module.Dual (ZMod 2) U,
                  |binaryFourier u (B i) L - binaryFourier u X L| ≤ Real.exp (-Real.log N / 10)))) := by
  sorry


theorem counting_fourier_inversion {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype (Module.Dual (ZMod 2) E)] (μ : E → ℝ) (x : E) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) * μ x =
      ∑ L : Module.Dual (ZMod 2) E, (∑ y : E, μ y * binarySign (L y)) * binarySign (L x) := by
  sorry


theorem counting_fourier_parseval {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype (Module.Dual (ZMod 2) E)] (μ : E → ℝ) :
    (∑ L : Module.Dual (ZMod 2) E, (∑ x : E, μ x * binarySign (L x)) ^ 2) =
      (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) * ∑ x : E, μ x ^ 2 := by
  sorry


theorem uniform_sum_fourier_inversion {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → E) (v : E) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card : ℝ) /
        Fintype.card (∀ i, A i) =
      ∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : A i, binarySign (L (f i x))) / Fintype.card (A i)) := by
  sorry


theorem physical_sum_mixing_of_moments {I J V E : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (X : I ⊕ J → Finset V) (hX : ∀ i, (X i).Nonempty) (f : I ⊕ J → V → E)
    (E₀ g : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |binaryFourier (f (.inl i)) (X (.inl i)) L| ^ Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |binaryFourier (f (.inr j)) (X (.inr j)) L| ≤ 1 - g) (v : E) :
    |(Fintype.card E : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, {w : V // w ∈ X i}) =>
        ∑ i, f i (x i).val = v)).card : ℝ) /
        (∏ i, ((X i).card : ℝ)) - 1| ≤ Real.exp (E₀ - g * Fintype.card J) := by
  sorry


theorem countingConvolution_fourier {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (μ ν : E → ℝ) (L : Module.Dual (ZMod 2) E) :
    (∑ x : E, countingConvolution μ ν x * binarySign (L x)) =
      (∑ x : E, μ x * binarySign (L x)) * ∑ x : E, ν x * binarySign (L x) := by
  sorry


theorem countingConvolutionPower_parseval {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (n : ℕ) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      (∑ x : E, countingConvolutionPower μ n x ^ 2) =
      ∑ L : Module.Dual (ZMod 2) E, (∑ x : E, μ x * binarySign (L x)) ^ (2 * n) := by
  sorry


theorem physicalBinaryLaw_even_moment {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype (Module.Dual (ZMod 2) E)] (f : V → E) (X : Finset V) (n : ℕ) :
    (∑ L : Module.Dual (ZMod 2) E, |binaryFourier f X L| ^ (2 * n)) =
      (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
        ∑ x : E, countingConvolutionPower (physicalBinaryLaw f X) n x ^ 2 := by
  sorry


theorem countingConvolutionPower_translate_mass_le {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (S : Set E) (M : ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hmass : ∑ x, μ x = 1)
    (hbound : ∀ a, (∑ x : E, if x - a ∈ S then μ x else 0) ≤ M) (n : ℕ) (a : E) :
    (∑ x : E, if x - a ∈ S then countingConvolutionPower μ (n + 1) x else 0) ≤ M := by
  sorry


theorem countingConvolution_squared_norm_le_mass {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    ∑ x : E, countingConvolution μ ν x ^ 2 ≤
      (∑ x : E, ν x) ^ 2 * ∑ x : E, μ x ^ 2 := by
  sorry


theorem counting_doubling_energy_drop {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1) :
    let A := ∑ x : E, μ x ^ 2
    let B := ∑ x : E, countingConvolution μ μ x ^ 2
    1 ≤ A / B ∧
      Real.log ((Fintype.card E : ℝ) * B) =
        Real.log ((Fintype.card E : ℝ) * A) - Real.log (A / B) := by
  sorry


theorem dyadic_convolution_energy_of_flattening {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (a B : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hB : 0 ≤ B)
    (hflatten : ∀ m : ℕ, 0 < m →
      a * Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ m x ^ 2) - B ≤
        Real.log ((∑ x : E, countingConvolutionPower μ m x ^ 2) /
          (∑ x : E, countingConvolutionPower μ (2 * m) x ^ 2))) (k : ℕ) :
    Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2) ≤
      Real.exp (-a * k) * Real.log (Fintype.card E) + B / a := by
  sorry


theorem middle_band_convolution_energy {E : Type*} [AddCommGroup E] [Fintype E]
    (μ α β γ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hα : ∀ x, 0 ≤ α x)
    (hβ : ∀ x, 0 ≤ β x) (hγ : ∀ x, 0 ≤ γ x) (hmass : ∑ x, μ x = 1)
    (hdecomp : ∀ x, μ x = α x + β x + γ x) (K : ℝ) (hK : 1 ≤ K)
    (hαsmall : (∑ x : E, α x ^ 2) ≤ (∑ x : E, μ x ^ 2) / (100 * K))
    (hγsmall : (∑ x : E, γ x) ≤ 1 / (100 * K))
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    (∑ x : E, μ x ^ 2) / (10 * K) ≤ ∑ x : E, countingConvolution β β x ^ 2 := by
  sorry


theorem exists_weight_band_with_counting_energy {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1) (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    ∃ S : Finset E, S.Nonempty ∧
      (∀ x ∈ S, A / t ≤ μ x ∧ μ x ≤ A * t) ∧
      (A / t) * (S.card : ℝ) ≤ 1 ∧
      A / (10 * K) ≤ ∑ x : E,
        countingConvolution (fun y => if y ∈ S then μ y else 0)
          (fun y => if y ∈ S then μ y else 0) x ^ 2 ∧
      (S.card : ℝ) ^ 3 ≤ (10 * K * t ^ 7) *
        ∑ x : E, (((S ×ˢ S).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2 := by
  sorry


theorem bsg_subset_of_counting_energy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (A : Finset E) (hA : A.Nonempty) (Q : ℝ) (hQ : 0 < Q)
    (henergy : (A.card : ℝ) ^ 3 ≤
      Q * ∑ x : E, (((A ×ˢ A).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2) :
    ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) / (16 * Q) ≤ (B.card : ℝ) ∧
      ((B + B).card : ℝ) ≤ 2 ^ (14 : ℕ) * Q ^ 6 * B.card := by
  sorry


theorem weighted_subspace_concentration {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    let Q := 10 * K * t ^ 7
    let R := (2 : ℝ) ^ 14 * Q ^ 6
    ∃ H : Submodule (ZMod 2) E,
      1 / (320 * K * Q * R ^ 12 * t ^ 3) ≤ (∑ x : E, if x ∈ H then μ x else 0) ∧
      (Nat.card H : ℝ) ≤ 4 * R ^ 12 * t / A := by
  sorry


theorem weighted_flattening_log_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 ≤ lam)
    (hcoset : ∀ H : Submodule (ZMod 2) E,
      (∑ x : E, if x ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    let Q := 10 * K * t ^ 7
    let R := (2 : ℝ) ^ 14 * Q ^ 6
    lam * Real.log ((Fintype.card E : ℝ) * A) ≤
      Real.log 2 * (b + Real.log (320 * K * Q * R ^ 12 * t ^ 3)) +
        lam * Real.log (4 * R ^ 12 * t) := by
  sorry


theorem weighted_flattening_absolute_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ H : Submodule (ZMod 2) E,
      (∑ x : E, if x ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    lam * Real.log ((Fintype.card E : ℝ) * ∑ x : E, μ x ^ 2) ≤
      b + 120000 * (1 + Real.log K) := by
  sorry


theorem convolutionPower_log_flattening {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (m : ℕ) (hm : 0 < m) :
    (lam / 120000) * Real.log ((Fintype.card E : ℝ) *
      ∑ x : E, countingConvolutionPower μ m x ^ 2) - (b / 120000 + 1) ≤
      Real.log ((∑ x : E, countingConvolutionPower μ m x ^ 2) /
        (∑ x : E, countingConvolutionPower μ (2 * m) x ^ 2)) := by
  sorry


theorem dyadic_convolution_energy_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (k : ℕ) :
    Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2) ≤
      Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) + (b + 120000) / lam := by
  sorry


theorem traceCell_translated_law_coset_mass {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D] [Fintype D.dualCoannihilator]
    (α : Module.Dual (ZMod 2) D) (ε M lam b : ℝ) (hε : ε < 1) (hM : 0 ≤ M)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f B D α).card / B.card - 1| ≤ ε)
    (hbank : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((B.filter (fun v => f v ∈ Q)).card : ℝ) / B.card ≤ M * Real.exp (-lam * j))
    (hbudget : (Fintype.card D : ℝ) / (1 - ε) * M ≤ Real.exp b)
    (a₀ : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f B D α, (u v : E) = f v - a₀)
    (H : Submodule (ZMod 2) D.dualCoannihilator) (a : D.dualCoannihilator) :
    (∑ x : D.dualCoannihilator, if x - a ∈ H then physicalBinaryLaw u (traceCell f B D α) x else 0) ≤
      Real.exp (b - lam * (Module.finrank (ZMod 2) D.dualCoannihilator - Module.finrank (ZMod 2) H : ℕ)) := by
  sorry


theorem physical_even_moment_of_coset_mass {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (lam b : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      ((X.filter (fun v => f v - a ∈ H)).card : ℝ) / X.card ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (k : ℕ) :
    (∑ L : Module.Dual (ZMod 2) E, |binaryFourier f X L| ^ (2 * 2 ^ k)) ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) + (b + 120000) / lam) := by
  sorry


theorem physical_sum_mixing_of_coset_mass {I J V E : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (X : I ⊕ J → Finset V) (hX : ∀ i, (X i).Nonempty) (f : I ⊕ J → V → E)
    (lam b g : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (k : ℕ) (hcard : Fintype.card I = 2 * 2 ^ k)
    (hcoset : ∀ (i : I) (H : Submodule (ZMod 2) E) (a : E),
      (((X (.inl i)).filter (fun v => f (.inl i) v - a ∈ H)).card : ℝ) / (X (.inl i)).card ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |binaryFourier (f (.inr j)) (X (.inr j)) L| ≤ 1 - g) (v : E) :
    |(Fintype.card E : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, {w : V // w ∈ X i}) =>
        ∑ i, f i (x i).val = v)).card : ℝ) /
        (∏ i, ((X i).card : ℝ)) - 1| ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) +
        (b + 120000) / lam - g * Fintype.card J) := by
  sorry


theorem traceCell_translated_even_moment {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (α : Module.Dual (ZMod 2) D) (ε M lam b : ℝ) (hε : ε < 1) (hM : 0 ≤ M)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f B D α).card / B.card - 1| ≤ ε)
    (hbank : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((B.filter (fun v => f v ∈ Q)).card : ℝ) / B.card ≤ M * Real.exp (-lam * j))
    (hbudget : (Fintype.card D : ℝ) / (1 - ε) * M ≤ Real.exp b)
    (a₀ : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f B D α, (u v : E) = f v - a₀) (k : ℕ) :
    (∑ L : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier u (traceCell f B D α) L| ^ (2 * 2 ^ k)) ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card D.dualCoannihilator) +
        (b + 120000) / lam) := by
  sorry


theorem finite_traceCell_lemma {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (f : V → E) (X B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (lam θ e M b : ℝ)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hθ : 16 ≤ θ) (he₀ : 0 ≤ e)
    (heθ : e ≤ Real.exp (-θ)) (helam : e ≤ lam / 2) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hdim : (Fintype.card D : ℝ) ≤ Real.exp (θ / 4))
    (herror : (Fintype.card D : ℝ) * (Real.exp (-θ) + e) ≤ lam / 16)
    (happrox : ∀ L, |binaryFourier f B L - binaryFourier f X L| ≤ e)
    (hgap : ∀ L ≠ 0, |binaryFourier f X L| ≤ 2 * Real.exp (-lam) - 1)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ Real.exp (-θ))
    (hbank : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((B.filter (fun v => f v ∈ Q)).card : ℝ) / B.card ≤ M * Real.exp (-lam * j))
    (hbudget : (Fintype.card D : ℝ) / (1 - (Fintype.card D : ℝ) * (Real.exp (-θ) + e)) * M ≤ Real.exp b) :
    let T := traceCell f B D α
    let W := D.dualCoannihilator
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / B.card - 1| ≤ Real.exp (-θ / 2) ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ Real.exp (-θ / 2)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 → |binaryFourier u T L| ≤ 1 - lam / 4) ∧
        (∀ k : ℕ, (∑ L : Module.Dual (ZMod 2) W, |binaryFourier u T L| ^ (2 * 2 ^ k)) ≤
          Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card W) + (b + 120000) / lam)) := by
  sorry


theorem exists_sqrt_dyadic_energy_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b r : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      (∑ x : E, if x - a ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ))) :
    ∃ k : ℕ, (2 : ℝ) ^ (2 * k) ≤ r ∧ r < 4 * (2 : ℝ) ^ (2 * k) ∧
      Real.log ((Fintype.card E : ℝ) * ∑ x : E, countingConvolutionPower μ (2 ^ k) x ^ 2) ≤
        Real.exp 1 * Real.log (Fintype.card E) * Real.exp (-lam * Real.log r / 240000) +
          (b + 120000) / lam := by
  sorry


theorem exists_dyadic_square_scale (r : ℝ) (hr : 1 ≤ r) :
    ∃ k : ℕ, (2 : ℝ) ^ (2 * k) ≤ r ∧ r < 4 * (2 : ℝ) ^ (2 * k) ∧
      Real.log r / 2 - 1 ≤ (k : ℝ) := by
  sorry


theorem trace_small_error_absorption (θ d e : ℝ) (hθ : 16 ≤ θ) (hd₀ : 0 ≤ d)
    (hd : d ≤ Real.exp (θ / 4)) (he₀ : 0 ≤ e) (he : e ≤ Real.exp (-θ)) :
    let ε := d * (Real.exp (-θ) + e)
    0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ε / (1 - ε) ≤ Real.exp (-θ / 2) := by
  sorry


theorem exists_protected_installation_of_mass_budget {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (u : V → E) (R : V → Module.Dual (ZMod 2) E) (c : V → ZMod 2)
    (banks : ℕ → Finset V) (bits : ℕ → ℕ → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) E)) (hS : 0 ∈ S) (n M : ℕ) (ε : ℕ → ℝ)
    (hbank : ∀ k < n, (banks k).Nonempty)
    (hfiber : ∀ k < n, ∀ L, ((banks k).filter (fun v => R v = L)).card ≤ M)
    (hmass : ∀ k < n, ∀ D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E),
      Module.finrank (ZMod 2) D = k → IsProtected D S →
      ∀ α : Module.Dual (ZMod 2) D,
        |(2 : ℝ) ^ k * (traceCell u (banks k) D α).card / (banks k).card - 1| ≤ ε k)
    (hbudget : ∀ k < n,
      ((M * (2 ^ k * S.card ^ 2) * 2 ^ k : ℕ) : ℝ) < (1 - ε k) * ((banks k).card : ℝ)) :
    ∃ v : Fin n → V, (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => R (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => R (v i)))) S ∧
      (∀ i j : Fin n, i < j → R (v i) (u (v j)) + c (v i) = bits i.val j.val) := by
  sorry


theorem exists_canonical_reserve_embedding {N : ℕ} (G : SimpleGraph (Fin N))
    (X : Finset (Fin N)) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))) :
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    let R := traceLinearForm G U
    ∀ (banks : ℕ → Finset (Fin N)) (S : Finset (Module.Dual (ZMod 2) U)), 0 ∈ S →
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (ε : ℕ → ℝ),
    (∀ k < n, banks k ⊆ X) → (∀ k < n, (banks k).Nonempty) →
    (∀ k < n, ∀ D : Submodule (ZMod 2) (Module.Dual (ZMod 2) U),
      Module.finrank (ZMod 2) D = k → IsProtected D S →
      ∀ α : Module.Dual (ZMod 2) D,
        |(2 : ℝ) ^ k * (traceCell u (banks k) D α).card / (banks k).card - 1| ≤ ε k) →
    (∀ k < n,
      (((2 * reg G) * (2 ^ k * S.card ^ 2) * 2 ^ k : ℕ) : ℝ) <
        (1 - ε k) * ((banks k).card : ℝ)) →
    ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => R (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => R (v i)))) S ∧
      (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j) := by
  sorry


theorem zero_event_mass_le_of_relative_moments {Ω : Type*} [Fintype Ω]
    (μ Z : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (p ε : ℝ) (hp : 0 < p)
    (hfirst : (1 - ε) * p ≤ ∑ x, μ x * Z x)
    (hsecond : (∑ x, μ x * Z x ^ 2) ≤ (1 + ε) * p ^ 2) :
    (∑ x : Ω, if Z x = 0 then μ x else 0) ≤ 3 * ε := by
  sorry


theorem rare_class_mass_le {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (μ : Ω → ℝ) (c : Ω → C) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ x : Ω, if (∑ y : Ω, if c y = c x then μ y else 0) < δ / Fintype.card C
      then μ x else 0) ≤ δ := by
  sorry


theorem finite_ramsey_power_bound {V : Type*} (G : SimpleGraph V) (a b : ℕ)
    (S : Finset V) (hsize : 2 ^ (a + b) ≤ S.card) :
    (∃ T : Finset V, T ⊆ S ∧ T.card = a + 1 ∧ G.IsClique (T : Set V)) ∨
      (∃ T : Finset V, T ⊆ S ∧ T.card = b + 1 ∧ Gᶜ.IsClique (T : Set V)) := by
  sorry


theorem log_order_le_log_four_mul_reg {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) :
    Real.log N ≤ Real.log 4 * reg G := by
  sorry


theorem conditional_sum_fourier_quotient {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → E) (T : I → Module.Dual (ZMod 2) E) (v : E)
    (hfeasible : (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).Nonempty) :
    (∑ x ∈ Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v),
        ∏ i, binarySign (T i (f i (x i)))) /
      (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card =
      (∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : A i, binarySign ((L + T i) (f i x))) / Fintype.card (A i))) /
      ((Fintype.card E : ℝ) *
        (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card /
          Fintype.card (∀ i, A i)) := by
  sorry


theorem row_character_quotient_equiv {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] :
    Nonempty (((I → Module.Dual (ZMod 2) E) ⧸ diagonalRowTests) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E))) := by
  sorry


theorem row_character_quotient_card {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] :
    Nat.card ((I → Module.Dual (ZMod 2) E) ⧸ diagonalRowTests) =
      (Nat.card E) ^ (Fintype.card I - 1) := by
  sorry


theorem conditioned_row_character_quotient_abs {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → E) (v : E) (x₀ : ∀ i, A i)
    (hfeasible : (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).Nonempty)
    (u : (∀ i, A i) → sumZeroRowSpace (I := I) (E := E))
    (hu : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v),
      ∀ i, (u x).val i = f i (x i) - f i (x₀ i)) (T : I → Module.Dual (ZMod 2) E) :
    |binaryFourier u (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)) (rowTestMap T)| =
      |(∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : A i, binarySign ((L + T i) (f i x))) / Fintype.card (A i))) /
        ((Fintype.card E : ℝ) *
          (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card /
            Fintype.card (∀ i, A i))| := by
  sorry


theorem majority_frequency_product_bound {I J K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Fintype K] (a : I → K → ℝ) (b : J → K → ℝ) (χ : K → ℝ)
    (G : Finset K) (δ M : ℝ) (hδ : 0 ≤ δ) (hχ : ∀ k, |χ k| ≤ 1)
    (hb : ∀ j k, |b j k| ≤ 1)
    (hminor : ∀ k ∈ G, ∀ j, |b j k| ≤ δ)
    (hmajor : ∀ k ∉ G, ∀ i, |a i k| ≤ δ)
    (hmoment : ∀ i, ∑ k : K, |a i k| ^ Fintype.card I ≤ M) :
    |∑ k : K, χ k * (∏ i, a i k) * (∏ j, b j k)| ≤
      M * δ ^ Fintype.card J + Fintype.card K * δ ^ Fintype.card I := by
  sorry


theorem spectral_coset_product_bound {I J B E : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] (φ : B →ₗ[ZMod 2] E) (S : Finset E)
    (T : Submodule (ZMod 2) B) (hT : ∀ x, φ x ∈ S + S → x ∈ T)
    (v : B) (x : I → B) (y : J → B) (hx : ∀ i, x i - v ∈ T) (hy : ∀ j, y j - v ∉ T)
    (a : I → E → ℝ) (b : J → E → ℝ) (χ : E → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (hb : ∀ j ξ, |b j ξ| ≤ 1)
    (hasmall : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ) (hbsmall : ∀ j ξ, ξ ∉ S → |b j ξ| ≤ δ)
    (hmoment : ∀ i, ∑ ξ : E, |a i ξ| ^ Fintype.card I ≤ M) :
    |∑ ξ : E, χ ξ * (∏ i, a i (ξ + φ (x i))) * (∏ j, b j (ξ + φ (y j)))| ≤
      M * δ ^ Fintype.card J + Fintype.card E * δ ^ Fintype.card I := by
  sorry


theorem no_majority_frequency_product_bound {I B E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] (φ : B →ₗ[ZMod 2] E) (S : Finset E)
    (T : Submodule (ZMod 2) B) (hT : ∀ x, φ x ∈ S + S → x ∈ T) (x : I → B)
    (hmajor : ∀ v : B, (Finset.univ.filter (fun i : I => x i - v ∈ T)).card ≤ Fintype.card I / 2)
    (a : I → E → ℝ) (χ : E → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmall : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ) :
    |∑ ξ : E, χ ξ * ∏ i, a i (ξ + φ (x i))| ≤
      Fintype.card E * δ ^ (Fintype.card I - Fintype.card I / 2) := by
  sorry


theorem fourier_atom_error_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (hmass : ∑ x, μ x = 1) (v : E) :
    |(Fintype.card E : ℝ) * μ v - 1| ≤
      ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0,
        |∑ x : E, μ x * binarySign (L x)| := by
  sorry


theorem physical_shifted_higher_moment {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (lam b : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ (H : Submodule (ZMod 2) E) (a : E),
      ((X.filter (fun v => f v - a ∈ H)).card : ℝ) / X.card ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (k p : ℕ) (hp : 2 * 2 ^ k ≤ p) (t : Module.Dual (ZMod 2) E) :
    (∑ L : Module.Dual (ZMod 2) E, |binaryFourier f X (L + t)| ^ p) ≤
      Real.exp (Real.exp (-lam * k / 120000) * Real.log (Fintype.card E) + (b + 120000) / lam) := by
  sorry


theorem traceCell_intrinsic_spectrum_card_le {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (δ η : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (hη : (Fintype.card D : ℝ) * δ / (1 - (Fintype.card D : ℝ) * δ) < η)
    (a : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f X D α, (u v : E) = f v - a) :
    (binarySpectrum u (traceCell f X D α) η).card ≤ S.card := by
  sorry


theorem exists_uniform_graph_fourier_banks_large_constant (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ z₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 16 ≤ C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F →
        ∀ {C : Type*} [Fintype C] [Nonempty C],
        (Fintype.card C : ℝ) ≤ (Real.log N) ^ a₀ →
        (let lam := c₀ / F
         let θ := lam * Real.log N * Real.exp (-C₁ * F ^ 2)
         ∃ (X : Finset (Fin N)) (a : LabelSpace G)
           (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
           X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
           (∀ v : Fin N, vertexLabel G v ∈
             affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))) ↔ v ∈ X) ∧
           (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
            let u := recenteredLabels (vertexLabel G) X a ha
            Module.finrank (ZMod 2) U ≤ binaryRank G ∧
            (∀ (Q : AffineSubspace (ZMod 2) U) (j : ℕ),
              j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
              ((X.filter (fun v => u v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j)) ∧
            (∀ L : Module.Dual (ZMod 2) U, L ≠ 0 →
              |binaryFourier u X L| ≤ 2 * Real.exp (-lam) - 1) ∧
            (∀ L : Module.Dual (ZMod 2) U,
              (X.filter (fun y => traceLinearForm G U y = L)).card ≤ 2 * reg G) ∧
            ((binarySpectrum u X (Real.exp (-θ))).card : ℝ) ≤ Real.exp (κ * Real.log N) ∧
            ∃ B : C → Finset (Fin N),
              (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
              (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
              (∀ i, (B i).Nonempty ∧
                |((B i).card : ℝ) - X.card / Fintype.card C| ≤
                  (Real.exp (-Real.log N / 10) / 4) * X.card / Fintype.card C ∧
                (X.card : ℝ) ≤ 2 * Fintype.card C * (B i).card ∧
                ∀ L : Module.Dual (ZMod 2) U,
                  |binaryFourier u (B i) L - binaryFourier u X L| ≤ Real.exp (-Real.log N / 10)))) := by
  sorry


theorem eventually_uniform_theta_bounds (c₀ C₁ : ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1 / 10)
    (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
      Real.exp ((19 / 20 : ℝ) * Real.log z) ≤ (c₀ / F) * z * Real.exp (-C₁ * F ^ 2) ∧
        (c₀ / F) * z * Real.exp (-C₁ * F ^ 2) ≤ z / 100 := by
  sorry


theorem refinement_depth_bound (C u z r : ℝ) (s : ℕ) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hnode : Real.exp (-C * r * Real.log r) *
      Real.exp (-(10 * Real.log r + u * z / 8)) ^ s ≤ Real.exp (-u * z * s)) :
    (s : ℝ) ≤ (2 * C * r * Real.log r) / (u * z) := by
  sorry


theorem trace_conditioning_budget (n : ℕ) (P ε : ℝ) (hP : 1 ≤ P) (hε : ε ≤ 1 / 2) :
    0 ≤ (n : ℝ) + Real.log (4 * P) ∧
      (2 : ℝ) ^ n / (1 - ε) * (2 * P) ≤ Real.exp ((n : ℝ) + Real.log (4 * P)) := by
  sorry


theorem trace_budgets_of_finite_bounds (c₀ F z θ : ℝ) (n : ℕ) (hc₀ : 0 < c₀)
    (hF : 1 ≤ F) (hFz : F ≤ z) (hz : 0 < z) (hzC : 16 / c₀ ≤ z)
    (hθ : 16 ≤ θ) (hθlog : 4 * Real.log z ≤ θ) (hθz : θ ≤ z / 100)
    (hn : (n : ℝ) ≤ θ / 4) :
    Real.exp (-z / 10) ≤ Real.exp (-θ) ∧ (2 : ℝ) ^ n ≤ Real.exp (θ / 4) ∧
      (2 : ℝ) ^ n * (Real.exp (-θ) + Real.exp (-z / 10)) ≤ (c₀ / F) / 16 ∧
      Real.exp (-z / 10) ≤ (c₀ / F) / 2 := by
  sorry


theorem eventually_uniform_trace_budgets (c₀ C₁ : ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1 / 10) (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
      ∀ n : ℕ, (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) →
      let θ := (c₀ / F) * z * Real.exp (-C₁ * F ^ 2)
      16 ≤ θ ∧ 0 < c₀ / F ∧ c₀ / F ≤ 1 ∧
        Real.exp (-z / 10) ≤ Real.exp (-θ) ∧
        (2 : ℝ) ^ n ≤ Real.exp (θ / 4) ∧
        (2 : ℝ) ^ n * (Real.exp (-θ) + Real.exp (-z / 10)) ≤ (c₀ / F) / 16 ∧
        Real.exp (-z / 10) ≤ (c₀ / F) / 2 := by
  sorry


theorem eventually_uniform_traceCell_lemma (c₀ C₁ : ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1 / 10) (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
    ∀ {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
      [FiniteDimensional (ZMod 2) E] (f : V → E) (X B : Finset V),
    X.Nonempty → B.Nonempty → B ⊆ X →
    ∀ (P : ℝ), 1 ≤ P → (X.card : ℝ) ≤ 2 * P * B.card →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
      [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
    (Module.finrank (ZMod 2) D : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) →
    ∀ (S : Finset (Module.Dual (ZMod 2) E)), IsProtected D S → 0 ∈ S →
    ∀ (α : Module.Dual (ZMod 2) D),
    (∀ L, |binaryFourier f B L - binaryFourier f X L| ≤ Real.exp (-z / 10)) →
    (∀ L ≠ 0, |binaryFourier f X L| ≤ 2 * Real.exp (-(c₀ / F)) - 1) →
    (∀ L ∉ S, |binaryFourier f X L| ≤
      Real.exp (-(c₀ / F * z * Real.exp (-C₁ * F ^ 2)))) →
    (∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-(c₀ / F) * j)) →
    let θ := c₀ / F * z * Real.exp (-C₁ * F ^ 2)
    let T := traceCell f B D α
    let W := D.dualCoannihilator
    let b := (Module.finrank (ZMod 2) D : ℝ) + Real.log (4 * P)
    ∃ v₀ ∈ T,
      |(Fintype.card D : ℝ) * T.card / B.card - 1| ≤ Real.exp (-θ / 2) ∧
      affineSpan (ZMod 2) (f '' (T : Set V)) = AffineSubspace.mk' (f v₀) W ∧
      (∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L + h.val ∉ S) →
        |binaryFourier f T L| ≤ Real.exp (-θ / 2)) ∧
      ∃ u : V → W, (∀ v ∈ T, (u v : E) = f v - f v₀) ∧
        (∀ L : Module.Dual (ZMod 2) W, L ≠ 0 → |binaryFourier u T L| ≤ 1 - (c₀ / F) / 4) ∧
        (∀ k : ℕ, (∑ L : Module.Dual (ZMod 2) W, |binaryFourier u T L| ^ (2 * 2 ^ k)) ≤
          Real.exp (Real.exp (-(c₀ / F) * k / 120000) * Real.log (Fintype.card W) +
            (b + 120000) / (c₀ / F))) := by
  sorry


theorem eventually_uniform_reserve_budget (a : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ (r s P B ε : ℝ) (k : ℕ),
      0 ≤ r → r ≤ z ^ 2 → 0 ≤ s → s ≤ Real.exp (z / 10) →
      0 < P → P ≤ z ^ a → Real.exp ((9 / 10 : ℝ) * z) ≤ 2 * P * B →
      (k : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) → ε ≤ 1 / 2 →
      (2 * r) * ((2 : ℝ) ^ k * s ^ 2) * (2 : ℝ) ^ k < (1 - ε) * B := by
  sorry


theorem eventually_uniform_canonical_reserve (a₀ : ℕ) (c₀ C₁ : ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1 / 10) (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
    ∀ (N : ℕ) (G : SimpleGraph (Fin N)), (reg G : ℝ) ≤ z ^ 2 →
    ∀ (X : Finset (Fin N)) (a : LabelSpace G)
      (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    let θ := c₀ / F * z * Real.exp (-C₁ * F ^ 2)
    ∀ (S : Finset (Module.Dual (ZMod 2) U)), 0 ∈ S →
      (S.card : ℝ) ≤ Real.exp (z / 10) →
      (∀ L ∉ S, |binaryFourier u X L| ≤ Real.exp (-θ)) →
    ∀ (P : ℝ), 0 < P → P ≤ z ^ a₀ →
    ∀ (banks : ℕ → Finset (Fin N)) (n : ℕ) (H : SimpleGraph (Fin n)),
      (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) →
      (∀ k < n, banks k ⊆ X) → (∀ k < n, (banks k).Nonempty) →
      (∀ k < n, Real.exp ((9 / 10 : ℝ) * z) ≤ 2 * P * (banks k).card) →
      (∀ k < n, ∀ L,
        |binaryFourier u (banks k) L - binaryFourier u X L| ≤ Real.exp (-z / 10)) →
    ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
      (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j) := by
  sorry


theorem exists_uniform_graph_reserve (a₀ : ℕ) (c₀ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) :
    ∃ C₁ z₀ : ℝ, 16 ≤ C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F → (reg G : ℝ) ≤ (Real.log N) ^ 2 →
        ∀ {C : Type*} [Fintype C] [Nonempty C],
        (Fintype.card C : ℝ) ≤ (Real.log N) ^ a₀ →
        ∃ (X : Finset (Fin N)) (a : LabelSpace G)
          (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
          X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
          (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
           let u := recenteredLabels (vertexLabel G) X a ha
           let S := binarySpectrum u X
             (Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₁ * F ^ 2))))
           ∃ B : C → Finset (Fin N),
             (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
             (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧ (∀ i, (B i).Nonempty) ∧
             ∀ (n : ℕ), (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log (Real.log N)) →
             ∀ (ρ : Fin n → C) (H : SimpleGraph (Fin n)),
             ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ B (ρ i)) ∧
               LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
               IsProtected (Submodule.span (ZMod 2)
                 (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
               (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j)) := by
  sorry


theorem cubic_regime_of_small_root_cutoff (F c z : ℝ) (hF : 0 ≤ F)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hz : 1 ≤ z)
    (hcut : F ≤ c * (Real.log z) ^ (1 / 3 : ℝ)) : F ^ 3 ≤ Real.log z := by
  sorry


theorem regular_order_square_of_contradiction_bound (r z b F : ℝ)
    (hz : 1 ≤ z) (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hF : 1 ≤ F)
    (hr : r ≤ z ^ (1 + b / F)) : r ≤ z ^ (2 : ℕ) := by
  sorry


theorem degreeOn_eq_comap_degree {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (e : Fin s.card ≃ {x // x ∈ s}) (v : Fin s.card) :
    degreeOn G s (e v).val = (G.comap (fun i => (e i).val)).degree v := by
  sorry


theorem reg_comap_le {M N : ℕ} (G : SimpleGraph (Fin N))
    (ι : Fin M → Fin N) (hι : Function.Injective ι) : reg (G.comap ι) ≤ reg G := by
  sorry


theorem binaryRank_comap_eq_rankOn {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (e : Fin s.card ≃ {x // x ∈ s}) :
    binaryRank (G.comap (fun i => (e i).val)) = binaryRankOn G s := by
  sorry


theorem minimum_rank_transfer_parameters (z z' b c F F' : ℝ)
    (hz : 4 ≤ z) (hb : 0 < b) (hb₁ : b ≤ 1) (hc : 0 < c)
    (hlog : 16 * Real.log 2 / b < Real.log z)
    (hF : 1 ≤ F) (hFz : F ≤ z) (hF' : 1 ≤ F') (hFF' : F' ≤ 2 * F)
    (hlower : z - Real.log 2 ≤ z') (hupper : z' ≤ z)
    (hcut : F ≤ (c / 4) * (Real.log z) ^ (1 / 3 : ℝ)) :
    F' ≤ c * (Real.log z') ^ (1 / 3 : ℝ) ∧
      z ^ (1 + (b / 4) / F) < z' ^ (1 + b / F') := by
  sorry


theorem minimum_rank_bound_of_uniform (b c : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (h : UniformBound binaryRank b c) :
    UniformBound minimumBinaryRank (b / 4) (c / 4) := by
  sorry


theorem exponential_moment_of_two_tail_bounds {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (d q₀ : ℕ)
    (hW : ∀ x, W x ≤ d) (t A β p : ℝ) (ht : 0 ≤ t) (hdecay : 1 ≤ β - t)
    (hpositive : (∑ x : Ω, if 0 < W x then μ x else 0) ≤ p)
    (htail : ∀ q : ℕ, q₀ < q →
      (∑ x : Ω, if q ≤ W x then μ x else 0) ≤ Real.exp (A - β * q)) :
    (∑ x : Ω, if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤
      Real.exp (t * q₀) * p + 2 * Real.exp (A - (β - t) * (q₀ + 1 : ℕ)) := by
  sorry


theorem exceptional_exponential_moment_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (d q₀ : ℕ)
    (hW : ∀ x, W x ≤ d) (t A β c z : ℝ) (ht : 0 ≤ t) (hdecay : 1 ≤ β - t)
    (hcz : 8 ≤ c * z) (hcost : t * q₀ ≤ c * z / 4)
    (hcut : A - (β - t) * (q₀ + 1 : ℕ) ≤ -c * z)
    (hpositive : (∑ x : Ω, if 0 < W x then μ x else 0) ≤ Real.exp (-c * z))
    (htail : ∀ q : ℕ, q₀ < q →
      (∑ x : Ω, if q ≤ W x then μ x else 0) ≤ Real.exp (A - β * q)) :
    (∑ x : Ω, if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤
      Real.exp (-c * z / 2) := by
  sorry


theorem candidate_zero_event_bound {R C A : Type*} [Fintype R] [Fintype C] [DecidableEq A]
    (μ : R → ℝ) (ν : C → ℝ) (T : R → C → A) (P : Finset A)
    (hμ : ∀ r, 0 ≤ μ r) (hμmass : ∑ r, μ r = 1)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (good : C → Prop) (p ε η : ℝ) (hp : 0 < p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hη : 0 ≤ η) (hgood : 1 - η ≤ ∑ c : C, if good c then ν c else 0)
    (hfirst : ∀ c, good c → (1 - ε) * p ≤ ∑ r : R, if T r c ∈ P then μ r else 0)
    (hsecond : (∑ c : C, ∑ c' : C, ν c * ν c' *
      (∑ r : R, if T r c ∈ P ∧ T r c' ∈ P then μ r else 0)) ≤ (1 + ε) * (1 + η) * p ^ 2) :
    (∑ r : R, if (∑ c : C, if T r c ∈ P then ν c else 0) = 0 then μ r else 0) ≤
      3 * (ε + η + ε * η) := by
  sorry


theorem candidate_zero_event_of_atom_comparisons {R C A : Type*}
    [Fintype R] [Fintype C] [Fintype A] [DecidableEq A] [Nonempty A]
    (μ : R → ℝ) (ν : C → ℝ) (T : R → C → A) (P : Finset A) (hP : P.Nonempty)
    (hμ : ∀ r, 0 ≤ μ r) (hμmass : ∑ r, μ r = 1)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (good : C → Prop) (Q : C → C → ℝ) (ε η : ℝ)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η)
    (hgood : 1 - η ≤ ∑ c : C, if good c then ν c else 0)
    (hatom₁ : ∀ c, good c → ∀ a ∈ P,
      (1 - ε) / (Fintype.card A : ℝ) ≤ ∑ r : R, if T r c = a then μ r else 0)
    (hatom₂ : ∀ c c' a b,
      (∑ r : R, if T r c = a ∧ T r c' = b then μ r else 0) ≤
        (1 + ε) * Q c c' / (Fintype.card A : ℝ) ^ 2)
    (hQ : (∑ c : C, ∑ c' : C, ν c * ν c' * Q c c') ≤ 1 + η) :
    (∑ r : R, if (∑ c : C, if T r c ∈ P then ν c else 0) = 0 then μ r else 0) ≤
      3 * (ε + η + ε * η) := by
  sorry


theorem exists_dual_word_deletion {I : Type u} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (D : ℕ) :
    ∃ J : Finset I, J.card ≤ Module.finrank (ZMod 2) K * D ∧
      ∀ v ∈ K, (((Finset.univ \ J).filter (fun i => v i ≠ 0)).card ≤ D) →
        ∀ i ∉ J, v i = 0 := by
  sorry


theorem exists_dual_word_deletion_with_complements {I : Type u} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (D : ℕ)
    (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (hlarge : Module.finrank (ZMod 2) K * D < Fintype.card I) :
    ∃ J : Finset I, J.card ≤ Module.finrank (ZMod 2) K * D ∧ J.card < Fintype.card I ∧
      ∀ v ∈ K, (∃ i ∉ J, v i ≠ 0) → (∃ i ∉ J, v i ≠ 1) →
        D < ((Finset.univ \ J).filter (fun i => v i ≠ 0)).card ∧
        D < ((Finset.univ \ J).filter (fun i => v i ≠ 1)).card := by
  sorry


theorem row_test_majority_binary_count {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T]
    (b : ℕ) (hb : b < Fintype.card I) :
    ((Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
      ∃ J : Finset I, J.card = b ∧ ∃ v : Module.Dual (ZMod 2) E,
        ∀ i ∉ J, ψ i - v ∈ T)).image (rowTestMap (I := I) (E := E))).card ≤
      (Fintype.card I).choose b *
        2 ^ (Module.finrank (ZMod 2) T * (Fintype.card I - 1) + Module.finrank (ZMod 2) E * b) := by
  sorry


theorem majority_error_sum_bound (ell a w : ℕ) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2) :
    (∑ j ∈ Finset.range ell, (ell.choose (j + 1) : ℝ) *
      (2 : ℝ) ^ (w * (ell - 1) + a * (j + 1)) * M * δ ^ (j + 1)) ≤
      2 * (2 : ℝ) ^ (w * (ell - 1)) * M * ell * (2 : ℝ) ^ a * δ := by
  sorry


theorem conditioned_incidence_character_quotient_abs {I E F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)] [AddCommGroup F] [Module (ZMod 2) F]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (v : E) (x₀ : ∀ i, X i)
    (hfeasible : (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).Nonempty)
    (u : (∀ i, X i) → sumZeroRowSpace (I := I) (E := E))
    (hu : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (u x).val i = f i (x i) - f i (x₀ i))
    (A : E →ₗ[ZMod 2] F)
    (P : sumZeroRowSpace (I := I) (E := E) →ₗ[ZMod 2] sumZeroRowSpace (I := I) (E := F))
    (hP : ∀ M i, (P M).val i = A (M.val i)) (T : I → Module.Dual (ZMod 2) F) :
    |binaryFourier (fun x => P (u x))
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)) (rowTestMap T)| =
      |(∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : X i, binarySign ((L + (T i).comp A) (f i x))) / Fintype.card (X i))) /
        ((Fintype.card E : ℝ) *
          (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card /
            Fintype.card (∀ i, X i))| := by
  sorry


theorem character_gap_of_sign_reversing_equiv {Ω : Type*} [Fintype Ω]
    (μ χ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hχ : ∀ x, |χ x| ≤ 1) (bad : Ω → Prop) [DecidablePred bad] (σ : Ω ≃ Ω)
    (hμσ : ∀ x, μ (σ x) = μ x)
    (hflip : ∀ x, χ (σ x) = if bad x then -χ x else χ x) :
    |∑ x : Ω, μ x * χ x| ≤ 1 - (∑ x : Ω, if bad x then μ x else 0) := by
  sorry


theorem binary_mask_gap_of_swap_invariant {I : Type*} [Fintype I] [DecidableEq I]
    (μ : (I → ZMod 2) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (v : I → ZMod 2) (i j : I) (hij : i ≠ j) (hvi : v i = 1) (hvj : v j = 0)
    (hμswap : ∀ x, μ (fun k => x (Equiv.swap i j k)) = μ x) :
    |∑ x : I → ZMod 2, μ x * binarySign (∑ k, v k * x k)| ≤
      1 - (∑ x : I → ZMod 2, if x i ≠ x j then μ x else 0) := by
  sorry


theorem rademacher_second_fourth_moments (n : ℕ) (a : Fin n → ℝ) :
    (∑ ε : Fin n → ZMod 2, (∑ i, a i * binarySign (ε i)) ^ 2) =
      (2 : ℝ) ^ n * (∑ i, a i ^ 2) ∧
    (∑ ε : Fin n → ZMod 2, (∑ i, a i * binarySign (ε i)) ^ 4) =
      (2 : ℝ) ^ n * (3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4) := by
  sorry


theorem small_ball_mass_of_second_fourth_moments {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hsecond : 1 ≤ ∑ x, μ x * X x ^ 2)
    (hfourth : (∑ x, μ x * X x ^ 4) ≤ 12) :
    (1 / 48 : ℝ) ≤ ∑ x : Ω, if 1 / 2 ≤ X x ^ 2 then μ x else 0 := by
  sorry


theorem oriented_matching_fourth_moment_le_twelve (n : ℕ)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1)
    (σ : Equiv.Perm (Fin n × ZMod 2)) :
    ((∑ ε : Fin n → ZMod 2,
      (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i)) ^ 4) / (2 : ℝ) ^ n) ≤ 12 := by
  sorry


theorem oriented_matching_second_moment_average (n : ℕ) (hn : 0 < n)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1) (hzero : (∑ i, y i) = 0) :
    ((∑ σ : Equiv.Perm (Fin n × ZMod 2), ∑ ε : Fin n → ZMod 2,
      (∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i)) ^ 2) /
      ((Fintype.card (Equiv.Perm (Fin n × ZMod 2)) : ℝ) * (2 : ℝ) ^ n)) =
        (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) := by
  sorry


theorem oriented_matching_small_ball (n : ℕ) (hn : 0 < n)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1) (hzero : (∑ i, y i) = 0) :
    (1 / 48 : ℝ) ≤
      ((Finset.univ.filter (fun ω : Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2) =>
        1 / 2 ≤ (∑ i : Fin n,
          (y (ω.1 (i, 0)) - y (ω.1 (i, 1))) * binarySign (ω.2 i)) ^ 2)).card : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin n × ZMod 2)) : ℝ) * (2 : ℝ) ^ n) := by
  sorry


theorem oriented_matching_abs_tail (n : ℕ)
    (y : Fin n × ZMod 2 → ℝ) (hy : (∑ i, y i ^ 2) = 1) (ε : ℝ) (hε : 0 ≤ ε) :
    ((Finset.univ.filter (fun ω : Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2) =>
      ε ≤ |∑ i : Fin n, (y (ω.1 (i, 0)) - y (ω.1 (i, 1))) * binarySign (ω.2 i)|)).card : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin n × ZMod 2)) : ℝ) * (2 : ℝ) ^ n) ≤
      2 * Real.exp (-ε ^ 2 / 4) := by
  sorry


theorem exists_oriented_matching_balanced_signs (n : ℕ)
    (σ : Equiv.Perm (Fin n × ZMod 2)) (ε : Fin n → ZMod 2) :
    ∃ v : Fin n × ZMod 2 → ℝ,
      (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) = 0 ∧
      ∀ y : Fin n × ZMod 2 → ℝ,
        (∑ i, v i * y i) =
          ∑ i : Fin n, (y (σ (i, 0)) - y (σ (i, 1))) * binarySign (ε i) := by
  sorry


theorem rademacher_exponential_sum_le (n : ℕ) (a : Fin n → ℝ) (t : ℝ) :
    (∑ ε : Fin n → ZMod 2, Real.exp (t * (∑ i, a i * binarySign (ε i)))) ≤
      (2 : ℝ) ^ n * Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
  sorry


theorem finite_subgaussian_exponential_square {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmgf : ∀ t : ℝ, (∑ x : Ω, μ x * Real.exp (t * X x)) ≤ Real.exp (t ^ 2)) :
    (∑ x : Ω, μ x * Real.exp (X x ^ 2 / 16)) ≤ 3 * Real.exp 1 := by
  sorry


theorem finite_iid_exponential_tail {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (C : ℝ)
    (hmgf : (∑ x : Ω, μ x * Real.exp (Y x)) ≤ C) (N : ℕ) (B : ℝ) :
    (∑ ω : Fin N → Ω, if B ≤ ∑ i, Y (ω i) then ∏ i, μ (ω i) else 0) ≤
      Real.exp (-B) * C ^ N := by
  sorry


theorem finite_iid_absolute_mean_lower_tail {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hsmall : (1 / 48 : ℝ) ≤ ∑ x : Ω, if 1 / 2 ≤ X x ^ 2 then μ x else 0) (N : ℕ) :
    (∑ ω : Fin N → Ω, if (∑ i, |X (ω i)|) ≤ (N : ℝ) / 384
      then ∏ i, μ (ω i) else 0) ≤ Real.exp (-(N : ℝ) / 192) := by
  sorry


theorem finite_iid_square_mean_upper_tail {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmgf : ∀ t : ℝ, (∑ x : Ω, μ x * Real.exp (t * X x)) ≤ Real.exp (t ^ 2)) (N : ℕ) :
    (∑ ω : Fin N → Ω,
      if (16 * (Real.log (3 * Real.exp 1) + 1)) * N ≤ ∑ i, X (ω i) ^ 2
      then ∏ i, μ (ω i) else 0) ≤ Real.exp (-(N : ℝ)) := by
  sorry


theorem exists_empirical_sample_on_finite_family {Ω K : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (Y : K → Ω → ℝ) (S : Finset K)
    (hsmall : ∀ k ∈ S, (1 / 48 : ℝ) ≤ ∑ x : Ω, if 1 / 2 ≤ Y k x ^ 2 then μ x else 0)
    (hmgf : ∀ k ∈ S, ∀ t : ℝ, (∑ x : Ω, μ x * Real.exp (t * Y k x)) ≤ Real.exp (t ^ 2))
    (N : ℕ) (hbudget : (S.card : ℝ) * (2 * Real.exp (-(N : ℝ) / 192)) < 1) :
    ∃ ω : Fin N → Ω, ∀ k ∈ S,
      (N : ℝ) / 384 < ∑ i, |Y k (ω i)| ∧
      (∑ i, Y k (ω i) ^ 2) < (16 * (Real.log (3 * Real.exp 1) + 1)) * N := by
  sorry


theorem finite_net_exponential_union_budget (B : ℝ) (hB : 1 ≤ B)
    (d N : ℕ) (hd : 1 ≤ d)
    (hN : (384 * (Real.log B + 1)) * (d : ℝ) ≤ N) :
    B ^ d * (2 * Real.exp (-(N : ℝ) / 192)) < 1 := by
  sorry


theorem exists_matching_sign_law (n : ℕ) (hn : 0 < n) :
    ∃ (μ : (Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2)) → ℝ)
      (v : (Equiv.Perm (Fin n × ZMod 2) × (Fin n → ZMod 2)) → (Fin n × ZMod 2) → ℝ),
      (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω) = 1 ∧
      (∀ ω i, v ω i = 1 ∨ v ω i = -1) ∧ (∀ ω, (∑ i, v ω i) = 0) ∧
      ∀ y : Fin n × ZMod 2 → ℝ, (∑ i, y i ^ 2) = 1 → (∑ i, y i) = 0 →
        ((1 / 48 : ℝ) ≤ ∑ ω, if 1 / 2 ≤ (∑ i, v ω i * y i) ^ 2 then μ ω else 0) ∧
        (∀ t : ℝ, (∑ ω, μ ω * Real.exp (t * (∑ i, v ω i * y i))) ≤ Real.exp (t ^ 2)) := by
  sorry


theorem exists_linear_size_balanced_sign_family :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (J : ℕ) (v : Fin J → (Fin n × ZMod 2) → ℝ),
        0 < J ∧ (J : ℝ) ≤ C * (2 * n : ℕ) ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ y : Fin n × ZMod 2 → ℝ, (∑ i, y i) = 0 →
          (1 / 768 : ℝ) * J * Real.sqrt (∑ i, y i ^ 2) ≤
            ∑ j, |∑ i, v j i * y i| := by
  sorry


theorem exists_balanced_sign_family :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℝ),
        0 < J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ y : Fin t → ℝ, (∑ i, y i) = 0 →
          c * J * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ j, |∑ i, v j i * y i| := by
  sorry


theorem exists_balanced_sign_family_with_size_bounds :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℝ),
        t ≤ J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ y : Fin t → ℝ, (∑ i, y i) = 0 →
          c * J * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ j, |∑ i, v j i * y i| := by
  sorry


theorem exists_real_balanced_transfer_coefficients (t J : ℕ)
    (v : Fin J → Fin t → ℝ) (hbalance : ∀ j, (∑ i, v j i) = 0)
    (c K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hframe : ∀ y : Fin t → ℝ, (∑ i, y i) = 0 →
      c * J * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ j, |∑ i, v j i * y i|)
    (hradius : M * Real.sqrt (t : ℝ) ≤ K * c * J)
    (u : Fin t → ℝ) (hzero : (∑ i, u i) = 0) (hu : ∀ i, |u i| ≤ M) :
    ∃ a : Fin J → ℝ, (∀ j, |a j| ≤ K) ∧ ∀ i, (∑ j, a j * v j i) = u i := by
  sorry


theorem balanced_transfer_total_capacity (t J : ℕ) (ht : 0 < t)
    (C c M : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hM : 0 ≤ M)
    (hJ : (J : ℝ) ≤ C * t) :
    (J : ℝ) * (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ) ≤
      (C / c) * M * Real.sqrt (t : ℝ) + C * t := by
  sorry


theorem exists_uniform_real_transfer_frame :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℝ),
        t ≤ J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ M : ℝ, 0 ≤ M →
          (J : ℝ) * (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ) ≤
            (C / c) * M * Real.sqrt (t : ℝ) + C * t ∧
          ∀ u : Fin t → ℝ, (∑ i, u i) = 0 → (∀ i, |u i| ≤ M) →
            ∃ a : Fin J → ℝ,
              (∀ j, |a j| ≤ (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ)) ∧
              ∀ i, (∑ j, a j * v j i) = u i := by
  sorry

theorem exists_two_point_integer_rounding (a : ℝ) (K : ℕ) (ha : |a| ≤ (K : ℝ)) :
    ∃ (μ : Bool → ℝ) (r : Bool → ℤ),
      (∀ b, 0 ≤ μ b) ∧ (∑ b, μ b) = 1 ∧ (∑ b, μ b * (r b : ℝ)) = a ∧
      (∀ b, |(r b : ℝ)| ≤ (K : ℝ)) ∧ (∀ b, |(r b : ℝ) - a| ≤ 1) := by
  sorry

theorem finite_independent_bounded_sum_abs_tail {I Ω : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty I]
    (μ Z : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hmean : ∀ i, (∑ x, μ i x * Z i x) = 0) (hbound : ∀ i x, |Z i x| ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∑ ω : I → Ω, if ε ≤ |∑ i, Z i (ω i)| then ∏ i, μ i (ω i) else 0) ≤
      2 * Real.exp (-ε ^ 2 / (4 * Fintype.card I)) := by
  sorry

theorem exists_simultaneous_integer_rounding (J t K : ℕ) (hJ : 0 < J)
    (a : Fin J → ℝ) (ha : ∀ j, |a j| ≤ (K : ℝ))
    (v : Fin J → Fin t → ℝ) (hv : ∀ j i, |v j i| ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hbudget : 2 * (t : ℝ) * Real.exp (-τ ^ 2 / (4 * J)) < 1) :
    ∃ z : Fin J → ℤ, (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧
      ∀ i, |∑ j, ((z j : ℝ) - a j) * v j i| < τ := by
  sorry

theorem exists_bounded_integer_transfer_residual (J t K : ℕ) (hJ : 0 < J)
    (v : Fin J → Fin t → ℤ) (hbalance : ∀ j, (∑ i, v j i) = 0)
    (hv : ∀ j i, |(v j i : ℝ)| ≤ 1) (u : Fin t → ℤ) (hzero : (∑ i, u i) = 0)
    (a : Fin J → ℝ) (ha : ∀ j, |a j| ≤ (K : ℝ))
    (hrep : ∀ i, (∑ j, a j * (v j i : ℝ)) = (u i : ℝ)) :
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
    ∃ (z : Fin J → ℤ) (e : Fin t → ℤ),
      (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧ (∑ i, e i) = 0 ∧
      (∀ i, |(e i : ℝ)| ≤ (H : ℝ)) ∧
      ∀ i, u i = (∑ j, z j * v j i) + e i := by
  sorry

theorem exists_dense_sparse_integer_transfers (J t K : ℕ) (hJ : 0 < J)
    (v : Fin J → Fin (t + 1) → ℤ) (hbalance : ∀ j, (∑ i, v j i) = 0)
    (hv : ∀ j i, |(v j i : ℝ)| ≤ 1) (u : Fin (t + 1) → ℤ) (hzero : (∑ i, u i) = 0)
    (a : Fin J → ℝ) (ha : ∀ j, |a j| ≤ (K : ℝ))
    (hrep : ∀ i, (∑ j, a j * (v j i : ℝ)) = (u i : ℝ)) :
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t + 1 : ℕ) + 4))⌉₊
    ∃ (z : Fin J → ℤ) (b : Fin t → ℤ),
      (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧ (∀ i, |(b i : ℝ)| ≤ (H : ℝ)) ∧
      u = (∑ j, z j • v j) + ∑ i : Fin t, b i •
        (Pi.single i.castSucc (1 : ℤ) - Pi.single (Fin.last t) 1) := by
  sorry

theorem exists_uniform_integer_transfer_frame :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℤ),
        t ≤ J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ M : ℝ, 0 ≤ M →
          let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
          let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
          (J : ℝ) * K ≤ (C / c) * M * Real.sqrt (t : ℝ) + C * t ∧
          ∀ u : Fin t → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
            ∃ (z : Fin J → ℤ) (e : Fin t → ℤ),
              (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧ (∑ i, e i) = 0 ∧
              (∀ i, |(e i : ℝ)| ≤ (H : ℝ)) ∧
              ∀ i, u i = (∑ j, z j * v j i) + e i := by
  sorry

theorem integer_transfer_total_capacity_bound (t J : ℕ) (ht : 0 < t)
    (C c M : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hM : (t : ℝ) ≤ M)
    (hML : (t : ℝ) * Real.sqrt (Real.log (4 * (t : ℝ) + 4)) ≤ M)
    (hJ : (J : ℝ) ≤ C * t) :
    let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
    (J : ℝ) * K + (t : ℝ) * H ≤
      (C / c + 2 * Real.sqrt C + C + 1) * M * Real.sqrt (t : ℝ) := by
  sorry

theorem integer_transfer_reserve_size_bound (t J : ℕ) (ht : 0 < t)
    (C c M : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hM : (t : ℝ) ≤ M)
    (hML : (t : ℝ) * Real.sqrt (Real.log (4 * (t : ℝ) + 4)) ≤ M)
    (hJ : (J : ℝ) ≤ C * t) :
    let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
    (2 * (J * K + (t - 1) * H) : ℕ) ≤
      2 * (C / c + 2 * Real.sqrt C + C + 1) * M * Real.sqrt (t : ℝ) := by
  sorry

theorem exists_transfer_direction_partition {I : Type*} [Fintype I] [DecidableEq I]
    (heven : Even (Fintype.card I)) (v : I → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (hzero : ∑ i, v i = 0) :
    ∃ A B : Bool → Finset I,
      (∀ b, (A b).card = Fintype.card I / 2 ∧ (B b).card = Fintype.card I / 2) ∧
      (∀ b i, (if i ∈ A b then (1 : ℤ) else 0) - (if i ∈ B b then 1 else 0) = v i) ∧
      ∀ i, (if i ∈ B false then (1 : ℤ) else 0) + (if i ∈ A true then 1 else 0) = 1 := by
  sorry

theorem exists_two_pair_transfer_graph {I O : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (heven : Even (Fintype.card I)) (v : I → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (hzero : ∑ i, v i = 0)
    (R : Bool → Finset O) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ (Bool × Bool)),
      (∀ b a, G.degree (Sum.inr (b, a)) = Fintype.card I / 2 + (R b).card) ∧
      (∀ x y : Bool × Bool, ¬G.Adj (Sum.inr x) (Sum.inr y)) ∧
      (∀ s : Bool → Bool, ∀ o : O,
        (∑ b : Bool, if G.Adj (Sum.inl (Sum.inr o)) (Sum.inr (b, s b)) then (1 : ℤ) else 0) =
        ∑ b : Bool, if o ∈ R b then (1 : ℤ) else 0) ∧
      (∀ i : I,
        (∑ b : Bool, if G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (b, b)) then (1 : ℤ) else 0) = 1) ∧
      ∀ q : ℤ, (q = -1 ∨ q = 0 ∨ q = 1) → ∃ s : Bool → Bool,
        ∀ i : I,
          (∑ b : Bool, if G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (b, s b)) then (1 : ℤ) else 0) - 1 =
          q * v i := by
  sorry

theorem exists_signed_binary_panel_total (k m : ℕ) (z : ℤ)
    (hz : |z| ≤ (m * 2 ^ k : ℕ)) :
    ∃ (a : Fin k → ℤ) (b : Fin m → ℤ),
      (∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) ∧
      (∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) ∧
      z = (∑ i, a i * (2 : ℤ) ^ (i : ℕ)) + (∑ i, b i) * (2 : ℤ) ^ k := by
  sorry

theorem cyclic_prefix_load (t n : ℕ) (ht : 0 < t) (i : Fin t) :
    (∑ k : Fin n, if (k : ℕ) % t = (i : ℕ) then (1 : ℕ) else 0) =
      n / t + if (i : ℕ) < n % t then 1 else 0 := by
  sorry

theorem cyclic_interval_injective (t ℓ offset : ℕ) (ht : 0 < t) (hℓ : ℓ ≤ t) :
    Function.Injective (fun i : Fin ℓ => (offset + (i : ℕ)) % t) := by
  sorry

theorem cyclic_interval_load_discrepancy (t n offset : ℕ) (ht : 0 < t) (i : Fin t) :
    abs ((∑ k : Fin n, if (offset + (k : ℕ)) % t = (i : ℕ) then (1 : ℕ) else 0 : ℕ) -
      (n : ℝ) / t) ≤ 1 := by
  sorry

theorem exists_balanced_row_sets (t m : ℕ) (ht : 0 < t)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t) :
    ∃ R : Fin m → Finset (Fin t), (∀ i, (R i).card = d i) ∧ ∀ c : Fin t,
      abs ((∑ i, if c ∈ R i then (1 : ℕ) else 0 : ℕ) -
        (∑ i, (d i : ℝ)) / t) ≤ 1 := by
  sorry

theorem exists_balanced_power_two_factors (k j : ℕ) (hj : j ≤ 2 * k) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ≤ 2 ^ k ∧ q ≤ 2 ^ k ∧
      p * q = 2 ^ j ∧ p ≤ q ∧ q ≤ 2 * p := by
  sorry

theorem lower_binary_panel_side_sum (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k), (2 ^ (j / 2) + 2 ^ (j - j / 2))) = 5 * (2 ^ k - 1) := by
  sorry

theorem binary_panel_size_bound (t k : ℕ) (ht : 0 < t) (M : ℝ) (hM : 0 ≤ M)
    (hLlow : (t : ℝ) / 16 ≤ (2 : ℝ) ^ k)
    (hLhigh : (2 : ℝ) ^ k ≤ (t : ℝ) / 8) :
    let L := (2 : ℝ) ^ k
    let m := ⌈(t : ℝ) * M / (2 * L ^ 2)⌉₊
    2 * (5 * (L - 1)) + 4 * L * m ≤ 32 * M + 2 * t := by
  sorry

theorem exists_balanced_panel_neighborhoods (t p q : ℕ) (ht : 0 < t)
    (hp : p ≤ t) (hq : q ≤ t) :
    ∃ C : Fin p ⊕ Fin q → Finset (Fin t),
      (∀ i : Fin p, (C (Sum.inl i)).card = q) ∧
      (∀ i : Fin q, (C (Sum.inr i)).card = p) ∧
      ∀ c : Fin t,
        abs ((∑ s : Fin p ⊕ Fin q, if c ∈ C s then (1 : ℕ) else 0 : ℕ) -
          (2 * (p : ℝ) * q) / t) ≤ 1 := by
  sorry

theorem exists_panel_graph {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (p q d : ℕ) (hp : p ≤ d) (hq : q ≤ d)
    (C : Fin p ⊕ Fin q → Finset I)
    (hCp : ∀ i : Fin p, (C (Sum.inl i)).card = q)
    (hCq : ∀ i : Fin q, (C (Sum.inr i)).card = p)
    (R : Fin p ⊕ Fin q → Finset O)
    (hRp : ∀ i : Fin p, (R (Sum.inl i)).card = d - q)
    (hRq : ∀ i : Fin q, (R (Sum.inr i)).card = d - p) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ (Bool × (Fin p ⊕ Fin q))),
      (∀ b s, G.degree (Sum.inr (b, s)) = d) ∧
      (∀ i : I, ∀ s, ¬G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (false, s))) ∧
      (∀ i : I, ∀ s, G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (true, s)) ↔ i ∈ C s) ∧
      (∀ o : O, ∀ b s, G.Adj (Sum.inl (Sum.inr o)) (Sum.inr (b, s)) ↔ o ∈ R s) ∧
      (∀ s u, ¬G.Adj (Sum.inr (true, s)) (Sum.inr (true, u))) ∧
      (∀ s u, ¬G.Adj (Sum.inr (false, s)) (Sum.inr (true, u))) ∧
      (∀ i : Fin p, ∀ j : Fin q, G.Adj (Sum.inr (false, Sum.inl i)) (Sum.inr (false, Sum.inr j))) ∧
      (∀ i j : Fin p, ¬G.Adj (Sum.inr (false, Sum.inl i)) (Sum.inr (false, Sum.inl j))) ∧
      (∀ i j : Fin q, ¬G.Adj (Sum.inr (false, Sum.inr i)) (Sum.inr (false, Sum.inr j))) := by
  sorry

theorem exists_panel_total_correction (k m t : ℕ)
    (ℓ : Fin k ⊕ Fin m → Fin t → ℤ)
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2 * (2 : ℤ) ^ (j : ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2 * (2 : ℤ) ^ k)
    (hℓ : ∀ j i, |(ℓ j i : ℝ) - (∑ a, (ℓ j a : ℝ)) / t| ≤ 1)
    (z : ℤ) (hz : |z| ≤ (m * 2 ^ k : ℕ)) :
    ∃ (δ : Fin k ⊕ Fin m → ℤ) (w : Fin t → ℤ),
      (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) ∧
      (∀ i, w i = ∑ j, δ j * ℓ j i) ∧
      (∑ i, w i) = 2 * z ∧
      ∀ i, |(w i : ℝ) - (2 * (z : ℝ)) / t| ≤ (k : ℝ) + m := by
  sorry

theorem panel_residual_three_mul_bound (t : ℕ) (ht : 0 < t) (u w : Fin t → ℤ)
    (hsum : (∑ i, w i) = ∑ i, u i) (M E : ℝ)
    (hu : ∀ i, |(u i : ℝ)| ≤ M)
    (hw : ∀ i, |(w i : ℝ) - (∑ k, (u k : ℝ)) / t| ≤ E) (hE : E ≤ M) :
    (∑ i, (u i - w i)) = 0 ∧ ∀ i, |((u i - w i : ℤ) : ℝ)| ≤ 3 * M := by
  sorry

theorem exists_nat_parity_rounding (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    ∃ n : ℕ, Even (k + n) ∧ |(n : ℝ) - x| ≤ 1 := by
  sorry

theorem reserve_nominal_center_rounding_bound (h t s b β p q d : ℝ) (hh : 0 < h)
    (hroot : (h - s - b - p) * ((h + t - 1) / 2 + s / 2 + β + p) -
      h * ((h + t - 1) / 2) + s * t / 2 + 2 * t * β + p * t = 0)
    (hpq : |q - p| ≤ 1)
    (hd : |d - ((h + t - 1) / 2 + s / 2 + β + q)| ≤ 1)
    (hS₀ : 0 ≤ s + b + q) (hS : s + b + q ≤ h) :
    |((h + t - 1) / 2 + ((s + b + q) * d - s * t / 2 - 2 * t * β - q * t) / h) - d| ≤
      (|h - s - b - ((h + t - 1) / 2 + s / 2 + β) + t| + 2 * |p| + 1) / h + 1 := by
  sorry

theorem exists_even_reserve_calibration (h t s b : ℕ) (hh : 16 ≤ h)
    (ht : (t : ℝ) ≤ (h : ℝ) / 4)
    (hsmall : (s : ℝ) + b ≤ (h : ℝ) / 1000)
    (β : ℝ) (hβ₀ : 0 ≤ β) (hβ : β ≤ (b : ℝ) / 16) :
    ∃ p₀ d : ℕ, Even (h + t + s + b + p₀) ∧ Even d ∧ t ≤ d ∧ d ≤ h ∧
      (p₀ : ℝ) ≤ 4 * (s : ℝ) ^ 2 / h + 16 * b + 1 ∧
      |(d : ℝ) - (((h : ℝ) + t - 1) / 2 + (s : ℝ) / 2 + β + p₀)| ≤ 1 ∧
      |(((h : ℝ) + t - 1) / 2 +
        (((s : ℝ) + b + p₀) * d - (s : ℝ) * t / 2 - 2 * t * β - (p₀ : ℝ) * t) / h) - d| ≤ 2 := by
  sorry

theorem exists_all_rows_compatible_completion {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (U : Set V)
    (hUS : ∀ u ∈ U, u ∉ S) (hcover : ∀ u, u ∈ S ∨ u ∈ U)
    (a : V → V) (ha : ∀ u ∈ U, a u ∈ S)
    (hselected : ∀ u ∈ S, (∑ v ∈ S, G.adjMatrix (ZMod 2) u v) = 0)
    (P : Finset V → Prop)
    (hP : ∀ T, P T → ∀ u ∈ U, ¬(u ∈ T ∧ a u ∈ T)) :
    ∃ H : SimpleGraph V,
      (∀ u, (∑ v ∈ S, H.adjMatrix (ZMod 2) u v) = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, H.Adj u v ↔ G.Adj u v) ∧
      ∀ T, P T → ∀ u ∈ T, ∀ v ∈ T, H.Adj u v ↔ G.Adj u v := by
  sorry

theorem protected_trace_sum_mem_coannihilator {R I E : Type*} [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (L : R → Module.Dual (ZMod 2) E) (x : I → E) (w : E)
    (hrows : ∀ r, (∑ i, L r (x i)) + L r w = 0) :
    ((∑ i, x i) + w) ∈ (Submodule.span (ZMod 2) (Set.range L)).dualCoannihilator := by
  sorry

theorem finite_conditional_density_comparison {Ω : Type*} [Fintype Ω]
    (μ f : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (hf : ∀ x, (1 - ε) * c ≤ f x ∧ f x ≤ (1 + ε) * c) :
    let Z := ∑ x, μ x * f x
    0 < Z ∧ (∑ x, μ x * f x / Z) = 1 ∧
      ∀ x, (1 - 4 * ε) * μ x ≤ μ x * f x / Z ∧
        μ x * f x / Z ≤ (1 + 4 * ε) * μ x := by
  sorry

theorem finite_event_mass_of_density_bound {Ω : Type*} [Fintype Ω]
    (μ ν : Ω → ℝ) (C : ℝ) (h : ∀ x, ν x ≤ C * μ x)
    (P : Ω → Prop) [DecidablePred P] :
    (∑ x, if P x then ν x else 0) ≤ C * ∑ x, if P x then μ x else 0 := by
  sorry

theorem finite_product_coordinate_atom_bound {I Ω A : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq A]
    (μ : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (f : I → Ω → A)
    (p : I → ℝ) (hbound : ∀ i a, (∑ x : Ω, if f i x = a then μ i x else 0) ≤ p i)
    (a : I → A) :
    (∑ ω : I → Ω, if ∀ i, f i (ω i) = a i then ∏ i, μ i (ω i) else 0) ≤ ∏ i, p i := by
  sorry

theorem independent_pivot_constraint_bound {P Q Ω A : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype Ω] [DecidableEq A] [Nonempty A]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ j x, 0 ≤ ν j x)
    (hmass : ∀ j, (∑ x, ν j x) = 1)
    (f : P → Ω → A) (p : P → ℝ)
    (hbound : ∀ i a, (∑ x : Ω, if f i x = a then μ i x else 0) ≤ p i)
    (C : (P → A) → (Q → Ω) → Prop) [DecidablePred (Function.uncurry C)]
    (hunique : ∀ η a b, C a η → C b η → a = b) :
    (∑ η : Q → Ω, (∏ j, ν j (η j)) *
      (∑ ω : P → Ω, if C (fun i => f i (ω i)) η then ∏ i, μ i (ω i) else 0)) ≤ ∏ i, p i := by
  sorry

theorem finite_product_split_event {P Q Ω : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Ω]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ)
    (E : ((P ⊕ Q) → Ω) → Prop) [DecidablePred E] :
    (∑ ω : (P ⊕ Q) → Ω,
      if E ω then ∏ i : P ⊕ Q, Sum.elim μ ν i (ω i) else 0) =
    ∑ η : Q → Ω, (∏ j, ν j (η j)) *
      (∑ ω : P → Ω, if E (Sum.elim ω η) then ∏ i, μ i (ω i) else 0) := by
  sorry

theorem independent_linear_pivot_equations_bound {P Q Ω E : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ j x, 0 ≤ ν j x)
    (hmass : ∀ j, (∑ x, ν j x) = 1)
    (f : P → Ω → E) (p : P → ℝ)
    (hbound : ∀ i a, (∑ x : Ω, if f i x = a then μ i x else 0) ≤ p i)
    (M N : P → P → ZMod 2)
    (hNM : ∀ i j, (∑ k, N i k * M k j) = if i = j then 1 else 0)
    (target : (Q → Ω) → P → E) :
    (∑ ω : (P ⊕ Q) → Ω,
      if (∀ k, (∑ j, M k j • f j (ω (Sum.inl j))) = target (fun j => ω (Sum.inr j)) k)
      then ∏ i : P ⊕ Q, Sum.elim μ ν i (ω i) else 0) ≤ ∏ i, p i := by
  sorry

theorem exists_binary_pivot_columns (s m : ℕ) (M : Matrix (Fin s) (Fin m) (ZMod 2))
    (hrows : LinearIndependent (ZMod 2) M.row) :
    ∃ (ι : Fin s → Fin m) (N : Fin s → Fin s → ZMod 2),
      Function.Injective ι ∧
      ∀ i j, (∑ k : Fin s, N i k * M k (ι j)) = if i = j then 1 else 0 := by
  sorry

theorem joint_binary_linear_equations_exp_probability (s m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u z : ℝ)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (M : Matrix (Fin s) (Fin m) (ZMod 2)) (hrows : LinearIndependent (ZMod 2) M.row)
    (target : Fin s → E) :
    (∑ ω : Fin m → Ω, if (∀ k, (∑ j, M k j • f j (ω j)) = target k)
      then ∏ j, μ j (ω j) else 0) ≤ Real.exp (-u * z * s) := by
  sorry

theorem generic_packet_exception_exp_probability (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (A u z : ℝ)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (B : Finset E) (hB : (B.card : ℝ) ≤ Real.exp A)
    (hbudget : (m : ℝ) * Real.log 2 + A ≤ u * z / 2)
    [DecidablePred (fun ω : Fin m → Ω =>
      ∃ c : Fin m → ZMod 2, c ≠ 0 ∧ (∑ j, c j • f j (ω j)) ∈ B)] :
    (∑ ω : Fin m → Ω,
      if ∃ c : Fin m → ZMod 2, c ≠ 0 ∧ (∑ j, c j • f j (ω j)) ∈ B
      then ∏ j, μ j (ω j) else 0) ≤ Real.exp (-u * z / 2) := by
  sorry

theorem protected_double_sumset_card_bound {E : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup E] [Module (ZMod 2) E]
    (D : Submodule (ZMod 2) E) (S : Finset E) :
    (((D : Set E).toFinset + S + S).card) ≤
      2 ^ Module.finrank (ZMod 2) D * S.card ^ 2 := by
  sorry

theorem registered_linear_class_mass_bound (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [DecidableEq Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (S : Finset (Fin m → Ω)) (g : (Fin m → ZMod 2) → E)
    (hregistered : ∀ ω ∈ S, ∀ c ∈ K, (∑ j, c j • f j (ω j)) = g c) :
    (∑ ω ∈ S, ∏ j, μ j (ω j)) ≤ p ^ Module.finrank (ZMod 2) K := by
  sorry

theorem registered_class_refinement_depth_bound (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [DecidableEq Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (C u z r : ℝ) (hu : 0 < u) (hz : 0 < z)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (S : Finset (Fin m → Ω)) (g : (Fin m → ZMod 2) → E)
    (hregistered : ∀ ω ∈ S, ∀ c ∈ K, (∑ j, c j • f j (ω j)) = g c)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hnode : Real.exp (-C * r * Real.log r) *
      Real.exp (-(10 * Real.log r + u * z / 8)) ^ Module.finrank (ZMod 2) K ≤
        ∑ ω ∈ S, ∏ j, μ j (ω j)) :
    (Module.finrank (ZMod 2) K : ℝ) ≤ (2 * C * r * Real.log r) / (u * z) := by
  sorry

theorem terminal_class_mass_lower_bound (C u z r mass : ℝ) (d : ℕ)
    (hC : 10 ≤ C) (hr : 1 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hdepth : (d : ℝ) ≤ (2 * C * r * Real.log r) / (u * z))
    (hmass : Real.exp (-10 * Real.log r) *
      (Real.exp (-C * r * Real.log r) * Real.exp (-(10 * Real.log r + u * z / 8)) ^ d) ≤ mass) :
    Real.exp (-3 * C * r * Real.log r) ≤ mass := by
  sorry

theorem exists_finite_atom_peeling {Ω C A : Type*} [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : C → Ω → A) (allowed : Set C)
    (α q : ℝ) (hα : 0 < α) (hq : 0 < q) (S : Finset Ω) :
    ∃ (R : Finset Ω) (L : List (C × A × Finset Ω)),
      R ⊆ S ∧ (∀ t ∈ L, t.2.2 ⊆ S) ∧
      L.Pairwise (fun t u => Disjoint t.2.2 u.2.2) ∧
      (∀ t ∈ L, Disjoint R t.2.2) ∧
      (∀ x ∈ S, x ∈ R ∨ ∃ t ∈ L, x ∈ t.2.2) ∧
      (∀ t ∈ L, t.1 ∈ allowed ∧ (∀ x ∈ t.2.2, f t.1 x = t.2.1) ∧
        α * q ≤ ∑ x ∈ t.2.2, μ x) ∧
      ((∑ x ∈ R, μ x) < q ∨
        ∀ c ∈ allowed, ∀ a, (∑ x ∈ R.filter (fun x => f c x = a), μ x) ≤ α * ∑ x ∈ R, μ x) := by
  sorry

theorem registered_atom_child_extension {Ω V E : Type*} [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup E] [Module (ZMod 2) E]
    (F : Ω → V →ₗ[ZMod 2] E) (K : Submodule (ZMod 2) V)
    (S T : Finset Ω) (hT : T ⊆ S) (hTne : T.Nonempty)
    (g : V → E) (hreg : ∀ ω ∈ S, ∀ v ∈ K, F ω v = g v)
    (c : V) (hc : c ∉ K) (a : E) (hfeature : ∀ ω ∈ T, F ω c = a) :
    Module.finrank (ZMod 2) (K ⊔ Submodule.span (ZMod 2) {c} : Submodule (ZMod 2) V) = Module.finrank (ZMod 2) K + 1 ∧
      ∃ g' : V →ₗ[ZMod 2] E, ∀ ω ∈ T, ∀ v ∈ K ⊔ Submodule.span (ZMod 2) {c}, F ω v = g' v := by
  sorry

theorem terminal_constant_combination_registered {Ω C A : Type*} [DecidableEq Ω]
    (μ : Ω → ℝ) (S : Finset Ω) (hmass : 0 < ∑ x ∈ S, μ x)
    (f : C → Ω → A) (K : Set C) (α : ℝ) (hα : α < 1)
    (hflat : ∀ c ∉ K, ∀ a, (∑ x ∈ S.filter (fun x => f c x = a), μ x) ≤ α * ∑ x ∈ S, μ x)
    (c : C) (a : A) (hc : ∀ x ∈ S, f c x = a) : c ∈ K := by
  sorry

theorem generic_combination_protected_image {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E)
    (havoid : ∀ v : V, v ≠ 0 → L v ∉ D) (K : Submodule (ZMod 2) V) :
    Function.Injective L ∧ Disjoint D (K.map L) := by
  sorry

theorem generic_registered_protected_isomorphism {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype E] [DecidableEq E] [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E) (S : Finset E) (hS : 0 ∈ S)
    (hgeneric : ∀ v : V, v ≠ 0 → L v ∉ (D : Set E).toFinset + S + S)
    (K : Submodule (ZMod 2) V) :
    Nonempty (K ≃ₗ[ZMod 2] (K.map L)) ∧ Disjoint D (K.map L) ∧
      Module.finrank (ZMod 2) (K.map L) = Module.finrank (ZMod 2) K := by
  sorry

theorem exists_terminal_registered_subclass {Ω V E : Type*} [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Ω → ℝ) (F : Ω → V →ₗ[ZMod 2] E) (α : ℝ) (hα : 0 < α)
    (K : Submodule (ZMod 2) V) (S : Finset Ω) (g : V →ₗ[ZMod 2] E)
    (hpos : 0 < ∑ x ∈ S, μ x) (hreg : ∀ ω ∈ S, ∀ v ∈ K, F ω v = g v) :
    ∃ (T : Finset Ω) (K' : Submodule (ZMod 2) V) (g' : V →ₗ[ZMod 2] E),
      T ⊆ S ∧ K ≤ K' ∧ (∀ ω ∈ T, ∀ v ∈ K', F ω v = g' v) ∧
      α ^ (Module.finrank (ZMod 2) K' - Module.finrank (ZMod 2) K) *
        (∑ x ∈ S, μ x) ≤ ∑ x ∈ T, μ x ∧
      ∀ c ∉ K', ∀ a, (∑ x ∈ T.filter (fun x => F x c = a), μ x) ≤ α * ∑ x ∈ T, μ x := by
  sorry

theorem finite_terminal_class_peeling {Ω C : Type*} [DecidableEq Ω]
    (μ : Ω → ℝ) (q ℓ : ℝ) (hℓ : 0 < ℓ) (P : C → Finset Ω → Prop) (S : Finset Ω) :
    (∀ A ⊆ S, q ≤ (∑ x ∈ A, μ x) →
      ∃ (c : C) (T : Finset Ω), T ⊆ A ∧ P c T ∧ ℓ ≤ ∑ x ∈ T, μ x) →
    ∃ (R : Finset Ω) (L : List (C × Finset Ω)),
      R ⊆ S ∧ (∑ x ∈ R, μ x) < q ∧
      (∀ t ∈ L, t.2 ⊆ S ∧ P t.1 t.2 ∧ ℓ ≤ ∑ x ∈ t.2, μ x) ∧
      L.Pairwise (fun t u => Disjoint t.2 u.2) ∧
      (∀ t ∈ L, Disjoint R t.2) ∧
      ∀ x ∈ S, x ∈ R ∨ ∃ t ∈ L, x ∈ t.2 := by
  sorry

theorem exists_terminal_registered_cover {Ω V E : Type*} [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Ω → ℝ) (F : Ω → V →ₗ[ZMod 2] E)
    (α q : ℝ) (hα : 0 < α) (hαone : α ≤ 1) (hq : 0 < q) (N : ℕ)
    (hlimit : ∀ (T : Finset Ω) (K : Submodule (ZMod 2) V) (g : V →ₗ[ZMod 2] E),
      (∀ ω ∈ T, ∀ v ∈ K, F ω v = g v) →
      α ^ Module.finrank (ZMod 2) K * q ≤ (∑ x ∈ T, μ x) →
      Module.finrank (ZMod 2) K ≤ N)
    (S : Finset Ω) :
    ∃ (R : Finset Ω)
      (L : List ((Submodule (ZMod 2) V × (V →ₗ[ZMod 2] E)) × Finset Ω)),
      R ⊆ S ∧ (∑ x ∈ R, μ x) < q ∧
      (∀ t ∈ L, t.2 ⊆ S ∧
        (∀ ω ∈ t.2, ∀ v ∈ t.1.1, F ω v = t.1.2 v) ∧
        Module.finrank (ZMod 2) t.1.1 ≤ N ∧
        (∀ c ∉ t.1.1, ∀ a, (∑ x ∈ t.2.filter (fun x => F x c = a), μ x) ≤ α * ∑ x ∈ t.2, μ x) ∧
        α ^ N * q ≤ ∑ x ∈ t.2, μ x) ∧
      L.Pairwise (fun t u => Disjoint t.2 u.2) ∧
      (∀ t ∈ L, Disjoint R t.2) ∧
      ∀ x ∈ S, x ∈ R ∨ ∃ t ∈ L, x ∈ t.2 := by
  sorry

theorem exists_physical_terminal_packet_family (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (C u z r : ℝ) (hC : 0 ≤ C) (hr : 1 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (S : Finset (Fin m → Ω))
    (hS : Real.exp (-C * r * Real.log r) ≤ ∑ ω ∈ S, ∏ j, μ j (ω j)) :
    ∃ F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E,
      (∀ ω c, F ω c = ∑ j, c j • f j (ω j)) ∧
      ∃ (R : Finset (Fin m → Ω))
        (L : List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
          ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
        R ⊆ S ∧ (∑ ω ∈ R, ∏ j, μ j (ω j)) ≤
          Real.exp (-10 * Real.log r) * (∑ ω ∈ S, ∏ j, μ j (ω j)) ∧
        (∀ t ∈ L, t.2 ⊆ S ∧
          (∀ ω ∈ t.2, ∀ c ∈ t.1.1, F ω c = t.1.2 c) ∧
          (Module.finrank (ZMod 2) t.1.1 : ℝ) ≤ (2 * (C + 10) * r * Real.log r) / (u * z) ∧
          (∀ c ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω c = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-u * z / 8) * (∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3 * (C + 10) * r * Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        L.Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L, Disjoint R t.2) ∧
        ∀ ω ∈ S, ω ∈ R ∨ ∃ t ∈ L, ω ∈ t.2 := by
  sorry

theorem packet_record_type_card (H m : ℕ) {E : Type*} [Fintype E]
    [AddCommGroup E] [Module (ZMod 2) E] :
    Fintype.card ((Fin H → Fin (m + 1)) × (Fin m → Fin (H + 1)) × E × (Fin m → ZMod 2)) =
      (m + 1) ^ H * (H + 1) ^ m * 2 ^ (Module.finrank (ZMod 2) E + m) := by
  sorry

theorem exists_packet_record_map (H m : ℕ) {Ω E : Type*}
    [AddCommGroup E] (adj : Fin H → Ω → Prop) (f : Ω → E)
    (parity : (Fin m → Ω) → Fin m → ZMod 2) :
    ∃ rec : (Fin m → Ω) →
      ((Fin H → Fin (m + 1)) × (Fin m → Fin (H + 1)) × E × (Fin m → ZMod 2)),
      ∀ y y', rec y = rec y' →
        (∀ i : Fin H, ((Finset.univ.filter fun j : Fin m => adj i (y j)).card) =
          (Finset.univ.filter fun j : Fin m => adj i (y' j)).card) ∧
        (∀ j : Fin m, ((Finset.univ.filter fun i : Fin H => adj i (y j)).card) =
          (Finset.univ.filter fun i : Fin H => adj i (y' j)).card) ∧
        (∑ j, f (y j)) = (∑ j, f (y' j)) ∧ parity y = parity y' := by
  sorry

theorem packet_record_exponential_bound (H m d r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hH : H ≤ 2 * r) (hm : m ≤ r)
    (hd : (d : ℝ) ≤ C * r * Real.log ((r : ℝ) + 2)) :
    (((m + 1) ^ H * (H + 1) ^ m * 2 ^ (d + m) : ℕ) : ℝ) ≤
      Real.exp ((C + 5) * r * Real.log ((r : ℝ) + 2)) := by
  sorry

theorem record_fibre_discard_mass_bound {Ω C : Type*} [Fintype Ω] [Fintype C]
    [DecidableEq Ω] [DecidableEq C]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (S : Finset Ω)
    (hmass : (∑ x ∈ S, μ x) ≤ 1) (rec : Ω → C) (R : C → Finset Ω)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hR : ∀ c, (∑ x ∈ R c, μ x) ≤ τ * ∑ x ∈ S.filter (fun x => rec x = c), μ x) :
    (∑ x : Ω, if x ∈ R (rec x) then μ x else 0) ≤ τ := by
  sorry

theorem uniform_bank_atom_bound {Ω A : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq A]
    (X B : Finset Ω) (hBX : B ⊆ X) (f : Ω → A) (K : ℕ)
    (hcount : ∀ a, (X.filter (fun x => f x = a)).card ≤ K) (a : A) :
    (∑ x : Ω, if f x = a then (if x ∈ B then (1 / (B.card : ℝ)) else 0) else 0) ≤
      (K : ℝ) / B.card := by
  sorry

theorem finite_joint_atom_bound_of_component {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : Ω → A) (g : Ω → B) (p : ℝ)
    (hf : ∀ a, (∑ x, if f x = a then μ x else 0) ≤ p) (a : A) (b : B) :
    (∑ x, if (f x, g x) = (a, b) then μ x else 0) ≤ p := by
  sorry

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

theorem weight_sphere_disagreement_count {I : Type*} [DecidableEq I]
    (S : Finset I) (i j : I) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (k : ℕ) (hk : 1 ≤ k) :
    ((S.powersetCard k).filter (fun x => (i ∈ x ∧ j ∉ x) ∨ (j ∈ x ∧ i ∉ x))).card =
      2 * (S.card - 2).choose (k - 1) := by
  sorry


theorem central_weight_disagreement_lower (n k : ℕ) (hn : 2 ≤ n)
    (hlo : (n : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * n / 4) :
    (3 / 8 : ℝ) ≤ (2 : ℝ) * (n - 2).choose (k - 1) / n.choose k := by
  sorry


theorem character_bound_of_multiple_swaps {Ω J : Type*} [Fintype Ω] [Fintype J]
    [LinearOrder J] (μ χ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hχ : ∀ x, |χ x| ≤ 1) (bad : J → Ω → Prop)
    (σ : J → Ω ≃ Ω) (hσ : ∀ j, Function.Involutive (σ j))
    (hμσ : ∀ j x, μ (σ j x) = μ x)
    (hbad : ∀ j k x, bad k (σ j x) ↔ bad k x)
    (hflip : ∀ j x, bad j x → χ (σ j x) = -χ x)
    [DecidablePred (fun x : Ω => ∀ j, ¬bad j x)] :
    |∑ x : Ω, μ x * χ x| ≤ ∑ x : Ω, if ∀ j, ¬bad j x then μ x else 0 := by
  sorry


theorem tilted_binomial_sphere_mass_lower (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt n) ≤
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  sorry


theorem paired_weight_sphere_numerator_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
    (p : J × Bool ↪ I) (v : I → ZMod 2)
    (hv : ∀ j, v (p (j,false)) = 1 ∧ v (p (j,true)) = 0)
    (μ : ZMod 2 → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμmass : ∑ a, μ a = 1) (k : ℕ) :
    |∑ x : I → ZMod 2, (∏ l, μ (x l)) *
      (if (∑ l : I, if x l = 1 then (1 : ℕ) else 0) = k then binarySign (∑ l, v l * x l) else 0)| ≤
      ∑ x : I → ZMod 2, if ∀ j, x (p (j,false)) = x (p (j,true)) then ∏ l, μ (x l) else 0 := by
  sorry


theorem finite_iid_injective_marginal {I J A : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    (p : J ↪ I) (μ : A → ℝ) (hmass : ∑ a, μ a = 1)
    (P : (J → A) → Prop) [DecidablePred P] :
    (∑ x : I → A, if P (fun j => x (p j)) then ∏ i, μ (x i) else 0) =
      ∑ y : J → A, if P y then ∏ j, μ (y j) else 0 := by
  sorry


theorem finite_iid_disjoint_pair_agreement {I J A : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    (p : J × Bool ↪ I) (μ : A → ℝ) (hmass : ∑ a, μ a = 1) :
    (∑ x : I → A, if ∀ j, x (p (j,false)) = x (p (j,true)) then ∏ i, μ (x i) else 0) =
      (∑ a : A, μ a ^ 2) ^ Fintype.card J := by
  sorry


theorem binary_word_sphere_bernoulli_mass {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (k : ℕ) :
    (∑ x : I → ZMod 2, if (Finset.univ.filter (fun i => x i = 1)).card = k
      then ∏ i, (if x i = 1 then p else 1 - p) else 0) =
      ((Fintype.card I).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card I - k) := by
  sorry


theorem exists_disjoint_cross_mask_pairs {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) :
    let b := (Finset.univ.filter (fun i => v i = 1)).card
    ∃ p : (Fin (min b (Fintype.card I - b)) × Bool) ↪ I,
      ∀ j, v (p (j,false)) = 1 ∧ v (p (j,true)) = 0 := by
  sorry


theorem central_weight_sphere_fourier_decay {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (k : ℕ) (hn : 2 ≤ Fintype.card I)
    (hlo : (Fintype.card I : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4) :
    let b := (Finset.univ.filter (fun l => v l = 1)).card
    |(∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
        (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) /
        ((Fintype.card I).choose k : ℝ)| ≤
      (Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * (min b (Fintype.card I - b) : ℕ)) := by
  sorry


theorem word_sphere_character_eq_subset_sphere {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (k : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) /
      ((Fintype.card I).choose k : ℝ) =
    ∑ s : Finset I, (if s ∈ (Finset.univ : Finset I).powersetCard k then
      (1 / (((Finset.univ : Finset I).powersetCard k).card : ℝ)) else 0) *
      binarySign (∑ l : I, v l * (if l ∈ s then 1 else 0)) := by
  sorry


theorem central_word_sphere_mask_gap {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (i j : I) (hij : i ≠ j) (hvi : v i = 1) (hvj : v j = 0)
    (k : ℕ) (hn : 2 ≤ Fintype.card I)
    (hlo : (Fintype.card I : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4) :
    |(∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) /
      ((Fintype.card I).choose k : ℝ)| ≤ 5 / 8 := by
  sorry

theorem binary_dual_subspace_orthogonality {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C] (x : V) :
    (∑ L : C, binarySign (L.val x)) =
      if x ∈ C.dualCoannihilator then (Fintype.card C : ℝ) else 0 := by
  sorry


theorem affine_coset_mass_two_character_error {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C]
    (μ : V → ℝ) (hmass : ∑ x, μ x = 1) (u : V) (η : C) (hη : η ≠ 0)
    (hparity : binarySign (η.val u) * (∑ x, μ x * binarySign (η.val x)) = 1)
    (δ : ℝ) (hrest : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign (L.val x)| ≤ δ) :
    |(Fintype.card C : ℝ) * (∑ x : V, if x - u ∈ C.dualCoannihilator then μ x else 0) - 2| ≤
      ((Fintype.card C - 2 : ℕ) : ℝ) * δ := by
  sorry


theorem sphere_parity_character_main_term {I : Type*} [Fintype I] [DecidableEq I]
    (μ : (I → ZMod 2) → ℝ) (hmass : ∑ x, μ x = 1) (k : ℕ)
    (hsupport : ∀ x, μ x ≠ 0 → (Finset.univ.filter (fun i => x i = 1)).card = k)
    (ξ : Module.Dual (ZMod 2) (I → ZMod 2)) (hξ : ∀ x, ξ x = ∑ i, x i)
    (u : I → ZMod 2) (hu : (∑ i : I, u i) = (k : ZMod 2)) :
    binarySign (ξ u) * (∑ x, μ x * binarySign (ξ x)) = 1 := by
  sorry


theorem central_weight_affine_code_coset_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * D)) ≤ 1)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2)) :
    ∃ x : I → ZMod 2, (Finset.univ.filter (fun i => x i = 1)).card = k ∧
      ∀ v ∈ K, (∑ i, v i * x i) = ∑ i, v i * u i := by
  sorry


theorem close_binary_coset_masks_are_complementary {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (D R : ℕ)
    (hdistance : ∀ c ∈ K, c ≠ 0 → c ≠ (fun _ => 1) →
      D ≤ (Finset.univ.filter (fun i => c i = 1)).card)
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (v w : I → ZMod 2)
    (hv : min (Finset.univ.filter (fun i => v i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card) ≤ R)
    (hw : min (Finset.univ.filter (fun i => w i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card) ≤ R)
    (hvw : v+w ∈ K) : v = w ∨ v = w + (fun _ => 1) := by
  sorry


theorem exists_close_code_coset_pair {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (D R : ℕ)
    (hdistance : ∀ c ∈ K, c ≠ 0 → c ≠ (fun _ => 1) →
      D ≤ (Finset.univ.filter (fun i => c i = 1)).card)
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I) (v : I → ZMod 2) :
    ∃ a ∈ K, ∀ b ∈ K, b ≠ a → b ≠ a + (fun _ => 1) →
      R < min (Finset.univ.filter (fun i => (v+b) i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => (v+b) i = 1)).card) := by
  sorry


theorem affine_coset_two_character_spectral_gap {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C]
    (μ : V → ℝ) (hmass : ∑ x, μ x = 1) (u : V) (η : C) (hη : η ≠ 0)
    (hparity : binarySign (η.val u) * (∑ x, μ x * binarySign (η.val x)) = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hbudget : (Fintype.card C : ℝ) * δ ≤ 1/8)
    (hbase : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign (L.val x)| ≤ δ)
    (θ : Module.Dual (ZMod 2) V) (a b : C) (hab : a ≠ b)
    (ha : |∑ x, μ x * binarySign ((θ+a.val) x)| ≤ 5/8)
    (hb : |∑ x, μ x * binarySign ((θ+b.val) x)| ≤ 5/8)
    (hrest : ∀ L : C, L ≠ a → L ≠ b → |∑ x, μ x * binarySign ((θ+L.val) x)| ≤ δ) :
    0 < (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0) ∧
    |(∑ x : V, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0) /
      (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0)| ≤ 13/16 := by
  sorry


theorem central_sliced_sphere_spectral_gap {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D R k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * R)) ≤ 1/8)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2))
    (v : I → ZMod 2) (hvK : v ∉ K) :
    let B := Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)
    let μ := fun x : I → ZMod 2 => if x ∈ B then 1 / (B.card : ℝ) else 0
    let C := K.map e.toLinearMap
    0 < (∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0) ∧
    |(∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x * binarySign (e v x) else 0) /
      (∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0)| ≤ 13/16 := by
  sorry


theorem central_uniform_sliced_sphere_gap {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D R k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * R)) ≤ 1/8)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2))
    (v : I → ZMod 2) (hvK : v ∉ K) :
    let A := (Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)).filter
        (fun x => x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    A.Nonempty ∧ |(∑ x ∈ A, binarySign (e v x)) / (A.card : ℝ)| ≤ 13/16 := by
  sorry

theorem affine_bank_intrinsic_character_gap {V T : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    [AddCommGroup T] [Module (ZMod 2) T]
    (e : T ≃ₗ[ZMod 2] Module.Dual (ZMod 2) V) (K : Submodule (ZMod 2) T)
    (A : Finset V) (u : V)
    (hA : ∀ x ∈ A, x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    (ρ : ℝ) (hgap : ∀ v, v ∉ K →
      |(∑ x ∈ A, binarySign (e v x)) / (A.card : ℝ)| ≤ ρ) :
    ∃ f : A → (K.map e.toLinearMap).dualCoannihilator,
      (∀ x, (f x).val = x.val-u) ∧
      ∀ L : Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator, L ≠ 0 →
        |(∑ x : A, binarySign (L (f x))) / (Fintype.card A : ℝ)| ≤ ρ := by
  sorry


theorem two_main_term_ratio_error (s Z N v ε : ℝ) (hs : 0 < s)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hv : |v| ≤ 1)
    (hZ : |s*Z-2| ≤ ε) (hN : |s*N-2*v| ≤ ε) :
    0 < Z ∧ |N/Z-v| ≤ 2*ε := by
  sorry


theorem affine_coset_character_mean_error {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C]
    (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (u : V) (η : C) (hη : η ≠ 0)
    (hparity : binarySign (η.val u) * (∑ x, μ x * binarySign (η.val x)) = 1)
    (θ : Module.Dual (ZMod 2) V)
    (hpair : binarySign (η.val u) * (∑ x, μ x * binarySign ((θ+η.val) x)) =
      (∑ x, μ x * binarySign (θ x)))
    (δ : ℝ) (hδ : 0 ≤ δ) (hbudget : (Fintype.card C : ℝ) * δ ≤ 1)
    (hbase : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign (L.val x)| ≤ δ)
    (hshift : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign ((θ+L.val) x)| ≤ δ) :
    0 < (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0) ∧
    |(∑ x : V, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0) /
      (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0) -
        (∑ x, μ x * binarySign (θ x))| ≤ 2 * (Fintype.card C : ℝ) * δ := by
  sorry


theorem uniform_sum_mixing_of_gap {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) →
      |(∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)| ≤ ρ) (v : E) :
    |(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ) /
        Fintype.card (∀ i, X i) - 1| ≤
      ((Fintype.card (Module.Dual (ZMod 2) E) - 1 : ℕ) : ℝ) * ρ ^ Fintype.card I := by
  sorry


theorem uniform_sum_fibre_nonempty_of_gap {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) →
      |(∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)| ≤ ρ)
    (hsmall : ((Fintype.card (Module.Dual (ZMod 2) E) - 1 : ℕ) : ℝ) * ρ ^ Fintype.card I < 1)
    (v : E) : (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).Nonempty := by
  sorry


theorem central_uniform_sliced_sphere_intrinsic_gap {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D R k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * R)) ≤ 1/8)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2))
    :
    let A := (Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)).filter
        (fun x => x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    A.Nonempty ∧ ∃ f : A → (K.map e.toLinearMap).dualCoannihilator,
      (∀ x, (f x).val = x.val-u) ∧
      ∀ L : Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator, L ≠ 0 →
        |(∑ x : A, binarySign (L (f x))) / (Fintype.card A : ℝ)| ≤ 13/16 := by
  sorry


theorem uniform_word_sphere_coordinate_character {I : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (hk : k ≤ Fintype.card I) (j : I) :
    let B := Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)
    (∑ x : I → ZMod 2, (if x ∈ B then 1 / (B.card : ℝ) else 0) * binarySign (x j)) =
      1 - 2 * (k : ℝ) / Fintype.card I := by
  sorry


theorem coordinate_shift_min_weight {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ZMod 2) (j : I) (D : ℕ)
    (hD : D ≤ min (Finset.univ.filter (fun i => w i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card)) :
    D-1 ≤ min (Finset.univ.filter (fun i => (w+Pi.single (M := fun _ : I => ZMod 2) j 1) i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => (w+Pi.single (M := fun _ : I => ZMod 2) j 1) i = 1)).card) := by
  sorry


theorem central_sliced_sphere_coordinate_mean {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * (D-1 : ℕ))) ≤ 1)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2)) (j : I) :
    let A := (Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)).filter
        (fun x => x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    A.Nonempty ∧
      |(∑ x ∈ A, if x j = 1 then (1 : ℝ) else 0) / (A.card : ℝ) - (k : ℝ) / Fintype.card I| ≤
      (2 : ℝ) ^ Module.finrank (ZMod 2) K *
        ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
          Real.exp (-Real.log (8 / 5 : ℝ) * (D-1 : ℕ))) := by
  sorry

theorem independent_sum_tail_of_approximate_means {I Ω : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
    (μ X : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1) (a : I → ℝ) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ i, |(∑ x, μ i x * X i x)-a i| ≤ δ) :
    (∑ ω : I → Ω, if ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|
      then ∏ i, μ i (ω i) else 0) ≤ 2*Real.exp (-ε^2/(4*Fintype.card I)) := by
  sorry


theorem conditioned_product_marginal_density {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (F : Ω → Ξ → Prop) [∀ x, DecidablePred (F x)]
    (c ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hcompletion : ∀ x, (1-ε)*c ≤ (∑ y : Ξ, if F x y then ν y else 0) ∧
      (∑ y : Ξ, if F x y then ν y else 0) ≤ (1+ε)*c) :
    let Z := ∑ xy : Ω × Ξ, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0
    0 < Z ∧ ∀ x : Ω,
      (1-4*ε)*μ x ≤ (∑ y : Ξ, if F x y then μ x*ν y else 0)/Z ∧
      (∑ y : Ξ, if F x y then μ x*ν y else 0)/Z ≤ (1+4*ε)*μ x := by
  sorry


theorem simultaneous_column_tail_of_density {I J Ω : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype Ω]
    (μ : I → Ω → ℝ) (X : J → I → Ω → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ j i x, 0 ≤ X j i x ∧ X j i x ≤ 1)
    (a : J → I → ℝ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ j i, |(∑ x, μ i x * X j i x)-a j i| ≤ δ)
    (ν : (I → Ω) → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (C : ℝ) (hC : 0 ≤ C)
    (hdensity : ∀ ω, ν ω ≤ C*(∏ i, μ i (ω i)))
    [DecidablePred (fun ω : I → Ω => ∃ j : J,
      ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X j i (ω i))-(∑ i, a j i)|)] :
    (∑ ω : I → Ω, if ∃ j : J,
      ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X j i (ω i))-(∑ i, a j i)| then ν ω else 0) ≤
        (Fintype.card J : ℝ)*C*(2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem uniform_completion_conditioned_marginal {Ω I E : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (f : ∀ i, X i → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) →
      |(∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)| ≤ ρ)
    (ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmix : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (target : Ω → E) :
    let Z := ∑ xy : Ω × (∀ i, X i), if (∑ i, f i (xy.2 i)) = target xy.1
      then μ xy.1 * (1/(Fintype.card (∀ i, X i) : ℝ)) else 0
    let marginal := fun x : Ω =>
      (∑ y : (∀ i, X i), if (∑ i, f i (y i)) = target x
        then μ x * (1/(Fintype.card (∀ i, X i) : ℝ)) else 0)/Z
    0 < Z ∧ (∀ x, 0 ≤ marginal x) ∧ (∑ x, marginal x) = 1 ∧
      ∀ x, (1-4*ε)*μ x ≤ marginal x ∧ marginal x ≤ (1+4*ε)*μ x := by
  sorry


theorem weighted_sum_mixing_of_gap {I Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (μ : I → Ω → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) (f : I → Ω → E)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) → |∑ x, μ i x * binarySign (L (f i x))| ≤ ρ)
    (v : E) :
    |(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      (∑ ω : I → Ω, if (∑ i, f i (ω i)) = v then ∏ i, μ i (ω i) else 0) - 1| ≤
      ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ) * ρ^Fintype.card I := by
  sorry


theorem weighted_completion_conditioned_marginal {A I Ω E : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ν : I → Ω → ℝ) (hν : ∀ i y, 0 ≤ ν i y) (hνmass : ∀ i, (∑ y, ν i y) = 1)
    (f : I → Ω → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) → |∑ y, ν i y * binarySign (L (f i y))| ≤ ρ)
    (ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmix : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (target : A → E) :
    let Z := ∑ xy : A × (I → Ω), if (∑ i, f i (xy.2 i)) = target xy.1
      then μ xy.1 * (∏ i, ν i (xy.2 i)) else 0
    let marginal := fun x : A =>
      (∑ y : I → Ω, if (∑ i, f i (y i)) = target x then μ x*(∏ i, ν i (y i)) else 0)/Z
    0 < Z ∧ (∀ x, 0 ≤ marginal x) ∧ (∑ x, marginal x) = 1 ∧
      ∀ x, (1-4*ε)*μ x ≤ marginal x ∧ marginal x ≤ (1+4*ε)*μ x := by
  sorry


theorem exists_conditioned_joint_good_pair {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (F : Ω → Ξ → Prop) [∀ x, DecidablePred (F x)]
    (c d ε : ℝ) (hc : 0 < c) (hd : 0 < d) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hright : ∀ x, (1-ε)*c ≤ (∑ y, if F x y then ν y else 0) ∧
      (∑ y, if F x y then ν y else 0) ≤ (1+ε)*c)
    (hleft : ∀ y, (1-ε)*d ≤ (∑ x, if F x y then μ x else 0) ∧
      (∑ x, if F x y then μ x else 0) ≤ (1+ε)*d)
    (P : Ω → Prop) [DecidablePred P] (Q : Ξ → Prop) [DecidablePred Q]
    (p q : ℝ) (hP : (∑ x, if P x then μ x else 0) ≤ p)
    (hQ : (∑ y, if Q y then ν y else 0) ≤ q)
    (hsmall : (1+4*ε)*(p+q) < 1) :
    ∃ x y, F x y ∧ 0 < μ x ∧ 0 < ν y ∧ ¬P x ∧ ¬Q y := by
  sorry


theorem exists_sum_constrained_good_columns {I J L Ω Ξ E : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype L] [Fintype Ω] [Fintype Ξ]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (μ : I → Ω → ℝ) (ν : J → Ξ → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ j y, 0 ≤ ν j y)
    (hμmass : ∀ i, (∑ x, μ i x) = 1) (hνmass : ∀ j, (∑ y, ν j y) = 1)
    (f : I → Ω → E) (g : J → Ξ → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap₁ : ∀ i T, T ≠ (0 : Module.Dual (ZMod 2) E) → |∑ x, μ i x*binarySign (T (f i x))| ≤ ρ)
    (hgap₂ : ∀ j T, T ≠ (0 : Module.Dual (ZMod 2) E) → |∑ y, ν j y*binarySign (T (g j y))| ≤ ρ)
    (X : L → I → Ω → ℝ) (Y : L → J → Ξ → ℝ)
    (hX : ∀ l i x, 0 ≤ X l i x ∧ X l i x ≤ 1)
    (hY : ∀ l j y, 0 ≤ Y l j y ∧ Y l j y ≤ 1)
    (a : L → I → ℝ) (b : L → J → ℝ) (δ ε₁ ε₂ ε : ℝ)
    (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmean₁ : ∀ l i, |(∑ x, μ i x*X l i x)-a l i| ≤ δ)
    (hmean₂ : ∀ l j, |(∑ y, ν j y*Y l j y)-b l j| ≤ δ)
    (hmix₁ : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (hmix₂ : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card L : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card L : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) (v : E) :
    ∃ ω : I → Ω, ∃ η : J → Ξ,
      (∑ i, f i (ω i))+(∑ j, g j (η j)) = v ∧
      0 < (∏ i, μ i (ω i)) ∧ 0 < (∏ j, ν j (η j)) ∧
      ∀ l : L, |((∑ i, X l i (ω i))+(∑ j, Y l j (η j)))-((∑ i, a l i)+(∑ j, b l j))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*δ := by
  sorry


theorem exists_uniform_bank_label_extension {Ω E : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup E] [Module (ZMod 2) E]
    (A : Finset Ω) (hA : A.Nonempty) (f : A → E) :
    let μ := fun x : Ω => if x ∈ A then 1/(A.card : ℝ) else 0
    ∃ F : Ω → E, (∀ x (hx : x ∈ A), F x = f ⟨x,hx⟩) ∧
      (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
      (∀ x, 0 < μ x → x ∈ A) ∧
      ∀ L : Module.Dual (ZMod 2) E,
        (∑ x : Ω, μ x*binarySign (L (F x))) =
          (∑ x : A, binarySign (L (f x)))/(Fintype.card A : ℝ) := by
  sorry


theorem exists_free_coordinate_weight_slicing {I J C : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (e : (C → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C → ZMod 2))
    (he : ∀ v x, e v x = ∑ l, v l*x l) (D R : ℕ)
    (hn : 2 ≤ Fintype.card C)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun l => v l = 1)).card
        (Fintype.card C-(Finset.univ.filter (fun l => v l = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card C)
    (hcode : (2 : ℝ)^Module.finrank (ZMod 2) K *
      ((Real.exp 1^2/Real.sqrt (2*Real.pi))*Real.sqrt (Fintype.card C)*
        Real.exp (-Real.log (8/5 : ℝ)*R)) ≤ 1/8)
    (k : I → ℕ) (q : J → ℕ)
    (hk : ∀ i, (Fintype.card C : ℝ)/4 ≤ k i ∧ (k i : ℝ) ≤ 3*Fintype.card C/4)
    (hq : ∀ j, (Fintype.card C : ℝ)/4 ≤ q j ∧ (q j : ℝ) ≤ 3*Fintype.card C/4)
    (u : I → C → ZMod 2) (v : J → C → ZMod 2)
    (hu : ∀ i, (∑ l, u i l) = (k i : ZMod 2)) (hv : ∀ j, (∑ l, v j l) = (q j : ZMod 2))
    (ε ε₁ ε₂ : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hmix₁ : (2 : ℝ)^Fintype.card C*(13/16 : ℝ)^Fintype.card I ≤ ε)
    (hmix₂ : (2 : ℝ)^Fintype.card C*(13/16 : ℝ)^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card C : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card C : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) :
    ∃ x : I → C → ZMod 2, ∃ y : J → C → ZMod 2,
      (∀ i, (Finset.univ.filter (fun l => x i l = 1)).card = k i) ∧
      (∀ j, (Finset.univ.filter (fun l => y j l = 1)).card = q j) ∧
      (∀ i w, w ∈ K → (∑ l, w l*x i l) = ∑ l, w l*u i l) ∧
      (∀ j w, w ∈ K → (∑ l, w l*y j l) = ∑ l, w l*v j l) ∧
      (∑ i, x i)+(∑ j, y j) = (∑ i, u i)+(∑ j, v j) ∧
      ∀ l : C,
        |((∑ i, if x i l = 1 then (1 : ℝ) else 0)+(∑ j, if y j l = 1 then (1 : ℝ) else 0))-
          ((∑ i, (k i : ℝ)/Fintype.card C)+(∑ j, (q j : ℝ)/Fintype.card C))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*
          ((2 : ℝ)^Module.finrank (ZMod 2) K*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
            Real.sqrt (Fintype.card C)*Real.exp (-Real.log (8/5 : ℝ)*(D-1 : ℕ)))) := by
  sorry

theorem finite_coordinate_partition_sum {C M : Type*} [Fintype C] [DecidableEq C]
    [AddCommMonoid M] (J : Finset C) (f : C → M) :
    (∑ l : C, f l) = (∑ l : J, f l.val)+(∑ l : {l : C // l ∉ J}, f l.val) := by
  sorry


theorem exists_frozen_word_extension {C : Type*} [Fintype C] [DecidableEq C]
    (J : Finset C) (u : C → ZMod 2) (x : {l : C // l ∉ J} → ZMod 2) :
    ∃ y : C → ZMod 2, (∀ l ∈ J, y l = u l) ∧
      (∀ l : {l : C // l ∉ J}, y l.val = x l) ∧
      (Finset.univ.filter (fun l => y l = 1)).card = (J.filter (fun l => u l = 1)).card+
        (Finset.univ.filter (fun l => x l = 1)).card ∧
      ∀ v : C → ZMod 2,
        (∑ l : {l : C // l ∉ J}, v l.val*x l) = (∑ l : {l : C // l ∉ J}, v l.val*u l.val) →
          (∑ l : C, v l*y l) = ∑ l : C, v l*u l := by
  sorry


theorem frozen_adjusted_weight_central (n d w f : ℕ)
    (hsmall : (d : ℝ) ≤ (n : ℝ)/12) (hf : f ≤ d)
    (hlo : (n : ℝ)/3 ≤ w) (hhi : (w : ℝ) ≤ 2*n/3) :
    f ≤ w ∧ ((n-d : ℕ) : ℝ)/4 ≤ (w-f : ℕ) ∧
      ((w-f : ℕ) : ℝ) ≤ 3*(n-d : ℕ)/4 := by
  sorry


theorem frozen_adjusted_reference_parity {C : Type*} [Fintype C] [DecidableEq C]
    (J : Finset C) (u : C → ZMod 2) (w : ℕ) (hu : (∑ l : C, u l) = (w : ZMod 2))
    (hfw : (J.filter (fun l => u l = 1)).card ≤ w) :
    (∑ l : {l : C // l ∉ J}, u l.val) = ((w-(J.filter (fun l => u l = 1)).card : ℕ) : ZMod 2) := by
  sorry


theorem exists_deleted_projected_code {C : Type*} [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (D : ℕ)
    (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (hlarge : Module.finrank (ZMod 2) K*D < Fintype.card C) :
    ∃ J : Finset C, J.card ≤ Module.finrank (ZMod 2) K*D ∧ J.card < Fintype.card C ∧
      ∃ R : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ J} → ZMod 2),
        (∀ v l, R v l = v l.val) ∧
        (fun _ => (1 : ZMod 2)) ∈ K.map R ∧
        Module.finrank (ZMod 2) (K.map R) ≤ Module.finrank (ZMod 2) K ∧
        ∀ v ∈ K.map R, v ≠ 0 → v ≠ (fun _ => 1) →
          D+1 ≤ min (Finset.univ.filter (fun l => v l = 1)).card
            (Fintype.card {l : C // l ∉ J}-(Finset.univ.filter (fun l => v l = 1)).card) := by
  sorry


theorem exists_frozen_coordinate_weight_slicing {I J C : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (S : Finset C)
    (π : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ S} → ZMod 2))
    (hπ : ∀ w l, π w l = w l.val) (D R : ℕ)
    (hn : 2 ≤ Fintype.card C) (hdeleted : (S.card : ℝ) ≤ (Fintype.card C : ℝ)/12)
    (hdistance : ∀ w ∈ K.map π, w ≠ 0 → w ≠ (fun _ => 1) →
      D+1 ≤ min (Finset.univ.filter (fun l => w l = 1)).card
        (Fintype.card {l : C // l ∉ S}-(Finset.univ.filter (fun l => w l = 1)).card))
    (hRD : 2*R < D+1) (hRn : 2*R < Fintype.card {l : C // l ∉ S})
    (hcode : (2 : ℝ)^Module.finrank (ZMod 2) (K.map π) *
      ((Real.exp 1^2/Real.sqrt (2*Real.pi))*Real.sqrt (Fintype.card {l : C // l ∉ S})*
        Real.exp (-Real.log (8/5 : ℝ)*R)) ≤ 1/8)
    (w : I → ℕ) (z : J → ℕ)
    (hw : ∀ i, (Fintype.card C : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*Fintype.card C/3)
    (hz : ∀ j, (Fintype.card C : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*Fintype.card C/3)
    (u : I → C → ZMod 2) (v : J → C → ZMod 2)
    (hu : ∀ i, (∑ l, u i l) = (w i : ZMod 2)) (hv : ∀ j, (∑ l, v j l) = (z j : ZMod 2))
    (ε ε₁ ε₂ : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hmix₁ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card I ≤ ε)
    (hmix₂ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) :
    ∃ x : I → C → ZMod 2, ∃ y : J → C → ZMod 2,
      (∀ i l, l ∈ S → x i l = u i l) ∧ (∀ j l, l ∈ S → y j l = v j l) ∧
      (∀ i, (Finset.univ.filter (fun l => x i l = 1)).card = w i) ∧
      (∀ j, (Finset.univ.filter (fun l => y j l = 1)).card = z j) ∧
      (∀ i a, a ∈ K → (∑ l, a l*x i l) = ∑ l, a l*u i l) ∧
      (∀ j a, a ∈ K → (∑ l, a l*y j l) = ∑ l, a l*v j l) ∧
      (∑ i, x i)+(∑ j, y j) = (∑ i, u i)+(∑ j, v j) ∧
      ∀ l : {l : C // l ∉ S},
        |((∑ i, if x i l.val = 1 then (1 : ℝ) else 0)+(∑ j, if y j l.val = 1 then (1 : ℝ) else 0))-
          ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S})+
            (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S}))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*
          ((2 : ℝ)^Module.finrank (ZMod 2) (K.map π)*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
            Real.sqrt (Fintype.card {l : C // l ∉ S})*Real.exp (-Real.log (8/5 : ℝ)*D))) := by
  sorry

theorem exists_row_majority_character_classification {I E : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)))]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T] :
    ∃ (repr : Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) → I → Module.Dual (ZMod 2) E)
      (level : Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) → Fin (Fintype.card I+1)),
      (∀ L, rowTestMap (repr L) = L) ∧
      (∀ L, (level L).val = Fintype.card I → ∀ v,
        (Finset.univ.filter (fun i => repr L i-v ∈ T)).card ≤ Fintype.card I/2) ∧
      (∀ L, (level L).val < Fintype.card I → ∃ v,
        Fintype.card I/2 < (Finset.univ.filter (fun i => repr L i-v ∈ T)).card ∧
        (Finset.univ.filter (fun i => repr L i-v ∉ T)).card = (level L).val) ∧
      ((Finset.univ.filter (fun L => level L = 0)).card ≤
        2^(Module.finrank (ZMod 2) T*(Fintype.card I-1))) ∧
      ∀ j : Fin (Fintype.card I),
        (Finset.univ.filter (fun L => level L = j.succ)).card ≤
          (Fintype.card I).choose (j.val+1)*
            2^(Module.finrank (ZMod 2) T*(Fintype.card I-1)+Module.finrank (ZMod 2) E*(j.val+1)) := by
  sorry


theorem row_majority_atom_comparison {I E : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    [Fintype (sumZeroRowSpace (I := I) (E := E))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)))]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T]
    (μ : sumZeroRowSpace (I := I) (E := E) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (M δ e ε : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) E*δ) ≤ 1/2)
    (hbudget : 2*M*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) E*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := E))*e ≤ ε)
    (hnone : ∀ ψ : I → Module.Dual (ZMod 2) E,
      (∀ v, (Finset.univ.filter (fun i => ψ i-v ∈ T)).card ≤ Fintype.card I/2) →
        |∑ x, μ x*binarySign (rowTestMap ψ x)| ≤ e)
    (hmajor : ∀ (ψ : I → Module.Dual (ZMod 2) E) v,
      Fintype.card I/2 < (Finset.univ.filter (fun i => ψ i-v ∈ T)).card →
      0 < (Finset.univ.filter (fun i => ψ i-v ∉ T)).card →
      |∑ x, μ x*binarySign (rowTestMap ψ x)| ≤
        M*δ^(Finset.univ.filter (fun i => ψ i-v ∉ T)).card+e) :
    ∀ x, μ x ≤ (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
        Fintype.card (sumZeroRowSpace (I := I) (E := E)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        |(Fintype.card (sumZeroRowSpace (I := I) (E := E)) : ℝ)*μ x-1| ≤ ε) := by
  sorry


theorem uniform_spectral_majority_product_bound {I B E : Type*}
    [Fintype I] [DecidableEq I] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    (φ : B →ₗ[ZMod 2] E) (S : Finset E) (T : Submodule (ZMod 2) B)
    (hT : ∀ v, φ v ∈ S+S → v ∈ T) (ψ : I → B) (v : B)
    (hmajor : Fintype.card I/2 < (Finset.univ.filter (fun i => ψ i-v ∈ T)).card)
    (a : I → E → ℝ) (χ : E → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmall : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : E, |a i ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M) :
    |∑ ξ : E, χ ξ * ∏ i, a i (ξ+φ (ψ i))| ≤
      M*δ^(Finset.univ.filter (fun i => ψ i-v ∉ T)).card+
        Fintype.card E*δ^(Fintype.card I-Fintype.card I/2) := by
  sorry


theorem conditional_row_fourier_atom_comparison {I R V : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) R)) [Fintype T]
    (μ : sumZeroRowSpace (I := I) (E := R) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (φ : Module.Dual (ZMod 2) R →ₗ[ZMod 2] V) (S : Finset V)
    (hT : ∀ w, φ w ∈ S+S → w ∈ T)
    (a : I → V → ℝ) (χ : V → ℝ) (δ M Z ε : ℝ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M) (hZ : 0 < Z)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : V, |a i ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hexact : ∀ ψ : I → Module.Dual (ZMod 2) R,
      |∑ x, μ x*binarySign (rowTestMap ψ x)| = |∑ ξ : V, χ ξ*∏ i, a i (ξ+φ (ψ i))|/Z)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card V : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε) :
    ∀ x, μ x ≤ (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
        Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        |(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)*μ x-1| ≤ ε) := by
  sorry


theorem physical_conditional_row_atom_comparison {Ω I R V : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) R)) [Fintype T]
    (F : Ω → sumZeroRowSpace (I := I) (E := R)) (A : Finset Ω) (hA : A.Nonempty)
    (φ : Module.Dual (ZMod 2) R →ₗ[ZMod 2] V) (S : Finset V)
    (hT : ∀ w, φ w ∈ S+S → w ∈ T)
    (a : I → V → ℝ) (χ : V → ℝ) (δ M Z ε : ℝ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M) (hZ : 0 < Z)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : V, |a i ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hexact : ∀ ψ : I → Module.Dual (ZMod 2) R,
      |binaryFourier F A (rowTestMap ψ)| = |∑ ξ : V, χ ξ*∏ i, a i (ξ+φ (ψ i))|/Z)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card V : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε) :
    ∀ x, ((A.filter (fun ω => F ω = x)).card : ℝ)/A.card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        (1-ε)/(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ) ≤
          ((A.filter (fun ω => F ω = x)).card : ℝ)/A.card) := by
  sorry


theorem physical_candidate_zero_event_bound {Ω C A : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype A] [Nonempty A]
    (S : Finset Ω) (hS : S.Nonempty) (ν : C → ℝ)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (F : Ω → C → A) (w : C → ℕ) (wpair : C → C → ℕ) (ell : ℕ)
    (ε η : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η)
    (hpositive : (∑ c : C, if 0 < w c then ν c else 0) ≤ η)
    (hsingle : ∀ c, w c = 0 → ∀ a,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((S.filter (fun ω => F ω c = a)).card : ℝ)/S.card)
    (hpair : ∀ c c' a b,
      ((S.filter (fun ω => F ω c = a ∧ F ω c' = b)).card : ℝ)/S.card ≤
        (1+ε)*(2 : ℝ)^(wpair c c'*(ell-1))/(Fintype.card A : ℝ)^2)
    (hmoment : (∑ c : C, ∑ c' : C, ν c*ν c'*(2 : ℝ)^(wpair c c'*(ell-1))) ≤ 1+η)
    (P : Finset A) (hP : P.Nonempty) :
    ((S.filter (fun ω => ¬∃ c : C, 0 < ν c ∧ F ω c ∈ P)).card : ℝ)/S.card ≤
      3*(ε+η+ε*η) := by
  sorry


theorem exists_sum_zero_row_product_equiv {I E F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F] :
    ∃ e : (sumZeroRowSpace (I := I) (E := E) × sumZeroRowSpace (I := I) (E := F)) ≃ₗ[ZMod 2]
        sumZeroRowSpace (I := I) (E := E × F),
      ∀ M N i, (e (M,N)).val i = (M.val i,N.val i) := by
  sorry


theorem physical_pair_chart_atom_bound {Ω A B : Type*} [Fintype A] [Fintype B]
    (e : (A × A) ≃ B) (S : Finset Ω) (f g : Ω → A) (M : ℝ)
    (hbound : ∀ b, ((S.filter (fun ω => e (f ω,g ω) = b)).card : ℝ)/S.card ≤ M/Fintype.card B)
    (a a' : A) :
    ((S.filter (fun ω => f ω = a ∧ g ω = a')).card : ℝ)/S.card ≤ M/(Fintype.card A : ℝ)^2 := by
  sorry


theorem binary_inflation_moment_from_exceptional {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (ell : ℕ) (η : ℝ)
    (herror : (∑ x : Ω, if 0 < W x then
      μ x*Real.exp ((((ell-1 : ℕ) : ℝ)*Real.log 2)*W x) else 0) ≤ η) :
    (∑ x : Ω, μ x*(2 : ℝ)^(W x*(ell-1))) ≤ 1+η := by
  sorry


theorem physical_candidate_zero_event_of_dimension_tails {Ω C A : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype A] [Nonempty A]
    (S : Finset Ω) (hS : S.Nonempty) (ν : C → ℝ)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (F : Ω → C → A) (w : C → ℕ) (wpair : C → C → ℕ) (ell d q₀ : ℕ)
    (ε H β c z : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hW : ∀ a b, wpair a b ≤ d)
    (ht : 0 ≤ ((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ β-((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z) (hcost : (((ell-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : H-(β-((ell-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (hpositive : (∑ a : C, if 0 < w a then ν a else 0) ≤ Real.exp (-c*z))
    (hpairpositive : (∑ a : C, ∑ b : C, if 0 < wpair a b then ν a*ν b else 0) ≤ Real.exp (-c*z))
    (htail : ∀ q : ℕ, q₀ < q →
      (∑ a : C, ∑ b : C, if q ≤ wpair a b then ν a*ν b else 0) ≤ Real.exp (H-β*q))
    (hsingle : ∀ a, w a = 0 → ∀ x,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((S.filter (fun ω => F ω a = x)).card : ℝ)/S.card)
    (hpair : ∀ a b x y,
      ((S.filter (fun ω => F ω a = x ∧ F ω b = y)).card : ℝ)/S.card ≤
        (1+ε)*(2 : ℝ)^(wpair a b*(ell-1))/(Fintype.card A : ℝ)^2)
    (P : Finset A) (hP : P.Nonempty) :
    ((S.filter (fun ω => ¬∃ a : C, 0 < ν a ∧ F ω a ∈ P)).card : ℝ)/S.card ≤
      3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) := by
  sorry


theorem normalized_class_pair_law {Ω : Type*} [DecidableEq Ω]
    (T : Finset Ω) (μ : Ω → ℝ) (x y : Ω) :
    (if x ∈ T then μ x/(∑ a ∈ T, μ a) else 0)*(if y ∈ T then μ y/(∑ a ∈ T, μ a) else 0) =
      if (x,y) ∈ T.product T then
        μ x*μ y/(∑ ab ∈ T.product T, μ ab.1*μ ab.2) else 0 := by
  sorry


theorem exists_paired_coefficient_equiv (m : ℕ) :
    ∃ e : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] (Fin (m+m) → ZMod 2),
      (∀ x y i, e (x,y) (Fin.castAdd m i) = x i) ∧
      (∀ x y i, e (x,y) (Fin.natAdd m i) = y i) := by
  sorry


theorem protected_restriction_kernel {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Module.Finite (ZMod 2) E]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) :
    D.dualCoannihilator.dualRestrict.ker = D := by
  sorry


theorem reindexed_pair_class_law {Ω Ξ : Type*} [DecidableEq Ω] [DecidableEq Ξ]
    (e : Ω × Ω ≃ Ξ) (T : Finset Ω) (μ : Ω → ℝ) (w : Ξ → ℝ)
    (hw : ∀ x y, w (e (x,y)) = μ x*μ y) (x y : Ω) :
    (if e (x,y) ∈ (T.product T).image e then
      w (e (x,y))/(∑ z ∈ (T.product T).image e, w z) else 0) =
      (if x ∈ T then μ x/(∑ z ∈ T, μ z) else 0)*
      (if y ∈ T then μ y/(∑ z ∈ T, μ z) else 0) := by
  sorry


theorem doubled_packet_coordinate_laws (m : ℕ) {Ω E : Type*} [Fintype Ω]
    [DecidableEq E] (μ : Fin m → Ω → ℝ) (f : Fin m → Ω → E) (p : ℝ)
    (hμ : ∀ j x, 0 ≤ μ j x) (hmass : ∀ j, (∑ x, μ j x) = 1)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p) :
    (∀ j x, 0 ≤ Fin.addCases (motive := fun _ : Fin (m+m) => Ω → ℝ) μ μ j x) ∧
    (∀ j, (∑ x, Fin.addCases (motive := fun _ : Fin (m+m) => Ω → ℝ) μ μ j x) = 1) ∧
    (∀ j a, (∑ x : Ω, if Fin.addCases (motive := fun _ : Fin (m+m) => Ω → E) f f j x = a then Fin.addCases (motive := fun _ : Fin (m+m) => Ω → ℝ) μ μ j x else 0) ≤ p) := by
  sorry


theorem exists_doubled_packet_maps (m : ℕ) {Ω E Q : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup Q] [Module (ZMod 2) Q]
    (f : Fin m → Ω → E)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (e : ((Fin m → Ω) × (Fin m → Ω)) ≃ (Fin (m+m) → Ω))
    (hl : ∀ x y i, e (x,y) (Fin.castAdd m i) = x i)
    (hr : ∀ x y i, e (x,y) (Fin.natAdd m i) = y i)
    (ec : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] (Fin (m+m) → ZMod 2))
    (hcl : ∀ x y i, ec (x,y) (Fin.castAdd m i) = x i)
    (hcr : ∀ x y i, ec (x,y) (Fin.natAdd m i) = y i) :
    ∃ F₂ : (Fin (m+m) → Ω) → (Fin (m+m) → ZMod 2) →ₗ[ZMod 2] E,
    ∃ π₂ : (Fin (m+m) → ZMod 2) →ₗ[ZMod 2] (Q × Q),
      (∀ ω v, F₂ ω v = ∑ j, v j • Fin.addCases (motive := fun _ : Fin (m+m) => Ω → E) f f j (ω j)) ∧
      (∀ x y v w, F₂ (e (x,y)) (ec (v,w)) = F x v+F y w) ∧
      (∀ v w, π₂ (ec (v,w)) = (π v,π w)) := by
  sorry


theorem paired_exceptional_span_reindex {V U Q E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup Q] [Module (ZMod 2) Q] [AddCommGroup E] [Module (ZMod 2) E]
    (ec : (V × V) ≃ₗ[ZMod 2] U) (π : V →ₗ[ZMod 2] Q)
    (π₂ : U →ₗ[ZMod 2] Q × Q) (L M : V →ₗ[ZMod 2] E) (N : U →ₗ[ZMod 2] E)
    (hπ : ∀ v w, π₂ (ec (v,w)) = (π v,π w))
    (hN : ∀ v w, N (ec (v,w)) = L v+M w) (S : Set E) :
    Submodule.span (ZMod 2) (π₂ '' {u : U | N u ∈ S}) =
      Submodule.span (ZMod 2) ((π.prodMap π) '' {vw : V × V | L vw.1+M vw.2 ∈ S}) := by
  sorry


theorem paired_terminal_exceptional_dimension_tails (m : ℕ) {Ω E Q : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u a b c z H B : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset E) (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ v, π v ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω v,C ω v) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (S.card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (W : (Fin m → Ω) → (Fin m → Ω) → ℕ)
    (hW : ∀ x y, W x y = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((π.prodMap π) ''
        {vw : (Fin m → ZMod 2) × (Fin m → ZMod 2) | F x vw.1+F y vw.2 ∈ S}))) :
    (∑ x, ∑ y, if 0 < W x y then ν x*ν y else 0) ≤ Real.exp (-c*z) ∧
    ∀ q : ℕ, (∑ x, ∑ y, if q ≤ W x y then ν x*ν y else 0) ≤
      Real.exp (2*H-(b*z)*q) := by
  sorry


theorem terminal_physical_candidate_zero_event (m ell q₀ : ℕ) {Ω E Q R A : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [Fintype R] [DecidableEq R] [Fintype A] [Nonempty A]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u a b c z H B ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset E) (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ v, π v ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω v,C ω v) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (S.card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z) (hcost : (((ell-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((ell-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (W : (Fin m → Ω) → ℕ)
    (hW : ∀ ω, W ω = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v | F ω v ∈ S})))
    (W₂ : (Fin m → Ω) → (Fin m → Ω) → ℕ)
    (hW₂ : ∀ x y, W₂ x y = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((π.prodMap π) ''
        {vw : (Fin m → ZMod 2) × (Fin m → ZMod 2) | F x vw.1+F y vw.2 ∈ S})))
    (rowBank : Finset R) (hrowBank : rowBank.Nonempty) (G : R → (Fin m → Ω) → A)
    (hsingle : ∀ ω, W ω = 0 → ∀ x,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((rowBank.filter (fun ρ => G ρ ω = x)).card : ℝ)/rowBank.card)
    (hpair : ∀ ω η x y,
      ((rowBank.filter (fun ρ => G ρ ω = x ∧ G ρ η = y)).card : ℝ)/rowBank.card ≤
        (1+ε)*(2 : ℝ)^(W₂ ω η*(ell-1))/(Fintype.card A : ℝ)^2)
    (P : Finset A) (hP : P.Nonempty) :
    ((rowBank.filter (fun ρ => ¬∃ ω, 0 < ν ω ∧ G ρ ω ∈ P)).card : ℝ)/rowBank.card ≤
      3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) := by
  sorry


theorem finite_registered_exceptional_dimension_identity {V B E F : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
    (π : V →ₗ[ZMod 2] B) (hπ : Function.Surjective π)
    (L : V →ₗ[ZMod 2] E) (R : E →ₗ[ZMod 2] F)
    (D : Submodule (ZMod 2) E) (hker : R.ker = D) (φ : B →ₗ[ZMod 2] F)
    (hφ : ∀ v, φ (π v) = R (L v)) (S : Finset E) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {b : B | φ b ∈ (S.image R)+(S.image R)}) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (π '' {v : V | L v ∈ (D : Set E).toFinset+S+S})) := by
  sorry

theorem exists_conditioned_incidence_atom_chart {I E R : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (v : E) (x₀ : ∀ i, X i) (hx₀ : (∑ i, f i (x₀ i)) = v)
    (A : E →ₗ[ZMod 2] R)
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) R)) [Fintype T]
    (S : Finset (Module.Dual (ZMod 2) E))
    (hT : ∀ w, w.comp A ∈ S+S → w ∈ T)
    (δ M Z ε : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card E : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |binaryFourier (f i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) E,
      |binaryFourier (f i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) E) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε) :
    ∃ G : (∀ i, X i) → sumZeroRowSpace (I := I) (E := R),
      (∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
        ∀ i, (G x).val i = A (f i (x i)-f i (x₀ i))) ∧
      ∀ y, ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
          (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        (1-ε)/(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ) ≤
          ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
            (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card) := by
  sorry


theorem conditioned_incidence_atom_bounds_of_rows {I E R : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (v : E) (x₀ : ∀ i, X i) (hx₀ : (∑ i, f i (x₀ i)) = v)
    (A : E →ₗ[ZMod 2] R)
    (G : (∀ i, X i) → sumZeroRowSpace (I := I) (E := R))
    (offset : sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (G x).val i = A (f i (x i)-f i (x₀ i))+offset.val i)
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) R)) [Fintype T]
    (S : Finset (Module.Dual (ZMod 2) E))
    (hT : ∀ w, w.comp A ∈ S+S → w ∈ T)
    (δ M Z ε : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card E : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |binaryFourier (f i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) E,
      |binaryFourier (f i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) E) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε) :
    ∀ y, ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
          (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        (1-ε)/(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ) ≤
          ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
            (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card) := by
  sorry


theorem conditioned_incidence_pair_atom_bound {I E R : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (v : E) (x₀ : ∀ i, X i) (hx₀ : (∑ i, f i (x₀ i)) = v)
    (A B : E →ₗ[ZMod 2] R)
    (G H : (∀ i, X i) → sumZeroRowSpace (I := I) (E := R))
    (offsetG offsetH : sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (G x).val i = A (f i (x i)-f i (x₀ i))+offsetG.val i)
    (hH : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (H x).val i = B (f i (x i)-f i (x₀ i))+offsetH.val i)
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) (R × R))) [Fintype T]
    (S : Finset (Module.Dual (ZMod 2) E))
    (hT : ∀ w, w.comp (A.prod B) ∈ S+S → w ∈ T)
    (δ M Z ε : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card E : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |binaryFourier (f i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) E,
      |binaryFourier (f i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R × R))*
        ((Fintype.card (Module.Dual (ZMod 2) E) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (y y' : sumZeroRowSpace (I := I) (E := R)) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y ∧ H x = y')).card : ℝ)/
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          (Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)^2 := by
  sorry


theorem incidence_physical_exceptional_dimension {C Q V R : Type*}
    [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup Q] [Module (ZMod 2) Q]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup R] [Module (ZMod 2) R]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [DecidableEq (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (π : C →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (L : C →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (A : D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ c x, e (π c) (A x) = L c x.val)
    (S : Finset (Module.Dual (ZMod 2) V)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {ψ : Module.Dual (ZMod 2) R | ψ.comp A ∈
        S.image D.dualCoannihilator.dualRestrict+S.image D.dualCoannihilator.dualRestrict}) =
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (π '' {c : C | L c ∈ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S})) := by
  sorry


theorem exists_registered_physical_incidence_map {C V : Type*}
    [AddCommGroup C] [Module (ZMod 2) C] [Module.Finite (ZMod 2) C]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) C)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : C →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hK : ∀ c ∈ K, L c ∈ D) :
    ∃ A : D.dualCoannihilator →ₗ[ZMod 2] Module.Dual (ZMod 2) (C ⧸ K),
      ∀ c x, A x (K.mkQ c) = L c x.val := by
  sorry


theorem supported_terminal_physical_candidate_zero_event (m ell q₀ : ℕ) {Ω E Q R A : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [Fintype R] [DecidableEq R] [Fintype A] [Nonempty A]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u a b c z H B ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset E) (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ v, π v ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω v,C ω v) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (S.card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z) (hcost : (((ell-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((ell-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (W : (Fin m → Ω) → ℕ)
    (hW : ∀ ω, W ω = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v | F ω v ∈ S})))
    (W₂ : (Fin m → Ω) → (Fin m → Ω) → ℕ)
    (hW₂ : ∀ x y, W₂ x y = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((π.prodMap π) ''
        {vw : (Fin m → ZMod 2) × (Fin m → ZMod 2) | F x vw.1+F y vw.2 ∈ S})))
    (rowBank : Finset R) (hrowBank : rowBank.Nonempty) (G : R → (Fin m → Ω) → A)
    (hsingle : ∀ ω, 0 < ν ω → W ω = 0 → ∀ x,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((rowBank.filter (fun ρ => G ρ ω = x)).card : ℝ)/rowBank.card)
    (hpair : ∀ ω η, 0 < ν ω → 0 < ν η → ∀ x y,
      ((rowBank.filter (fun ρ => G ρ ω = x ∧ G ρ η = y)).card : ℝ)/rowBank.card ≤
        (1+ε)*(2 : ℝ)^(W₂ ω η*(ell-1))/(Fintype.card A : ℝ)^2)
    (P : Finset A) (hP : P.Nonempty) :
    ((rowBank.filter (fun ρ => ¬∃ ω, 0 < ν ω ∧ G ρ ω ∈ P)).card : ℝ)/rowBank.card ≤
      3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) := by
  sorry


theorem finite_terminal_incidence_replacement (m q₀ : ℕ) {Ω I V Q R : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)] [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B ε δ M Z : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, π w ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (A : (Fin m → Ω) → D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ ω, 0 < ν ω → ∀ w x, e (π w) (A ω x) = F ω w x.val)
    (G : (∀ i, X i) → (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (offset : (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ ω, 0 < ν ω →
      ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v),
      ∀ i, (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hrowSmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hrowSmall₂ : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (hbudget₂ : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R × R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (P : Finset (sumZeroRowSpace (I := I) (E := R))) (hP : P.Nonempty) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ¬∃ ω, 0 < ν ω ∧ G x ω ∈ P)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) := by
  sorry


theorem incidence_fourier_exponential_budget (ell a q nominal frequencies : ℕ) (θ M Z : ℝ)
    (hθ : 128 ≤ θ) (hM : 0 ≤ M) (hZ : 1/2 ≤ Z)
    (hell : (ell : ℝ)*(2 : ℝ)^a ≤ Real.exp ((1/16 : ℝ)*θ))
    (hmoment : M ≤ Real.exp ((1/16 : ℝ)*θ))
    (hcards : (nominal : ℝ)*frequencies ≤ Real.exp ((1/2 : ℝ)*θ*q-(1/4 : ℝ)*θ)) :
    (ell : ℝ)*((2 : ℝ)^a*Real.exp (-(1/2 : ℝ)*θ)) ≤ 1/2 ∧
    2*(M/Z)*ell*(2 : ℝ)^a*Real.exp (-(1/2 : ℝ)*θ)+
      (nominal : ℝ)*((frequencies : ℝ)*Real.exp (-(1/2 : ℝ)*θ)^q/Z) ≤
        Real.exp (-(1/8 : ℝ)*θ) := by
  sorry


theorem finite_terminal_incidence_replacement_exponential (m q₀ : ℕ) {Ω I V Q R : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)] [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B ε δ M Z : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, π w ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (A : (Fin m → Ω) → D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ ω, 0 < ν ω → ∀ w x, e (π w) (A ω x) = F ω w x.val)
    (G : (∀ i, X i) → (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (offset : (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ ω, 0 < ν ω →
      ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v),
      ∀ i, (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hrowSmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hrowSmall₂ : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (hbudget₂ : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R × R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (θ : ℝ) (hθ : 128 ≤ θ) (hεbound : ε ≤ Real.exp (-θ/8)) (hθz : θ ≤ 4*c*z)
    (P : Finset (sumZeroRowSpace (I := I) (E := R))) (hP : P.Nonempty) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ¬∃ ω, 0 < ν ω ∧ G x ω ∈ P)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      Real.exp (-θ/16) := by
  sorry


theorem physical_candidate_finite_family_exponential_bound {Ω C A B : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype B]
    (S : Finset Ω) (ν : C → ℝ) (F : Ω → C → A)
    (P : B → Finset A) (allowed : B → Prop) (θ : ℝ)
    (hcard : (Fintype.card B : ℝ) ≤ Real.exp (θ/32))
    (hfailure : ∀ b, allowed b → (P b).Nonempty →
      ((S.filter (fun ω => ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/16)) :
    ((S.filter (fun ω => ∃ b, allowed b ∧ (P b).Nonempty ∧
      ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/32) := by
  sorry


theorem weight_frozen_table_exponential_card {I J : Type*} [Fintype I] [Fintype J] (m : ℕ) :
    (Fintype.card ((I → Fin (m+1)) × (I → J → ZMod 2)) : ℝ) =
      Real.exp ((Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
        ((Fintype.card I*Fintype.card J : ℕ) : ℝ)*Real.log 2) := by
  sorry


theorem frozen_weight_affine_event_nonempty {I J C : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (S : Finset C)
    (π : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ S} → ZMod 2))
    (hπ : ∀ w l, π w l = w l.val) (D R : ℕ)
    (hn : 2 ≤ Fintype.card C) (hdeleted : (S.card : ℝ) ≤ (Fintype.card C : ℝ)/12)
    (hdistance : ∀ w ∈ K.map π, w ≠ 0 → w ≠ (fun _ => 1) →
      D+1 ≤ min (Finset.univ.filter (fun l => w l = 1)).card
        (Fintype.card {l : C // l ∉ S}-(Finset.univ.filter (fun l => w l = 1)).card))
    (hRD : 2*R < D+1) (hRn : 2*R < Fintype.card {l : C // l ∉ S})
    (hcode : (2 : ℝ)^Module.finrank (ZMod 2) (K.map π) *
      ((Real.exp 1^2/Real.sqrt (2*Real.pi))*Real.sqrt (Fintype.card {l : C // l ∉ S})*
        Real.exp (-Real.log (8/5 : ℝ)*R)) ≤ 1/8)
    (w : I → ℕ) (z : J → ℕ)
    (hw : ∀ i, (Fintype.card C : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*Fintype.card C/3)
    (hz : ∀ j, (Fintype.card C : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*Fintype.card C/3)
    (u : I → C → ZMod 2) (v : J → C → ZMod 2)
    (hu : ∀ i, (∑ l, u i l) = (w i : ZMod 2)) (hv : ∀ j, (∑ l, v j l) = (z j : ZMod 2))
    (ε ε₁ ε₂ : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hmix₁ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card I ≤ ε)
    (hmix₂ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) :
    (Finset.univ.filter (fun M : {M : (I ⊕ J) → C → ZMod 2 //
      (∑ a, M a) = (∑ i, u i)+(∑ j, v j) ∧
      ∀ a q, q ∈ K → (∑ l, q l*M a l) = ∑ l, q l*Sum.elim u v a l} =>
      (∀ i l, l ∈ S → M.val (Sum.inl i) l = u i l) ∧
      (∀ j l, l ∈ S → M.val (Sum.inr j) l = v j l) ∧
      (∀ i, (Finset.univ.filter (fun l => M.val (Sum.inl i) l = 1)).card = w i) ∧
      (∀ j, (Finset.univ.filter (fun l => M.val (Sum.inr j) l = 1)).card = z j) ∧
      ∀ l : {l : C // l ∉ S},
        |((∑ i, if M.val (Sum.inl i) l.val = 1 then (1 : ℝ) else 0)+
            (∑ j, if M.val (Sum.inr j) l.val = 1 then (1 : ℝ) else 0))-
          ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S})+
            (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S}))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*
          ((2 : ℝ)^Module.finrank (ZMod 2) (K.map π)*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
            Real.sqrt (Fintype.card {l : C // l ∉ S})*Real.exp (-Real.log (8/5 : ℝ)*D))))).Nonempty := by
  sorry


theorem exists_affine_code_row_chart {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2))
    (e : (C → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C → ZMod 2))
    (he : ∀ a x, e a x = ∑ l, a l*x l) (ref : I → C → ZMod 2) :
    ∃ chart : {M : I → C → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} ≃
        sumZeroRowSpace (I := I) (E := (K.map e.toLinearMap).dualCoannihilator),
      ∀ M i l, ((chart M).val i).val l = M.val i l-ref i l := by
  sorry


theorem affine_code_row_domain_card {I C : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2))
    (e : (C → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C → ZMod 2))
    (he : ∀ a x, e a x = ∑ l, a l*x l) (ref : I → C → ZMod 2) :
    Nat.card {M : I → C → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} =
      2^((Fintype.card I-1)*(Fintype.card C-Module.finrank (ZMod 2) K)) := by
  sorry


theorem exists_coefficient_quotient_duality_with_evaluation {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    [Module.Finite (ZMod 2) E]
    (e : V ≃ₗ[ZMod 2] Module.Dual (ZMod 2) E) (K : Submodule (ZMod 2) V) :
    ∃ q : (V ⧸ K) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator,
      ∀ v x, q (K.mkQ v) x = e v x.val := by
  sorry


theorem exists_protected_incidence_row_map {J V : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : J → Module.Dual (ZMod 2) V)
    (hK : ∀ a ∈ K, (∑ j, a j • L j) ∈ D) :
    ∃ A : D.dualCoannihilator →ₗ[ZMod 2] (K.map e.toLinearMap).dualCoannihilator,
      ∀ x j, (A x).val j = L j x.val := by
  sorry


theorem protected_incidence_coefficient_pairing {J V : Type*} [Fintype J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : J → Module.Dual (ZMod 2) V)
    (F : (J → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ a, F a = ∑ j, a j • L j)
    (A : D.dualCoannihilator →ₗ[ZMod 2] (K.map e.toLinearMap).dualCoannihilator)
    (hA : ∀ x j, (A x).val j = L j x.val)
    (q : ((J → ZMod 2) ⧸ K) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator)
    (hq : ∀ a x, q (K.mkQ a) x = e a x.val) :
    ∀ a x, q (K.mkQ a) (A x) = F a x.val := by
  sorry


theorem affine_physical_incidence_chart_difference {I J V : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (ref : I → J → ZMod 2)
    (chart : {M : I → J → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*M i j) = ∑ j, a j*ref i j} ≃
        sumZeroRowSpace (I := I) (E := (K.map e.toLinearMap).dualCoannihilator))
    (hchart : ∀ M i j, ((chart M).val i).val j = M.val i j-ref i j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : J → Module.Dual (ZMod 2) V) (c : I → J → ZMod 2)
    (x x₀ : I → D.dualCoannihilator)
    (M N : {M : I → J → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*M i j) = ∑ j, a j*ref i j})
    (hM : ∀ i j, M.val i j = L j (x i).val+c i j)
    (hN : ∀ i j, N.val i j = L j (x₀ i).val+c i j)
    (A : D.dualCoannihilator →ₗ[ZMod 2] (K.map e.toLinearMap).dualCoannihilator)
    (hA : ∀ y j, (A y).val j = L j y.val) :
    ∀ i, (chart M).val i = A (x i-x₀ i)+(chart N).val i := by
  sorry


theorem positive_terminal_uniform_bank_support (m : ℕ) {Ω : Type*} [Fintype Ω]
    (banks : Fin m → Finset Ω) (T : Finset (Fin m → Ω)) (ν : (Fin m → Ω) → ℝ)
    (hν : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, if ω j ∈ banks j then (1 : ℝ)/(banks j).card else 0)/
        (∑ η ∈ T, ∏ j, if η j ∈ banks j then (1 : ℝ)/(banks j).card else 0) else 0)
    (ω : Fin m → Ω) (hω : 0 < ν ω) :
    ω ∈ T ∧ ∀ j, ω j ∈ banks j := by
  sorry

theorem exists_uniform_bounded_balanced_directions :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, Even (n+1) →
      ∃ (J : ℕ) (v : (Fin J ⊕ Fin n) → Fin (n+1) → ℤ),
        n+1 ≤ J ∧ (J : ℝ) ≤ C*(n+1) ∧
        (∀ j i, v j i = -1 ∨ v j i = 0 ∨ v j i = 1) ∧
        (∀ j, ∑ i, v j i = 0) ∧
        ∀ M : ℝ, 0 ≤ M →
          let K := ⌈M/(c*Real.sqrt (n+1 : ℕ))⌉₊
          let H := ⌈Real.sqrt (4*(J : ℝ)*Real.log (4*(n+1 : ℕ)+4))⌉₊
          ∀ u : Fin (n+1) → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
            ∃ coeff : (Fin J ⊕ Fin n) → ℤ,
              (∀ j, |coeff j| ≤ (Sum.elim (fun _ : Fin J => K) (fun _ : Fin n => H) j : ℤ)) ∧
              ∀ i, u i = ∑ j, coeff j*v j i := by
  sorry


theorem exists_uniform_balanced_direction_capacity :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, Even (n+1) →
      ∃ (J : ℕ) (v : (Fin J ⊕ Fin n) → Fin (n+1) → ℤ),
        (J : ℝ) ≤ B*(n+1) ∧
        (∀ j i, v j i = -1 ∨ v j i = 0 ∨ v j i = 1) ∧ (∀ j, ∑ i, v j i = 0) ∧
        ∀ M : ℝ, ((n+1 : ℕ) : ℝ) ≤ M →
          ((n+1 : ℕ) : ℝ)*Real.sqrt (Real.log (4*((n+1 : ℕ) : ℝ)+4)) ≤ M →
          ∃ cap : (Fin J ⊕ Fin n) → ℕ,
            ((2*(∑ j, cap j) : ℕ) : ℝ) ≤ B*M*Real.sqrt (n+1 : ℕ) ∧
            ∀ u : Fin (n+1) → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
              ∃ coeff : (Fin J ⊕ Fin n) → ℤ, (∀ j, |coeff j| ≤ (cap j : ℤ)) ∧
                ∀ i, u i = ∑ j, coeff j*v j i := by
  sorry


theorem complete_reserve_selection_degree {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (f : C → A) (hf : Function.Injective f)
    (hcomplete : ∀ c a, G.Adj (Sum.inr (f c)) (Sum.inr a) → ∃ c', f c' = a) (c : C) :
    (G.comap (Sum.map id f)).degree (Sum.inr c) = G.degree (Sum.inr (f c)) := by
  sorry


theorem two_alternative_block_selection_degree {B A : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (G : SimpleGraph (B ⊕ (Bool × A)))
    (hcross : ∀ a b, ¬G.Adj (Sum.inr (false,a)) (Sum.inr (true,b))) (b : Bool) (a : A) :
    (G.comap (Sum.map id (fun c : A => (b,c)))).degree (Sum.inr a) = G.degree (Sum.inr (b,a)) := by
  sorry


theorem independent_reserve_selection_degree {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (hind : ∀ a b, ¬G.Adj (Sum.inr a) (Sum.inr b))
    (f : C → A) (c : C) :
    (G.comap (Sum.map id f)).degree (Sum.inr c) = G.degree (Sum.inr (f c)) := by
  sorry


theorem reserve_selection_base_degree_sum {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (H : SimpleGraph B)
    (hbase : ∀ x y, G.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y)
    (f : C → A) (b : B) :
    ((G.comap (Sum.map id f)).degree (Sum.inl b) : ℤ) =
      (H.degree b : ℤ)+∑ c : C, if G.Adj (Sum.inl b) (Sum.inr (f c)) then (1 : ℤ) else 0 := by
  sorry


theorem exists_integer_transfer_graph_assembly {K I O : Type*}
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (heven : Even (Fintype.card I)) (v : K → I → ℤ)
    (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1) (hzero : ∀ k, ∑ i, v k i = 0)
    (cap : K → ℕ) (R : (Σ k, Fin (cap k)) → Bool → Finset O) (H : SimpleGraph (I ⊕ O)) :
    ∃ Γ : SimpleGraph ((I ⊕ O) ⊕ (Σ u : (Σ k, Fin (cap k)), Bool × Bool)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ a b, ¬Γ.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ u b a, Γ.degree (Sum.inr ⟨u,(b,a)⟩) = Fintype.card I/2+(R u b).card) ∧
      Fintype.card ((Σ k, Fin (cap k)) × Bool) = 2*(∑ k, cap k) ∧
      ∀ coeff : K → ℤ, (∀ k, |coeff k| ≤ (cap k : ℤ)) →
      ∃ s : (Σ k, Fin (cap k)) → Bool → Bool,
        Function.Injective (fun p : ((Σ k, Fin (cap k)) × Bool) =>
          (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))) ∧
        (∀ u b,
          (Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree (Sum.inr (u,b)) =
              Fintype.card I/2+(R u b).card) ∧
        (∀ o : O,
          ((Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inr o)) : ℤ) =
            (H.degree (Sum.inr o) : ℤ)+∑ u : (Σ k, Fin (cap k)), ∑ b : Bool,
              if o ∈ R u b then (1 : ℤ) else 0) ∧
        ∀ i : I,
          ((Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inl i)) : ℤ) - (H.degree (Sum.inl i) : ℤ) - Fintype.card (Σ k, Fin (cap k)) =
            ∑ k, coeff k*v k i := by
  sorry


theorem exists_paired_panel_graph_assembly {J I O : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p q : J → ℕ) (d : ℕ) (hp : ∀ j, p j ≤ d) (hq : ∀ j, q j ≤ d)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset I)
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (R : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset O)
    (hRp : ∀ u a, (R u (Sum.inl a)).card = d-q u.1)
    (hRq : ∀ u a, (R u (Sum.inr a)).card = d-p u.1)
    (ℓ : J → I → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : (Fin (p j) ⊕ Fin (q j)), if i ∈ C j a then (1 : ℤ) else 0)
    (H : SimpleGraph (I ⊕ O)) :
    ∃ Γ : SimpleGraph ((I ⊕ O) ⊕ (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ u b a, Γ.degree (Sum.inr ⟨u,(b,a)⟩) = d) ∧
      Fintype.card (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) = ∑ j, 2*(p j+q j) ∧
      ∀ δ : J → ℤ, (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) →
      ∃ s : J → Bool → Bool,
        Function.Injective (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
          (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))) ∧
        (∀ u a,
          (Γ.comap (Sum.map id (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
            (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))))).degree
              (Sum.inr ⟨u,a⟩) = d) ∧
        (∀ o : O,
          ((Γ.comap (Sum.map id (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
            (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))))).degree
              (Sum.inl (Sum.inr o)) : ℤ) = (H.degree (Sum.inr o) : ℤ)+
                ∑ u : J × Bool, ∑ a : (Fin (p u.1) ⊕ Fin (q u.1)), if o ∈ R u a then (1 : ℤ) else 0) ∧
        ∀ i : I,
          ((Γ.comap (Sum.map id (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
            (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))))).degree
              (Sum.inl (Sum.inl i)) : ℤ) - (H.degree (Sum.inl i) : ℤ) - (∑ j, ℓ j i) = ∑ j, δ j*ℓ j i := by
  sorry


theorem panel_controller_incidence_total {I : Type*} [Fintype I] [DecidableEq I]
    (p q : ℕ) (C : Fin p ⊕ Fin q → Finset I)
    (hCp : ∀ a, (C (Sum.inl a)).card = q) (hCq : ∀ a, (C (Sum.inr a)).card = p) :
    (∑ i : I, ∑ a : Fin p ⊕ Fin q, if i ∈ C a then (1 : ℤ) else 0) = 2*(p : ℤ)*q := by
  sorry


theorem panel_family_baseline_mean_bound {J : Type*} [Fintype J]
    (t : ℝ) (ht : 0 < t) (p q : J → ℕ)
    (hp : ∀ j, (p j : ℝ) ≤ t/8) (hq : ∀ j, (q j : ℝ) ≤ t/8) :
    0 ≤ (∑ j, 2*(p j : ℝ)*q j)/t ∧
      (∑ j, 2*(p j : ℝ)*q j)/t ≤ (∑ j, 2*((p j : ℝ)+q j))/16 := by
  sorry


theorem exists_reserve_graph_amalgamation {K B : Type*} [Fintype K] [DecidableEq K]
    [Fintype B] [DecidableEq B] {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (H : SimpleGraph B) (G : ∀ k, SimpleGraph (B ⊕ A k)) :
    ∃ Γ : SimpleGraph (B ⊕ (Σ k, A k)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ k x a, Γ.Adj (Sum.inl x) (Sum.inr ⟨k,a⟩) ↔ (G k).Adj (Sum.inl x) (Sum.inr a)) ∧
      (∀ k a b, Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inr ⟨k,b⟩) ↔ (G k).Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ k l, k ≠ l → ∀ a b, ¬Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inr ⟨l,b⟩)) ∧
      ∀ k a, Γ.degree (Sum.inr ⟨k,a⟩) = (G k).degree (Sum.inr a) := by
  sorry


theorem exists_balanced_reserve_ordinary_sets {P : Type*} [Fintype P]
    (h : ℕ) (hh : 0 < h) (d : P → ℕ) (hd : ∀ p, d p ≤ h) :
    ∃ R : P → Finset (Fin h), (∀ p, (R p).card = d p) ∧ ∀ o : Fin h,
      |((∑ p : P, if o ∈ R p then (1 : ℕ) else 0) : ℝ)-
        (∑ p : P, (d p : ℝ))/h| ≤ 1 := by
  sorry


theorem selected_closed_reserve_degree {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (G : SimpleGraph (B ⊕ A)) (S : Finset A)
    (hclosed : ∀ a ∈ S, ∀ b, G.Adj (Sum.inr a) (Sum.inr b) → b ∈ S) (a : S) :
    (G.comap (Sum.map id (fun x : S => x.val))).degree (Sum.inr a) = G.degree (Sum.inr a.val) := by
  sorry


theorem selected_reserve_base_degree {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (G : SimpleGraph (B ⊕ A)) (H : SimpleGraph B)
    (hbase : ∀ x y, G.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) (S : Finset A) (b : B) :
    (G.comap (Sum.map id (fun x : S => x.val))).degree (Sum.inl b) =
      H.degree b+(S.filter (fun a => G.Adj (Sum.inl b) (Sum.inr a))).card := by
  sorry


theorem uniform_weight_table_replacement_bound {Ω C A I J : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype I] [Fintype J]
    (m : ℕ) (S : Finset Ω) (ν : C → ℝ) (F : Ω → C → A)
    (P : ((I → Fin (m+1)) × (I → J → ZMod 2)) → Finset A) (θ : ℝ)
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*Fintype.card J : ℕ) : ℝ)*Real.log 2 ≤ θ/32)
    (hfailure : ∀ b, (P b).Nonempty →
      ((S.filter (fun ω => ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/16)) :
    ((S.filter (fun ω => ∃ b, (P b).Nonempty ∧
      ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/32) := by
  sorry


theorem exists_zero_sum_transfer_reserve {K : Type*} [Fintype K] [DecidableEq K]
    (t h d : ℕ) (ht : Even t) (hh : 0 < h) (hd : t/2 ≤ d) (hord : d-t/2 ≤ h)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ) (M : ℝ)
    (hrepr : ∀ u : Fin t → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
      ∃ coeff : K → ℤ, (∀ k, |coeff k| ≤ (cap k : ℤ)) ∧ ∀ i, u i = ∑ k, coeff k*v k i)
    (H : SimpleGraph (Fin t ⊕ Fin h)) :
    ∃ Γ : SimpleGraph ((Fin t ⊕ Fin h) ⊕ (Σ u : (Σ k, Fin (cap k)), Bool × Bool)),
    ∃ load : Fin h → ℕ,
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ a b, ¬Γ.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ u b a, Γ.degree (Sum.inr ⟨u,(b,a)⟩) = d) ∧
      Fintype.card ((Σ k, Fin (cap k)) × Bool) = 2*(∑ k, cap k) ∧
      (∀ o : Fin h, |(load o : ℝ)-((2*(∑ k, cap k) : ℕ) : ℝ)*(d-t/2 : ℕ)/h| ≤ 1) ∧
      ∀ u : Fin t → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
      ∃ s : (Σ k, Fin (cap k)) → Bool → Bool,
        Function.Injective (fun p : ((Σ k, Fin (cap k)) × Bool) =>
          (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))) ∧
        (∀ a b,
          (Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree (Sum.inr (a,b)) = d) ∧
        (∀ o : Fin h,
          (Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inr o)) = H.degree (Sum.inr o)+load o) ∧
        ∀ i : Fin t,
          ((Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inl i)) : ℤ) - (H.degree (Sum.inl i) : ℤ) - Fintype.card (Σ k, Fin (cap k)) = u i := by
  sorry

theorem conditional_center_degree_tail {I Ω X : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [Fintype X]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (μ : I → Ω → ℝ) (hμ : ∀ i y, 0 ≤ μ i y) (hmass : ∀ i, (∑ y, μ i y) = 1)
    (edge : X → I → Ω → ℝ) (hedge : ∀ x i y, 0 ≤ edge x i y ∧ edge x i y ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ ε η C : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hbad : (∑ x : X, if bad x then μ₀ x else 0) ≤ η)
    (hmean : ∀ x, ¬bad x → ∀ i, |(∑ y, μ i y*edge x i y)-1/2| ≤ δ)
    (ν : (X × (I → Ω)) → ℝ)
    (hdensity : ∀ xy, ν xy ≤ C*(μ₀ xy.1*∏ i, μ i (xy.2 i))) :
    (∑ xy : X × (I → Ω), if ε+(Fintype.card I : ℝ)*δ ≤
      |(∑ i, edge xy.1 i (xy.2 i))-(Fintype.card I : ℝ)/2| then ν xy else 0) ≤
        C*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem directed_group_edge_duplicate_count {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (e : S × I) :
    (Finset.univ.filter (fun f : S × I =>
      (f.1.val = e.1.val ∧ f.2 = e.2) ∨ (f.1.val = e.2 ∧ f.2 = e.1.val))).card ≤ 2 := by
  sorry


theorem exists_even_defect_reserve_correction {J : Type*} [Fintype J]
    (t k m M : ℕ) (ht : 0 < t) (hpairs : k+m ≤ M)
    (hcapacity : t*M ≤ 2*(m*2^k))
    (ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ)
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2 : ℤ)^(j : ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2 : ℤ)^k)
    (hℓ : ∀ j i, |(ℓ j i : ℝ)-(∑ a, (ℓ j a : ℝ))/t| ≤ 1)
    (v : J → Fin t → ℤ) (cap : J → ℕ)
    (htransfer : ∀ w : Fin t → ℤ, (∑ i, w i) = 0 →
      (∀ i, |(w i : ℝ)| ≤ 3*(M : ℝ)) →
      ∃ a : J → ℤ, (∀ j, |a j| ≤ (cap j : ℤ)) ∧ ∀ i, w i = ∑ j, a j*v j i)
    (u : Fin t → ℤ) (hu : ∀ i, |u i| ≤ (M : ℤ)) (heven : Even (∑ i, u i)) :
    ∃ (δ : (Fin k ⊕ Fin m) → ℤ) (a : J → ℤ),
      (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) ∧ (∀ j, |a j| ≤ (cap j : ℤ)) ∧
      ∀ i, u i = (∑ j, δ j*ℓ j i)+(∑ j, a j*v j i) := by
  sorry


theorem finite_mean_error_off_exception {Ω : Type*} [Fintype Ω]
    (μ f : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (bad : Ω → Prop) [DecidablePred bad] (a B δ η : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hglobal : ∀ x, |f x-a| ≤ B) (hgood : ∀ x, ¬bad x → |f x-a| ≤ δ)
    (hbad : (∑ x, if bad x then μ x else 0) ≤ η) :
    |(∑ x, μ x*f x)-a| ≤ δ+B*η := by
  sorry


theorem unit_interval_product_deviation (p q a b : ℝ)
    (hq : |q| ≤ 1) (ha : |a| ≤ 1) :
    |p*q-a*b| ≤ |p-a|+|q-b| := by
  sorry


theorem finite_centered_cross_moment {Ω : Type*} [Fintype Ω]
    (μ f g : Ω → ℝ) (hmass : ∑ x, μ x = 1) :
    (∑ x, μ x*(f x-(∑ y, μ y*f y))*(g x-(∑ y, μ y*g y))) =
      (∑ x, μ x*f x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x) := by
  sorry


theorem finite_centered_unit_cross_bound {Ω : Type*} [Fintype Ω]
    (μ f g : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |∑ x, μ x*(f x-(∑ y, μ y*f y))*(g x-(∑ y, μ y*g y))| ≤ 1 := by
  sorry


theorem finite_unit_sum_variance_sparse_bound {Ω E : Type*} [Fintype Ω] [Fintype E]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (a : E → ℝ) (X : E → Ω → ℝ) (hX : ∀ e x, 0 ≤ X e x ∧ X e x ≤ 1)
    (R : E → E → Prop) [∀ e, DecidablePred (R e)] (L : ℕ)
    (hrow : ∀ e, (Finset.univ.filter (R e)).card ≤ L)
    (A σ : ℝ) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (ha : ∀ e, |a e| ≤ A)
    (hcov : ∀ e f, ¬R e f →
      |(∑ x, μ x*X e x*X f x)-(∑ x, μ x*X e x)*(∑ x, μ x*X f x)| ≤ σ) :
    (∑ x, μ x*(∑ e, a e*(X e x-(∑ y, μ y*X e y)))^2) ≤
      A^2*((Fintype.card E : ℝ)*L+(Fintype.card E : ℝ)^2*σ) := by
  sorry


theorem finite_expectation_difference_of_density {Ω : Type*} [Fintype Ω]
    (μ ν f : Ω → ℝ) (hmass : ∑ x, μ x = 1) (ρ : ℝ)
    (hdensity : ∀ x, |ν x-μ x| ≤ ρ*μ x) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x, ν x*f x)-(∑ x, μ x*f x)| ≤ ρ := by
  sorry


theorem finite_covariance_bound_of_density {Ω : Type*} [Fintype Ω]
    (μ ν f g : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hmass : ∑ x, μ x = 1) (hνmass : ∑ x, ν x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (ρ κ : ℝ) (hdensity : ∀ x, |ν x-μ x| ≤ ρ*μ x)
    (hcov : |(∑ x, μ x*f x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x)| ≤ κ) :
    |(∑ x, ν x*f x*g x)-(∑ x, ν x*f x)*(∑ x, ν x*g x)| ≤ κ+3*ρ := by
  sorry


theorem finite_unit_interval_mean_bounds {A : Type*} [Fintype A] (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hmass : ∑ a, μ a = 1) (F : A → ℝ) (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    0 ≤ (∑ a, μ a*F a) ∧ (∑ a, μ a*F a) ≤ 1 := by
  sorry


theorem finite_product_observation_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    (∑ xy : X × Y, μ xy.1*ν xy.2*f xy.1*g xy.2) =
      (∑ x, μ x*f x)*(∑ y, ν y*g y) := by
  sorry


theorem independent_shared_edge_covariance_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (μ₀ : X → ℝ) (μ₁ : Y → ℝ) (μ₂ : Z → ℝ)
    (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ₁ : ∀ y, 0 ≤ μ₁ y) (hμ₂ : ∀ z, 0 ≤ μ₂ z)
    (hmass₀ : ∑ x, μ₀ x = 1) (hmass₁ : ∑ y, μ₁ y = 1) (hmass₂ : ∑ z, μ₂ z = 1)
    (f : X → Y → ℝ) (g : X → Z → ℝ)
    (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) (hg : ∀ x z, 0 ≤ g x z ∧ g x z ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : (∑ x, if bad x then μ₀ x else 0) ≤ η)
    (hfmean : ∀ x, ¬bad x → |(∑ y, μ₁ y*f x y)-1/2| ≤ δ)
    (hgmean : ∀ x, ¬bad x → |(∑ z, μ₂ z*g x z)-1/2| ≤ δ) :
    |(∑ xyz : X × (Y × Z), μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2*f xyz.1 xyz.2.1*g xyz.1 xyz.2.2)-
      (∑ xyz : X × (Y × Z), μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2*f xyz.1 xyz.2.1)*
      (∑ xyz : X × (Y × Z), μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2*g xyz.1 xyz.2.2)| ≤ 4*(δ+η) := by
  sorry


theorem independent_disjoint_block_covariance_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∑ x, μ x = 1) (hν : ∑ y, ν y = 1)
    (f : X → ℝ) (g : Y → ℝ) :
    (∑ xy : X × Y, μ xy.1*ν xy.2*f xy.1*g xy.2)-
      (∑ xy : X × Y, μ xy.1*ν xy.2*f xy.1)*(∑ xy : X × Y, μ xy.1*ν xy.2*g xy.2) = 0 := by
  sorry


theorem finite_deviation_tail_of_second_moment {Ω : Type*} [Fintype Ω]
    (μ Z : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (m V T : ℝ) (hT : 0 < T)
    (hV : (∑ x, μ x*(Z x-m)^2) ≤ V) :
    (∑ x, if T ≤ |Z x-m| then μ x else 0) ≤ V/T^2 := by
  sorry


theorem finite_group_error_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Z : J → Ω → ℝ) (m B V T : J → ℝ)
    (hmean : ∀ j, |m j| ≤ B j) (hT : ∀ j, 0 < T j)
    (hV : ∀ j, (∑ x, μ x*(Z j x-m j)^2) ≤ V j) :
    (∑ x, if ∃ j, B j+T j ≤ |Z j x| then μ x else 0) ≤ ∑ j, V j/(T j)^2 := by
  sorry


theorem finite_linear_second_moment_identity {Ω E : Type*} [Fintype Ω] [Fintype E]
    (μ : Ω → ℝ) (a : E → ℝ) (X : E → Ω → ℝ) :
    (∑ x, μ x*(∑ e, a e*X e x)^2) =
      ∑ e : E, ∑ f : E, a e*a f*(∑ x, μ x*X e x*X f x) := by
  sorry


theorem finite_linear_second_moment_sparse_bound {Ω E : Type*} [Fintype Ω] [Fintype E]
    (μ : Ω → ℝ) (a : E → ℝ) (X : E → Ω → ℝ)
    (R : E → E → Prop) [∀ e, DecidablePred (R e)] (L : ℕ)
    (hrow : ∀ e, (Finset.univ.filter (R e)).card ≤ L)
    (A D σ : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hσ : 0 ≤ σ)
    (ha : ∀ e, |a e| ≤ A)
    (hglobal : ∀ e f, |∑ x, μ x*X e x*X f x| ≤ D)
    (hfar : ∀ e f, ¬R e f → |∑ x, μ x*X e x*X f x| ≤ σ) :
    (∑ x, μ x*(∑ e, a e*X e x)^2) ≤
      A^2*((Fintype.card E : ℝ)*L*D+(Fintype.card E : ℝ)^2*σ) := by
  sorry


theorem finite_product_split_observable {P Q Ω : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Ω]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ) (F : ((P ⊕ Q) → Ω) → ℝ) :
    (∑ ω : (P ⊕ Q) → Ω, (∏ i : P ⊕ Q, Sum.elim μ ν i (ω i))*F ω) =
      ∑ η : Q → Ω, (∏ j, ν j (η j))*(∑ ω : P → Ω, (∏ i, μ i (ω i))*F (Sum.elim ω η)) := by
  sorry


theorem finite_product_injective_observable {I J Ω : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Ω]
    (p : J ↪ I) (μ : I → Ω → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) (F : (J → Ω) → ℝ) :
    (∑ x : I → Ω, (∏ i, μ i (x i))*F (fun j => x (p j))) =
      ∑ y : J → Ω, (∏ j, μ (p j) (y j))*F y := by
  sorry


theorem finite_random_group_degree_variance {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (G : Ω → SimpleGraph I) (S : Finset I) (edge : (S × I) → Ω → ℝ)
    (hedge : ∀ e x, edge e x = if (G x).Adj e.1.val e.2 then 1 else 0)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (hcov : ∀ e f : S × I,
      ¬((f.1.val = e.1.val ∧ f.2 = e.2) ∨ (f.1.val = e.2 ∧ f.2 = e.1.val)) →
      |(∑ x, μ x*edge e x*edge f x)-(∑ x, μ x*edge e x)*(∑ x, μ x*edge f x)| ≤ σ) :
    (∑ x, μ x*((∑ i ∈ S, ((G x).degree i : ℝ))-
      (∑ y, μ y*(∑ i ∈ S, ((G y).degree i : ℝ))))^2) ≤
        2*(S.card : ℝ)*Fintype.card I+((S.card : ℝ)*Fintype.card I)^2*σ := by
  sorry


theorem shared_center_covariance_bound {Ω : Type*} [Fintype Ω]
    (μ p q : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1)
    (bad : Ω → Prop) [DecidablePred bad] (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : (∑ x, if bad x then μ x else 0) ≤ η)
    (hpmean : ∀ x, ¬bad x → |p x-1/2| ≤ δ)
    (hqmean : ∀ x, ¬bad x → |q x-1/2| ≤ δ) :
    |(∑ x, μ x*p x*q x)-(∑ x, μ x*p x)*(∑ x, μ x*q x)| ≤ 4*(δ+η) := by
  sorry

theorem binary_affine_edge_mean_bias {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hmass : ∑ x, μ x = 1) (f : Ω → ZMod 2) (c : ZMod 2) :
    |(∑ x, μ x*(if f x+c = 1 then (1 : ℝ) else 0))-1/2| =
      (1/2 : ℝ)*|∑ x, μ x*binarySign (f x)| := by
  sorry


theorem physical_affine_neighbor_fraction {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : Ω → V) (A : Finset Ω) (hA : A.Nonempty) (L : Module.Dual (ZMod 2) V)
    (c : ZMod 2) (δ : ℝ) (hfourier : |binaryFourier f A L| ≤ δ) :
    |(((A.filter (fun x => L (f x)+c = 1)).card : ℝ)/A.card)-1/2| ≤ δ/2 := by
  sorry


theorem protected_single_spectrum_exception_bound {Ω V : Type*} [Fintype Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (μ : Ω → ℝ) (L : Ω → V) (D : Submodule (ZMod 2) V) (S : Finset V)
    (p : ℝ) (hp : 0 ≤ p) (hatom : ∀ v, (∑ x, if L x = v then μ x else 0) ≤ p) :
    (∑ x, if L x ∈ (D : Set V).toFinset+S then μ x else 0) ≤
      ((2^Module.finrank (ZMod 2) D*S.card : ℕ) : ℝ)*p := by
  sorry


theorem finite_record_failure_mass_bound {Ω B : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype B] [DecidableEq B]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (tag : Ω → B) (good : B → Prop) [DecidablePred good]
    (bad : Ω → Prop) [DecidablePred bad] (δ ε : ℝ) (hε : 0 ≤ ε)
    (hbad : (∑ x, if ¬good (tag x) then μ x else 0) ≤ δ)
    (hclass : ∀ b, good b →
      (∑ x ∈ Finset.univ.filter (fun x => tag x = b ∧ bad x), μ x) ≤
        ε*(∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x)) :
    (∑ x, if bad x then μ x else 0) ≤ δ+ε := by
  sorry


theorem record_conditional_ratio_to_mass_bound {Ω B : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq B] (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (tag : Ω → B)
    (good : B → Prop) (bad : Ω → Prop) [DecidablePred bad] (ε : ℝ)
    (hconditional : ∀ b, good b → 0 < (∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) →
      (∑ x ∈ Finset.univ.filter (fun x => tag x = b ∧ bad x), μ x)/
        (∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) ≤ ε) :
    ∀ b, good b → (∑ x ∈ Finset.univ.filter (fun x => tag x = b ∧ bad x), μ x) ≤
      ε*(∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) := by
  sorry


theorem even_controller_defect_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (controllers : Finset V) (d : ℕ) (hd : Even d)
    (hfixed : ∀ v, v ∉ controllers → G.degree v = d) :
    Even (∑ v ∈ controllers, ((d : ℤ)-(G.degree v : ℤ))) := by
  sorry


theorem controller_degree_error_bound (h t ell s β p target own exterior other reserve : ℝ)
    (Eown Eexterior Ereserve : ℝ)
    (hown : |own-ell/2| ≤ Eown) (hext : |exterior-(h-ell)/2| ≤ Eexterior)
    (hother₀ : 0 ≤ other) (hother₁ : other ≤ t-1)
    (hreserve : |reserve-(s/2+β+p)| ≤ Ereserve)
    (htarget : |target-((h+t-1)/2+s/2+β+p)| ≤ 1) :
    |target-(own+exterior+other+reserve)| ≤ Eown+Eexterior+(t-1)/2+Ereserve+1 := by
  sorry


theorem calibrated_ordinary_degree_mean_bound (mainMean nominalMain reserveMean reserveLoad target E : ℝ)
    (hmain : |mainMean-nominalMain| ≤ E) (hreserve : |reserveLoad-reserveMean| ≤ 1)
    (hcalibration : |nominalMain+reserveMean-target| ≤ 2) :
    |mainMean+reserveLoad-target| ≤ E+3 := by
  sorry


theorem exists_fixed_reserve_graph {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (p d : ℕ) (hd : Fintype.card I ≤ d)
    (R : Fin p → Finset O) (hR : ∀ a, (R a).card = d-Fintype.card I) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ Fin p),
      (∀ x y, ¬G.Adj (Sum.inl x) (Sum.inl y)) ∧
      (∀ a b, ¬G.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ i a, G.Adj (Sum.inl (Sum.inl i)) (Sum.inr a)) ∧
      (∀ o a, G.Adj (Sum.inl (Sum.inr o)) (Sum.inr a) ↔ o ∈ R a) ∧
      ∀ a, G.degree (Sum.inr a) = d := by
  sorry


theorem simultaneous_packet_ordinary_degrees {I J : Type*} [Fintype J] [DecidableEq J]
    (group : I → J) (fixed : I → ℕ) (oldLoad newLoad : I → J → ℕ) (d : ℕ)
    (hfeasible : ∀ i, fixed i+(∑ j, oldLoad i j) ≤ oldLoad i (group i)+d)
    (hown : ∀ i, newLoad i (group i) = oldLoad i (group i)+d-(fixed i+(∑ j, oldLoad i j)))
    (hexterior : ∀ i j, j ≠ group i → newLoad i j = oldLoad i j) :
    ∀ i, fixed i+(∑ j, newLoad i j) = d := by
  sorry


theorem requested_packet_total_change {I : Type*} [Fintype I]
    (b degree : I → ℕ) (d : ℕ) (hfeasible : ∀ i, degree i ≤ b i+d) :
    (∑ i, (((b i+d-degree i : ℕ) : ℤ)-(b i : ℤ))) = ∑ i, ((d : ℤ)-degree i) := by
  sorry


theorem replacement_column_center_bound (oldMean newMean load center change width Eold Enew : ℝ)
    (hwidth : 0 < width) (hmean : newMean-oldMean = change/width)
    (hold : |oldMean-center| ≤ Eold) (hnew : |load-newMean| ≤ Enew) :
    |load-center| ≤ Eold+Enew+|change|/width := by
  sorry


theorem requested_packet_weight_binary_parity (b d degree : ℕ)
    (hfeasible : degree ≤ b+d) (hd : Even d) (hdegree : Even degree) :
    ((b+d-degree : ℕ) : ZMod 2) = (b : ZMod 2) := by
  sorry


theorem requested_packet_weight_central_parity (m b d degree : ℕ) (B E : ℝ)
    (hb : |(b : ℝ)-(m : ℝ)/2| ≤ B) (he : |(d : ℝ)-degree| ≤ E)
    (hbudget : B+E ≤ (m : ℝ)/6) (hd : Even d) (hdegree : Even degree) :
    degree ≤ b+d ∧
    (m : ℝ)/3 ≤ (b+d-degree : ℕ) ∧ ((b+d-degree : ℕ) : ℝ) ≤ 2*(m : ℝ)/3 ∧
    (b+d-degree)%2 = b%2 := by
  sorry


theorem packet_row_weight_corrects_degree (oldDegree oldWeight target newDegree : ℕ)
    (hfeasible : oldDegree ≤ oldWeight+target)
    (hchange : newDegree+oldWeight = oldDegree+(oldWeight+target-oldDegree)) :
    newDegree = target := by
  sorry


theorem physical_bank_reference_degree_tail {I Ω X V : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [DecidableEq Ω] [Fintype X]
    [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (banks : I → Finset Ω) (hbank : ∀ i, (banks i).Nonempty) (f : Ω → V)
    (L : X → Module.Dual (ZMod 2) V) (c : X → ZMod 2)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) (S : Finset (Module.Dual (ZMod 2) V))
    (p δ ε C : ℝ) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hatom : ∀ w, (∑ x, if L x = w then μ₀ x else 0) ≤ p)
    (hfourier : ∀ i w, w ∉ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S → |binaryFourier f (banks i) w| ≤ δ)
    (ν : X × (I → Ω) → ℝ)
    (hdensity : ∀ xy, ν xy ≤ C*(μ₀ xy.1*∏ i,
      if xy.2 i ∈ banks i then (1 : ℝ)/(banks i).card else 0)) :
    (∑ xy : X × (I → Ω), if ε+(Fintype.card I : ℝ)*(δ/2) ≤
      |(∑ i, if L xy.1 (f (xy.2 i))+c xy.1 = 1 then (1 : ℝ) else 0)-(Fintype.card I : ℝ)/2|
      then ν xy else 0) ≤
        C*((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p+
          2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem physical_bank_reference_shared_edge_covariance {Ω X V : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype X]
    [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (banks : Bool → Finset Ω) (hbank : ∀ b, (banks b).Nonempty) (f : Ω → V)
    (L : X → Module.Dual (ZMod 2) V) (c : X → ZMod 2) (edge : X → Ω → ℝ)
    (hedge : ∀ x y, edge x y = if L x (f y)+c x = 1 then 1 else 0)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) (S : Finset (Module.Dual (ZMod 2) V))
    (p δ ρ : ℝ) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hatom : ∀ w, (∑ x, if L x = w then μ₀ x else 0) ≤ p)
    (hfourier : ∀ b w, w ∉ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S → |binaryFourier f (banks b) w| ≤ δ)
    (ν : X × (Ω × Ω) → ℝ) (hν : ∀ xyz, 0 ≤ ν xyz) (hνmass : ∑ xyz, ν xyz = 1)
    (hdensity : ∀ xyz, |ν xyz-μ₀ xyz.1*(if xyz.2.1 ∈ banks false then (1 : ℝ)/(banks false).card else 0)*
      (if xyz.2.2 ∈ banks true then (1 : ℝ)/(banks true).card else 0)| ≤
        ρ*(μ₀ xyz.1*(if xyz.2.1 ∈ banks false then (1 : ℝ)/(banks false).card else 0)*
          (if xyz.2.2 ∈ banks true then (1 : ℝ)/(banks true).card else 0))) :
    |(∑ xyz, ν xyz*edge xyz.1 xyz.2.1*edge xyz.1 xyz.2.2)-
      (∑ xyz, ν xyz*edge xyz.1 xyz.2.1)*(∑ xyz, ν xyz*edge xyz.1 xyz.2.2)| ≤
        4*(δ/2+((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p))+3*ρ := by
  sorry


theorem reference_shared_edge_covariance_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (μ₀ : X → ℝ) (μ₁ : Y → ℝ) (μ₂ : Z → ℝ)
    (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ₁ : ∀ y, 0 ≤ μ₁ y) (hμ₂ : ∀ z, 0 ≤ μ₂ z)
    (hmass₀ : ∑ x, μ₀ x = 1) (hmass₁ : ∑ y, μ₁ y = 1) (hmass₂ : ∑ z, μ₂ z = 1)
    (f : X → Y → ℝ) (g : X → Z → ℝ)
    (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) (hg : ∀ x z, 0 ≤ g x z ∧ g x z ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ η ρ : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : (∑ x, if bad x then μ₀ x else 0) ≤ η)
    (hfmean : ∀ x, ¬bad x → |(∑ y, μ₁ y*f x y)-1/2| ≤ δ)
    (hgmean : ∀ x, ¬bad x → |(∑ z, μ₂ z*g x z)-1/2| ≤ δ)
    (ν : X × (Y × Z) → ℝ) (hν : ∀ xyz, 0 ≤ ν xyz) (hνmass : ∑ xyz, ν xyz = 1)
    (hdensity : ∀ xyz, |ν xyz-μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2| ≤
      ρ*(μ₀ xyz.1*μ₁ xyz.2.1*μ₂ xyz.2.2)) :
    |(∑ xyz, ν xyz*f xyz.1 xyz.2.1*g xyz.1 xyz.2.2)-
      (∑ xyz, ν xyz*f xyz.1 xyz.2.1)*(∑ xyz, ν xyz*g xyz.1 xyz.2.2)| ≤ 4*(δ+η)+3*ρ := by
  sorry


theorem reference_disjoint_edge_covariance_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (μ₀ : X → ℝ) (μ₁ : Y → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ₁ : ∀ y, 0 ≤ μ₁ y)
    (hmass₀ : ∑ x, μ₀ x = 1) (hmass₁ : ∑ y, μ₁ y = 1)
    (f : X → ℝ) (g : Y → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (ν : X × Y → ℝ) (hν : ∀ xy, 0 ≤ ν xy) (hνmass : ∑ xy, ν xy = 1)
    (ρ : ℝ) (hdensity : ∀ xy, |ν xy-μ₀ xy.1*μ₁ xy.2| ≤ ρ*(μ₀ xy.1*μ₁ xy.2)) :
    |(∑ xy, ν xy*f xy.1*g xy.2)-(∑ xy, ν xy*f xy.1)*(∑ xy, ν xy*g xy.2)| ≤ 3*ρ := by
  sorry


theorem degreeOn_image_eq_comap_degree_fintype {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (G : SimpleGraph (Fin N)) (f : V → Fin N) (hf : Function.Injective f) (v : V) :
    degreeOn G (Finset.univ.image f) (f v) = (G.comap f).degree v := by
  sorry


theorem regular_comap_order_le_reg {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (G : SimpleGraph (Fin N)) (f : V → Fin N) (hf : Function.Injective f)
    (d : ℕ) (hdegree : ∀ v, (G.comap f).degree v = d) : Fintype.card V ≤ reg G := by
  sorry


theorem regular_induced_order_of_even_controller_correction {V C : Type*}
    [Fintype V] [DecidableEq V] {N : ℕ} (G : SimpleGraph (Fin N))
    (f : C → V → Fin N) (hf : ∀ c, Function.Injective (f c)) (baseline : C)
    (controllers : Finset V) (d : ℕ) (hd : Even d) (M : ℝ)
    (hfixed : ∀ c v, v ∉ controllers → (G.comap (f c)).degree v = d)
    (herror : ∀ v ∈ controllers, |(((d : ℤ)-(G.comap (f baseline)).degree v : ℤ) : ℝ)| ≤ M)
    (hcorrection : ∀ u : controllers → ℤ, Even (∑ v, u v) →
      (∀ v, |(u v : ℝ)| ≤ M) →
      ∃ c, ∀ v : controllers, ((G.comap (f c)).degree v.val : ℤ) =
        ((G.comap (f baseline)).degree v.val : ℤ)+u v) :
    Fintype.card V ≤ reg G := by
  sorry


theorem exists_reserve_base_graph_replacement {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (H : SimpleGraph B)
    (hGbase : ∀ b b', ¬G.Adj (Sum.inl b) (Sum.inl b')) :
    ∃ K : SimpleGraph (B ⊕ A),
      (∀ x y, K.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ b a, K.Adj (Sum.inl b) (Sum.inr a) ↔ G.Adj (Sum.inl b) (Sum.inr a)) ∧
      (∀ a b, K.Adj (Sum.inr a) (Sum.inr b) ↔ G.Adj (Sum.inr a) (Sum.inr b)) ∧
      ∀ f : C → A,
        (∀ c, (K.comap (Sum.map id f)).degree (Sum.inr c) =
          (G.comap (Sum.map id f)).degree (Sum.inr c)) ∧
        ∀ b, (K.comap (Sum.map id f)).degree (Sum.inl b) =
          H.degree b+(G.comap (Sum.map id f)).degree (Sum.inl b) := by
  sorry


theorem exists_reserve_component_selection {K B : Type*} [Fintype K] [DecidableEq K]
    [Fintype B] [DecidableEq B] {A C : K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (H : SimpleGraph B) (G : ∀ k, SimpleGraph (B ⊕ A k))
    (hGbase : ∀ k b b', ¬(G k).Adj (Sum.inl b) (Sum.inl b')) :
    ∃ Γ : SimpleGraph (B ⊕ (Σ k, A k)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      ∀ f : ∀ k, C k → A k, (∀ k, Function.Injective (f k)) →
        Function.Injective (Sigma.map id f) ∧
        (∀ k c,
          (Γ.comap (Sum.map id (Sigma.map id f))).degree (Sum.inr ⟨k,c⟩) =
            ((G k).comap (Sum.map id (f k))).degree (Sum.inr c)) ∧
        ∀ b : B, ((Γ.comap (Sum.map id (Sigma.map id f))).degree (Sum.inl b) : ℤ) =
          (H.degree b : ℤ)+∑ k, (((G k).comap (Sum.map id (f k))).degree (Sum.inl b) : ℤ) := by
  sorry


theorem reserve_ordinary_incidence_total {J : Type*} [Fintype J]
    (t capacity fixed d : ℕ) (ht : Even t) (htd : t ≤ d) (p q : J → ℕ)
    (hp : ∀ j, p j ≤ d) (hq : ∀ j, q j ≤ d) :
    ((2*capacity : ℕ) : ℝ)*((d-t/2 : ℕ) : ℝ)+
      (∑ j, (2*(p j : ℝ)*((d-q j : ℕ) : ℝ)+2*(q j : ℝ)*((d-p j : ℕ) : ℝ)))+
      (fixed : ℝ)*((d-t : ℕ) : ℝ) =
        ((2*capacity+(∑ j, 2*(p j+q j))+fixed : ℕ) : ℝ)*d-
          ((2*capacity : ℕ) : ℝ)*(t : ℝ)/2-2*(∑ j, 2*(p j : ℝ)*q j)-(fixed : ℝ)*t := by
  sorry


theorem uniform_physical_character_expectation {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : Ω → V) (A : Finset Ω) (L : Module.Dual (ZMod 2) V) :
    (∑ x, (if x ∈ A then 1/(A.card : ℝ) else 0)*binarySign (L (f x))) = binaryFourier f A L := by
  sorry


theorem uniform_physical_affine_edge_mean_bound {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : Ω → V) (A : Finset Ω) (hA : A.Nonempty) (L : Module.Dual (ZMod 2) V)
    (c : ZMod 2) (δ : ℝ) (hfourier : |binaryFourier f A L| ≤ δ) :
    |(∑ x, (if x ∈ A then 1/(A.card : ℝ) else 0)*
      (if L (f x)+c = 1 then (1 : ℝ) else 0))-1/2| ≤ δ/2 := by
  sorry

theorem contradiction_log_scale_bounds (r z F b A : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hF : 1 ≤ F) (hb : 0 ≤ b) (hA : 0 < A)
    (hrank : r ≤ Real.exp ((1+b/F)*Real.log z)) (hramsey : z ≤ A*r) :
    Real.log r ≤ (1+b/F)*Real.log z ∧ Real.log r ≤ (1+b)*Real.log z ∧
      Real.log z ≤ Real.log A+Real.log r := by
  sorry


theorem contradiction_order_lower_scale (r z F b : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hF : 1 ≤ F) (hb : 0 ≤ b) (hbF : b ≤ F)
    (hrank : Real.log r ≤ (1+b/F)*Real.log z) :
    Real.exp ((1-b/F)*Real.log r) ≤ z := by
  sorry


theorem contradiction_density_parameter_lower (r z F b : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hF : 1 ≤ F) (hb : 0 ≤ b) (hbF : b ≤ F)
    (hrank : Real.log r ≤ (1+b/F)*Real.log z) :
    (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ min (z/r) (1/10 : ℝ) := by
  sorry


theorem density_parameter_scale_comparison (z r A : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hA : 1 ≤ A) (hramsey : z ≤ A*r) :
    0 < min (z/r) (1/10 : ℝ) ∧ min (z/r) (1/10 : ℝ) ≤ 1/10 ∧
      min (z/r) (1/10 : ℝ)*r ≤ z ∧ z ≤ (10*A)*min (z/r) (1/10 : ℝ)*r := by
  sorry


theorem eventually_constant_power_margin (C p q : ℝ) (hpq : p < q) :
    ∀ᶠ r : ℝ in atTop, C*Real.exp (p*Real.log r) ≤ Real.exp (q*Real.log r) := by
  sorry


theorem eventually_log_power_margin (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, (Real.log r)^k ≤ Real.exp (ε*Real.log r) := by
  sorry


theorem power_scale_quotient_bound (r x y p q : ℝ) (hx : x ≤ Real.exp (p*Real.log r))
    (hy : Real.exp (q*Real.log r) ≤ y) (hx₀ : 0 ≤ x) :
    x/y ≤ Real.exp ((p-q)*Real.log r) := by
  sorry


theorem power_scale_product_bound (r x y p q : ℝ) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hx : x ≤ Real.exp (p*Real.log r)) (hy : y ≤ Real.exp (q*Real.log r)) :
    x*y ≤ Real.exp ((p+q)*Real.log r) := by
  sorry


theorem source_group_spectrum_ratio (a r z F E c L : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F)
    (hE : 0 < E) (hc : 0 < c) (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)/(c*z*E/F) ≤ a^3*F*E/(c*L^8) := by
  sorry


theorem source_group_record_ratio (a r z E L : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hz : 0 < z) (hE : 0 ≤ E)
    (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)*(r*L/z)/z ≤ a^2*E^2/L^7 := by
  sorry


theorem source_group_entropy_ratio (a r z F E c L : ℝ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F)
    (hE : 0 < E) (hc : 0 < c) (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)*(r*L/z+L)^2/(c*z*E/F) ≤ 4*a*F*E/(c*L^6) := by
  sorry


theorem source_group_logarithmic_budgets (a r z F E c L : ℝ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F)
    (hFL : F ≤ L) (hE : 0 < E) (hE₁ : E ≤ 1) (hc : 0 < c)
    (hL : 0 < L) (har : a*r ≤ z) :
    (a^4*r*E^2/L^8)/(c*z*E/F) ≤ 1/(c*L^7) ∧
    (a^4*r*E^2/L^8)*(r*L/z)/z ≤ 1/L^7 ∧
    (a^4*r*E^2/L^8)*(r*L/z+L)^2/(c*z*E/F) ≤ 4/(c*L^5) := by
  sorry


theorem source_quadratic_decay_budget (F L C c τ : ℝ)
    (hF : 0 < F) (hC : 0 ≤ C) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hcubic : F^3 ≤ 2*c^3*L) (hsmall : 16*C*c^3 ≤ τ) :
    2*C*F^2 ≤ τ*L/(4*F) := by
  sorry


theorem source_combined_decay_exponent (b τ C F L : ℝ)
    (hF : 0 < F) (hL : 0 ≤ L) (hb : 3*b ≤ τ/4)
    (hquad : 2*C*F^2 ≤ τ*L/(4*F)) :
    -(τ-3*b)*L/F+2*C*F^2 ≤ -(τ/2)*L/F := by
  sorry


theorem source_mixing_group_ratio (a r z F L C τ b K ell : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hz : 0 < z) (hF : 0 < F) (hL : 0 < L)
    (hK : 0 ≤ K) (hell : 0 < ell)
    (hgroup : a^4*r*Real.exp (-2*C*F^2)/L^8/2 ≤ ell)
    (hzupper : z ≤ K*a*r)
    (halower : (1/10 : ℝ)*Real.exp (-(b/F)*L) ≤ a)
    (hb : 3*b ≤ τ/4) (hquad : 2*C*F^2 ≤ τ*L/(4*F)) :
    z*F^2*Real.exp (-τ*L/F)/ell ≤
      (2000*K)*F^2*L^8*Real.exp (-(τ/2)*L/F) := by
  sorry


theorem source_group_floor_bounds (x : ℝ) (hx : 2 ≤ x) :
    0 < ⌊x⌋₊ ∧ x/2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  sorry


theorem source_position_floor_bounds (r : ℝ) (ell : ℕ)
    (hell : 0 < ell) (hsmall : (ell : ℝ) < r) :
    0 < ⌊2*r/(ell : ℝ)⌋₊ ∧
      r < (⌊2*r/(ell : ℝ)⌋₊ : ℝ)*ell ∧
      2*r-(ell : ℝ) < (⌊2*r/(ell : ℝ)⌋₊ : ℝ)*ell ∧
      (⌊2*r/(ell : ℝ)⌋₊ : ℝ)*ell ≤ 2*r ∧
      (⌊2*r/(ell : ℝ)⌋₊ : ℝ) ≤ 2*r/(ell : ℝ) := by
  sorry


theorem exists_source_even_rounding (x : ℝ) (hx : 2 ≤ x) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ |(m : ℝ)-x| ≤ 1 ∧
      x/2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x := by
  sorry


theorem source_correction_ceil_bounds (x : ℝ) (hx : 1 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2*x := by
  sorry


theorem exists_source_small_constants (τ C : ℝ) (hτ : 0 < τ) (hC : 0 < C) :
    ∃ b c : ℝ, 0 < b ∧ b < 1/10000 ∧ 3*b ≤ τ/4 ∧
      0 < c ∧ c ≤ 1/4 ∧ 16*C*c^3 ≤ τ ∧ 2*c^3 ≤ 1 := by
  sorry


theorem contradiction_cubic_scale_transfer (r z F c A : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hA : 0 < A) (hrA : A ≤ r)
    (hc : 0 ≤ c) (hcubic : F^3 ≤ c^3*Real.log z) (hramsey : z ≤ A*r) :
    Real.log z ≤ 2*Real.log r ∧ F^3 ≤ 2*c^3*Real.log r := by
  sorry


theorem eventually_contradiction_theta_lower (c₀ C₁ b : ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁) (hb : 0 ≤ b) :
    ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      Real.exp ((1-b)*Real.log r) ≤ z →
      Real.exp (((19/20 : ℝ)-b)*Real.log r) ≤
        (c₀/F)*z*Real.exp (-C₁*F^2) := by
  sorry


theorem eventually_source_group_scale_lower (C ε b : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ F a : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      (1/10 : ℝ)*Real.exp (-b*Real.log r) ≤ a →
      Real.exp ((1-4*b-ε)*Real.log r) ≤
        a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 := by
  sorry


theorem eventually_uniform_rank_factor_decay (k : ℕ) (τ ε : ℝ)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F^3 ≤ L →
      L^k*Real.exp (-τ*L/F) ≤ ε := by
  sorry


theorem eventually_uniform_log_rank_factor_decay (k q : ℕ) (τ ε : ℝ)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      F^q*(Real.log r)^k*Real.exp (-τ*Real.log r/F) ≤ ε := by
  sorry


theorem source_trace_dimension_from_role_count (r z n b : ℝ)
    (hr : 1 ≤ r) (hb : b ≤ 1/10000)
    (hz : Real.exp ((1-b)*Real.log r) ≤ z)
    (hn : n ≤ Real.exp ((85/100 : ℝ)*Real.log r)) :
    n ≤ Real.exp ((9/10 : ℝ)*Real.log z) := by
  sorry


theorem eventually_source_calibration_budgets :
    ∀ᶠ r : ℝ in atTop, ∀ t s b h : ℝ,
      t ≤ Real.exp ((55/100 : ℝ)*Real.log r) →
      s ≤ Real.exp ((84/100 : ℝ)*Real.log r) →
      b ≤ Real.exp ((57/100 : ℝ)*Real.log r) → r ≤ h →
      16 ≤ h ∧ t ≤ h/4 ∧ s+b ≤ h/1000 := by
  sorry


theorem eventually_source_transfer_capacity_budget :
    ∀ᶠ r : ℝ in atTop, ∀ t M : ℝ,
      0 ≤ t → t ≤ Real.exp ((55/100 : ℝ)*Real.log r) →
      t*(Real.log r)^2 ≤ M →
      t ≤ M ∧ t*Real.sqrt (Real.log (4*t+4)) ≤ M := by
  sorry


theorem eventually_uniform_source_groups (C b : ℝ) (hC : 0 ≤ C)
    (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ F a : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      (1/10 : ℝ)*Real.exp (-b*Real.log r) ≤ a → a ≤ 1/10 →
      let ell := ⌊a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8⌋₊
      0 < ell ∧ Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) ∧
        (ell : ℝ) ≤ r/100 := by
  sorry


theorem eventually_uniform_source_packet_bounds :
    ∀ᶠ r : ℝ in atTop, ∃ m : ℕ, 0 < m ∧ Even m ∧
      |(m : ℝ)-Real.sqrt r*(Real.log r)^6| ≤ 1 ∧
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) := by
  sorry


theorem eventually_inverse_power_budget (k : ℕ) (hk : 0 < k) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, C/L^k ≤ ε := by
  sorry


theorem eventually_uniform_source_logarithmic_budgets (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ a z F E ell : ℝ,
      0 < a → a ≤ 1 → 0 < z → 0 < F → F ≤ Real.log r →
      0 < E → E ≤ 1 → a*r ≤ z → 0 ≤ ell →
      ell ≤ a^4*r*E^2/(Real.log r)^8 →
      ell/(c*z*E/F) ≤ ε ∧ ell*(r*Real.log r/z)/z ≤ ε ∧
        ell*(r*Real.log r/z+Real.log r)^2/(c*z*E/F) ≤ ε := by
  sorry


theorem eventually_source_record_scale_bound (b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ z : ℝ,
      Real.exp ((1-b)*Real.log r) ≤ z →
      r*Real.log r/z ≤ Real.exp ((1/100 : ℝ)*Real.log r) := by
  sorry


theorem eventually_uniform_source_mixing_budget (C τ b K ε : ℝ)
    (hτ : 0 < τ) (hK : 0 < K) (hε : 0 < ε) (hb : 3*b ≤ τ/4) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z → 0 < ell →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ τ*Real.log r/(4*F) →
      z*F^2*Real.exp (-τ*Real.log r/F)/ell ≤ ε := by
  sorry


theorem eventually_uniform_source_position_counts (C b : ℝ) (hC : 0 ≤ C)
    (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ F a : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      (1/10 : ℝ)*Real.exp (-b*Real.log r) ≤ a → a ≤ 1/10 →
      let ell := ⌊a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8⌋₊
      let g := ⌊2*r/(ell : ℝ)⌋₊
      ∃ m : ℕ, 0 < ell ∧ 0 < g ∧ 0 < m ∧ Even m ∧
        |(m : ℝ)-Real.sqrt r*(Real.log r)^6| ≤ 1 ∧
        Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) ∧
        (ell : ℝ) ≤ r/100 ∧ r < ((g*ell : ℕ) : ℝ) ∧ ((g*ell : ℕ) : ℝ) ≤ 2*r ∧
        (g : ℝ) ≤ Real.exp ((4/100 : ℝ)*Real.log r) ∧
        Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) ∧
        ((g*m : ℕ) : ℝ) ≤ Real.exp ((55/100 : ℝ)*Real.log r) ∧
        ((⌈((g*m : ℕ) : ℝ)*(Real.log r)^2⌉₊ : ℕ) : ℝ) ≤
          Real.exp ((56/100 : ℝ)*Real.log r) := by
  sorry


theorem eventually_uniform_power_comparison (p q ε : ℝ) (hpq : p < q) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ x y : ℝ,
      x ≤ Real.exp (p*Real.log r) → Real.exp (q*Real.log r) ≤ y → x ≤ ε*y := by
  sorry


theorem eventually_source_polynomial_smallness (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ n m ell θ v : ℝ,
      n ≤ Real.exp ((85/100 : ℝ)*Real.log r) →
      m ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell →
      Real.exp ((94/100 : ℝ)*Real.log r) ≤ θ →
      v ≤ Real.exp ((86/100 : ℝ)*Real.log r) →
      n ≤ ε*θ ∧ m ≤ ε*ell ∧ m ≤ ε*θ ∧ v ≤ ε*ell ∧
        Real.sqrt r ≤ ε*ell ∧ Real.log r ≤ ε*θ := by
  sorry


theorem eventually_uniform_source_reserve_counts (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∀ᶠ r : ℝ in atTop, ∀ t M s b p h n u F : ℝ,
      0 ≤ t → 0 ≤ M → 0 ≤ s →
      t ≤ Real.exp ((55/100 : ℝ)*Real.log r) →
      M ≤ Real.exp ((56/100 : ℝ)*Real.log r) →
      s ≤ B*M*Real.sqrt t → b ≤ 32*M+2*t → r ≤ h →
      p ≤ 4*s^2/h+16*b+1 → u ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      n ≤ K*(2*s+2*b+p+u+1) →
      1 ≤ F → F^3 ≤ Real.log r →
      b ≤ Real.exp ((57/100 : ℝ)*Real.log r) ∧
      s ≤ Real.exp ((84/100 : ℝ)*Real.log r) ∧
      p ≤ Real.exp ((69/100 : ℝ)*Real.log r) ∧
      n ≤ Real.exp ((85/100 : ℝ)*Real.log r) ∧
      n*F^2 ≤ Real.exp ((86/100 : ℝ)*Real.log r) := by
  sorry


theorem eventually_source_spectral_lower_scales (c C b : ℝ)
    (hc : 0 < c) (hc₁ : c ≤ 1/10) (hC : 16 ≤ C) (hb : 0 ≤ b) (hb₁ : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      Real.exp ((1-b)*Real.log r) ≤ z →
      Real.exp ((99/100 : ℝ)*Real.log r) ≤ z ∧
      Real.exp ((94/100 : ℝ)*Real.log r) ≤ (c/F)*z*Real.exp (-C*F^2) ∧
      Real.exp ((98/100 : ℝ)*Real.log r) ≤ (c/F)*r := by
  sorry


theorem eventually_source_dimension_product_budget (c C ε : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ F z ell d : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < z →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell → d ≤ z*F →
      d ≤ ε*((c/F)*z*Real.exp (-C*F^2))*ell := by
  sorry

theorem exists_amalgamated_reserve_correction {K I O : Type*}
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {A C S : K → Type*} [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (H : SimpleGraph (I ⊕ O)) (G : ∀ k, SimpleGraph ((I ⊕ O) ⊕ A k))
    (hbase : ∀ k x y, ¬(G k).Adj (Sum.inl x) (Sum.inl y))
    (f : ∀ k, S k → C k → A k) (hf : ∀ k s, Function.Injective (f k s))
    (baseline : ∀ k, S k) (d : ℕ) (M : ℝ)
    (hres : ∀ k s a, ((G k).comap (Sum.map id (f k s))).degree (Sum.inr a) = d)
    (hord : ∀ k s o, ((G k).comap (Sum.map id (f k s))).degree (Sum.inl (Sum.inr o)) =
      ((G k).comap (Sum.map id (f k (baseline k)))).degree (Sum.inl (Sum.inr o)))
    (hcorrect : ∀ u : I → ℤ, Even (∑ i, u i) → (∀ i, |(u i : ℝ)| ≤ M) →
      ∃ s : ∀ k, S k, ∀ i, (∑ k,
        ((((G k).comap (Sum.map id (f k (s k)))).degree (Sum.inl (Sum.inl i)) : ℤ)-
        (((G k).comap (Sum.map id (f k (baseline k)))).degree (Sum.inl (Sum.inl i)) : ℤ))) = u i) :
    ∃ Γ : SimpleGraph ((I ⊕ O) ⊕ (Σ k, A k)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ s : ∀ k, S k, Function.Injective (Sigma.map id (fun k => f k (s k)))) ∧
      (∀ (s : ∀ k, S k) k a, (Γ.comap (Sum.map id (Sigma.map id (fun k => f k (s k))))).degree (Sum.inr ⟨k,a⟩) = d) ∧
      (∀ (s : ∀ k, S k) o, (Γ.comap (Sum.map id (Sigma.map id (fun k => f k (s k))))).degree (Sum.inl (Sum.inr o)) =
        (Γ.comap (Sum.map id (Sigma.map id (fun k => f k (baseline k))))).degree (Sum.inl (Sum.inr o))) ∧
      ∀ u : I → ℤ, Even (∑ i, u i) → (∀ i, |(u i : ℝ)| ≤ M) →
        ∃ s : ∀ k, S k, ∀ i,
          ((Γ.comap (Sum.map id (Sigma.map id (fun k => f k (s k))))).degree (Sum.inl (Sum.inl i)) : ℤ) =
          ((Γ.comap (Sum.map id (Sigma.map id (fun k => f k (baseline k))))).degree (Sum.inl (Sum.inl i)) : ℤ)+u i := by
  sorry


theorem source_two_block_column_tail_budget (r width a b ε : ℝ)
    (hr : 3 ≤ r) (hw : 0 ≤ width) (hwr : width ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2) :
    (1+4*ε)*(width*(2*Real.exp (-(4*Real.sqrt (a*Real.log r))^2/(4*a)))+
      width*(2*Real.exp (-(4*Real.sqrt (b*Real.log r))^2/(4*b)))) < 1 := by
  sorry


theorem source_dyadic_energy_scaling (c F z n b L E A : ℝ)
    (hc : 0 < c) (hF : 1 ≤ F) (hz : 0 ≤ z) (hn : 0 ≤ n) (hL : 0 ≤ L)
    (hb : b ≤ n+2) (hA₀ : 0 ≤ A)
    (hAexp : Real.exp 1/c ≤ A) (hAconst : 120002/c^2 ≤ A) (hAgap : 1/c ≤ A)
    (henergy : E ≤ Real.exp 1*(z*F)*Real.exp (-(c/F)*L/240000)+(b+120000)/(c/F)) :
    (E+L)/(c/F) ≤ A*(z*F^2*Real.exp (-(c/240000)*L/F)+(n+L+1)*F^2) := by
  sorry


theorem source_energy_prefactor_bounds (c : ℝ) (hc : 0 < c) :
    let A := Real.exp 1/c+120002/c^2+1/c
    0 < A ∧ Real.exp 1/c ≤ A ∧ 120002/c^2 ≤ A ∧ 1/c ≤ A := by
  sorry


theorem exists_source_dyadic_energy {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [FiniteDimensional (ZMod 2) V] [Fintype (Module.Dual (ZMod 2) V)]
    (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (c F z n b r : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1) (hF : 1 ≤ F)
    (hz : 0 ≤ z) (hn : 0 ≤ n) (hb : 0 ≤ b) (hbn : b ≤ n+2) (hr : 1 ≤ r)
    (hdim : Real.log (Fintype.card V : ℝ) ≤ z*F)
    (hcoset : ∀ (H : Submodule (ZMod 2) V) (a : V),
      (∑ x : V, if x-a ∈ H then μ x else 0) ≤
        Real.exp (b-(c/F)*(Module.finrank (ZMod 2) V-Module.finrank (ZMod 2) H : ℕ))) :
    ∃ k : ℕ, (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
      (Real.log ((Fintype.card V : ℝ)*∑ x : V, countingConvolutionPower μ (2^k) x^2)+Real.log r)/(c/F) ≤
        (Real.exp 1/c+120002/c^2+1/c)*
          (z*F^2*Real.exp (-(c/240000)*Real.log r/F)+(n+Real.log r+1)*F^2) := by
  sorry


theorem source_exceptional_cutoff_bounds (H b z : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hz : 0 < z) :
    4*H/(b*z)+1 ≤ ((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ) ∧
      ((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ) ≤ 4*H/(b*z)+2 := by
  sorry


theorem source_exceptional_cutoff_decay (H b c z t : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hz : 0 < z) (hcb : c ≤ b)
    (ht : t ≤ b*z/2) :
    2*H-(b*z-t)*((⌈4*H/(b*z)⌉₊+1 : ℕ)+1 : ℕ) ≤ -c*z := by
  sorry


theorem source_exceptional_cutoff_cost (H b c z s ell C δ : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hz : 0 < z) (hs : 0 ≤ s) (hell : 0 ≤ ell)
    (hC : 0 ≤ C) (hHs : H ≤ C*s*z)
    (hratio : ell*s/z ≤ δ) (hsmall : ell/z ≤ δ)
    (hδ : δ*((4*C/b)+2) ≤ c/4) :
    ell*((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ) ≤ c*z/4 := by
  sorry


theorem source_incidence_character_entropy_budget (ell m d θ q : ℝ)
    (hell : 4 ≤ ell) (hm : 0 ≤ m) (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (hmθ : m ≤ θ/64) (hdθ : d ≤ θ*ell/64) (hq : ell/2 ≤ q) :
    (2*m*(ell-1)+d)*Real.log 2 ≤ θ*q/2-θ/4 := by
  sorry


theorem source_incidence_row_entropy_budget (ell m θ : ℝ)
    (hell : 0 < ell) (hm : 0 ≤ m) (hθ : 0 ≤ θ)
    (hmθ : m ≤ θ/64) (hlogell : Real.log ell ≤ θ/32) :
    ell*Real.exp ((2*m)*Real.log 2) ≤ Real.exp (θ/16) := by
  sorry


theorem exists_source_sphere_distance_budget (C κ B : ℝ)
    (hC : 0 < C) (hκ : 0 < κ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r m D : ℝ) (s : ℕ),
      0 < r → 1 ≤ Real.log r → 0 ≤ m → m ≤ r →
      K*((s : ℝ)+Real.log r) ≤ D →
      (2:ℝ)^s*C*Real.sqrt m*Real.exp (-κ*(D-1)) ≤ Real.exp (-B*Real.log r) := by
  sorry


theorem source_weight_table_entropy_square_bound (r m s D J K : ℝ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hm : 0 ≤ m) (hmr : m ≤ r)
    (hs : 0 ≤ s) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hD : D ≤ K*(s+Real.log r)) (hJD : J ≤ s*D) :
    Real.log (m+1)+J*Real.log 2 ≤ (K+2)*(s+Real.log r)^2 := by
  sorry


theorem source_weight_table_entropy_budget (ell θ r m s D J K : ℝ)
    (hell : 0 ≤ ell) (hθ : 0 < θ) (hr : 0 < r) (hL : 1 ≤ Real.log r)
    (hm : 0 ≤ m) (hmr : m ≤ r) (hs : 0 ≤ s) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hD : D ≤ K*(s+Real.log r)) (hJD : J ≤ s*D)
    (hsquare : ell*(s+Real.log r)^2/θ ≤ 1/(32*(K+2))) :
    ell*Real.log (m+1)+ell*J*Real.log 2 ≤ θ/32 := by
  sorry


theorem eventually_source_dyadic_row_mixing {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [FiniteDimensional (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)]
    (c C b K ε : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1) (hK : 0 < K) (hε : 0 < ε)
    (hb : 3*b ≤ (c/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (F a z ell n b₀ : ℝ) (μ : V → ℝ),
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z → 0 ≤ n → 0 ≤ b₀ → b₀ ≤ n+2 →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell →
      n*F^2 ≤ Real.exp ((86/100 : ℝ)*Real.log r) →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ (c/240000)*Real.log r/(4*F) →
      (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
      Real.log (Fintype.card V : ℝ) ≤ z*F →
      (∀ (H : Submodule (ZMod 2) V) (x : V),
        (∑ y : V, if y-x ∈ H then μ y else 0) ≤
          Real.exp (b₀-(c/F)*(Module.finrank (ZMod 2) V-Module.finrank (ZMod 2) H : ℕ))) →
      ∃ k : ℕ, (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
        Real.sqrt r+
          (Real.log ((Fintype.card V : ℝ)*∑ x : V, countingConvolutionPower μ (2^k) x^2)+Real.log r)/(c/F) ≤ ε*ell := by
  sorry


theorem eventually_source_half_group_mixing (q B : ℝ)
    (hq : 0 < q) (hq₁ : q < 1) (hB : 0 < B) :
    ∀ᶠ r : ℝ in atTop, ∀ m ell : ℕ,
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((96/100 : ℝ)*Real.log r) ≤ (ell : ℝ) →
      (2:ℝ)^m*q^ell ≤ Real.exp (-B*Real.log r) := by
  sorry


theorem eventually_source_half_group_lengths :
    ∀ᶠ r : ℝ in atTop, ∀ ell : ℕ,
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) →
      0 < ell/2 ∧ Real.exp ((96/100 : ℝ)*Real.log r) ≤ (ell/2 : ℕ) ∧
      Real.exp ((96/100 : ℝ)*Real.log r) ≤ ((ell-ell/2 : ℕ) : ℝ) := by
  sorry


theorem exists_uniform_source_parameter_choice (c₀ C τ A : ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1/10) (hC : 16 ≤ C) (hτ : 0 < τ) (hA : 1 ≤ A) :
    ∃ b c : ℝ, 0 < b ∧ b < 1/10000 ∧ 3*b ≤ τ/4 ∧
      0 < c ∧ c ≤ 1/4 ∧ 16*C*c^3 ≤ τ ∧ 2*c^3 ≤ 1 ∧
      ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ z → 1 ≤ F →
        F^3 ≤ c^3*Real.log z → r ≤ Real.exp ((1+b/F)*Real.log z) → z ≤ A*r →
        let a := min (z/r) (1/10 : ℝ)
        let ell := ⌊a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8⌋₊
        let g := ⌊2*r/(ell : ℝ)⌋₊
        ∃ m : ℕ, 0 < ell ∧ 0 < g ∧ 0 < m ∧ Even m ∧
          |(m : ℝ)-Real.sqrt r*(Real.log r)^6| ≤ 1 ∧
          Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) ∧ (ell : ℝ) ≤ r/100 ∧
          r < ((g*ell : ℕ) : ℝ) ∧ ((g*ell : ℕ) : ℝ) ≤ 2*r ∧
          (g : ℝ) ≤ Real.exp ((4/100 : ℝ)*Real.log r) ∧
          Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) ∧
          ((g*m : ℕ) : ℝ) ≤ Real.exp ((55/100 : ℝ)*Real.log r) ∧
          ((⌈((g*m : ℕ) : ℝ)*(Real.log r)^2⌉₊ : ℕ) : ℝ) ≤ Real.exp ((56/100 : ℝ)*Real.log r) ∧
          F^3 ≤ Real.log r ∧ (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a ∧
          a*r ≤ z ∧ z ≤ (10*A)*a*r ∧
          Real.exp ((99/100 : ℝ)*Real.log r) ≤ z ∧
          Real.exp ((94/100 : ℝ)*Real.log r) ≤ (c₀/F)*z*Real.exp (-C*F^2) ∧
          Real.exp ((98/100 : ℝ)*Real.log r) ≤ (c₀/F)*r ∧
          2*C*F^2 ≤ τ*Real.log r/(4*F) := by
  sorry


theorem eventually_uniform_source_row_sum_budget (C τ b K A c ε : ℝ)
    (hτ : 0 < τ) (hK : 0 < K) (hA : 0 < A) (hε : 0 < ε) (hb : 3*b ≤ τ/4) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell n E : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell →
      n*F^2 ≤ Real.exp ((86/100 : ℝ)*Real.log r) →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ τ*Real.log r/(4*F) →
      (E+Real.log r)/(c/F) ≤
        A*(z*F^2*Real.exp (-τ*Real.log r/F)+(n+Real.log r+1)*F^2) →
      Real.sqrt r+(E+Real.log r)/(c/F) ≤ ε*ell := by
  sorry


theorem eventually_source_record_square_budget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ s m : ℝ,
      0 ≤ s → s ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ m →
      (s+Real.log r)^2 ≤ ε*m := by
  sorry


theorem eventually_source_packet_degree_error_budget (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ m : ℝ,
      |m-Real.sqrt r*(Real.log r)^6| ≤ 1 →
      C*Real.sqrt (r*Real.log r) ≤ ε*m := by
  sorry


theorem eventually_source_weight_table_entropy (c C K : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell m D J : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → a ≤ 1 → 0 < z → a*r ≤ z →
      0 ≤ ell → ell ≤ a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 →
      0 ≤ m → m ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      0 ≤ J → D ≤ K*(r*Real.log r/z+Real.log r) → J ≤ (r*Real.log r/z)*D →
      ell*Real.log (m+1)+ell*J*Real.log 2 ≤ ((c/F)*z*Real.exp (-C*F^2))/32 := by
  sorry

theorem binary_even_affine_sum_mem {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (U : Submodule (ZMod 2) E) (a : E) (x : I → E)
    (hcard : Even (Fintype.card I)) (hx : ∀ i, x i-a ∈ U) : (∑ i, x i) ∈ U := by
  sorry


theorem binary_even_main_reserve_sum_mem {P Q E : Type*} [Fintype P]
    [AddCommGroup E] [Module (ZMod 2) E]
    (U : Submodule (ZMod 2) E) (a : E) (x : P → E) (f : Q → E) (R : Finset Q)
    (hcard : Even (Fintype.card P+R.card))
    (hx : ∀ p, x p-a ∈ U) (hf : ∀ q ∈ R, f q-a ∈ U) :
    ((∑ p, x p)+∑ q ∈ R, f q) ∈ U := by
  sorry


theorem constant_completion_class_law {Ω : Type*} [DecidableEq Ω]
    (T : Finset Ω) (μ p : Ω → ℝ) (c Z : ℝ)
    (hc : 0 < c) (hZ : 0 < Z) (hT : 0 < ∑ ω ∈ T, μ ω)
    (hp : ∀ ω ∈ T, p ω = c) :
    0 < ∑ ω ∈ T, μ ω*p ω/Z ∧
      ∀ ω, (if ω ∈ T then (μ ω*p ω/Z)/(∑ η ∈ T, μ η*p η/Z) else 0) =
        if ω ∈ T then μ ω/(∑ η ∈ T, μ η) else 0 := by
  sorry


theorem normalized_constant_class_law {Ω : Type*} [DecidableEq Ω]
    (T : Finset Ω) (μ : Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hconst : ∀ ω ∈ T, μ ω = c) :
    ∀ ω, (if ω ∈ T then μ ω/(∑ η ∈ T, μ η) else 0) =
      if ω ∈ T then 1/(T.card : ℝ) else 0 := by
  sorry


theorem exists_main_role_trace_prescription {P Q V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (L : Q → Module.Dual (ZMod 2) E) (hli : LinearIndependent (ZMod 2) L)
    (c : Q → ZMod 2) (bits : Q → P → ZMod 2) (u : V → E) (banks : P → Finset V)
    (hcell : ∀ p α, (traceCell u (banks p)
      (Submodule.span (ZMod 2) (Set.range L)) α).Nonempty) :
    ∃ α : P → Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)),
    ∃ x : P → V,
      (∀ p, x p ∈ traceCell u (banks p) (Submodule.span (ZMod 2) (Set.range L)) (α p)) ∧
      (∀ p, x p ∈ banks p) ∧
      ∀ p v, v ∈ traceCell u (banks p) (Submodule.span (ZMod 2) (Set.range L)) (α p) →
        ∀ q, L q (u v)+c q = bits q p := by
  sorry


theorem uniform_moment_completion_probability_bounds {I J E : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : X (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : X (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (X (.inr j))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) (v : E) :
    (1-ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) ≤
      ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ)/Fintype.card (∀ i, X i) ∧
    ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ)/Fintype.card (∀ i, X i) ≤
      (1+ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) := by
  sorry


theorem uniform_moment_sum_fibre_nonempty {I J E : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : X (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : X (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (X (.inr j))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) (hε : ε < 1) (v : E) :
    (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).Nonempty := by
  sorry


theorem moment_completion_conditioned_marginal {Ω I J E : Type*}
    [Fintype Ω] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (f : ∀ i, X i → E) (E₀ g : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : X (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : X (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (X (.inr j))| ≤ Real.exp (-g))
    (ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε)
    (target : Ω → E) :
    let Z := ∑ xy : Ω × (∀ i, X i), if (∑ i, f i (xy.2 i)) = target xy.1
      then μ xy.1 * (1/(Fintype.card (∀ i, X i) : ℝ)) else 0
    let marginal := fun x : Ω =>
      (∑ y : (∀ i, X i), if (∑ i, f i (y i)) = target x
        then μ x * (1/(Fintype.card (∀ i, X i) : ℝ)) else 0)/Z
    0 < Z ∧ (∀ x, 0 ≤ marginal x) ∧ (∑ x, marginal x) = 1 ∧
      ∀ x, (1-4*ε)*μ x ≤ marginal x ∧ marginal x ≤ (1+4*ε)*μ x := by
  sorry


theorem disjoint_banks_filling_injective {I V : Type*}
    (banks : I → Finset V) (hbank : Pairwise (fun i j => Disjoint (banks i) (banks j)))
    (f : I → V) (hf : ∀ i, f i ∈ banks i) : Function.Injective f := by
  sorry


theorem physical_main_reserve_filling_injective {P Q C V : Type*}
    (banks : P ⊕ Q → Finset V)
    (hbank : Pairwise (fun i j => Disjoint (banks i) (banks j)))
    (x : P → V) (f : Q → V) (hx : ∀ p, x p ∈ banks (Sum.inl p))
    (hf : ∀ q, f q ∈ banks (Sum.inr q)) (s : C → Q) (hs : Function.Injective s) :
    Function.Injective (Sum.elim x (fun c => f (s c))) := by
  sorry


theorem physical_reference_sum_target_mem {P Q E : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    [AddCommGroup E] [Module (ZMod 2) E]
    (G : SimpleGraph (P ⊕ Q)) (B : LinearMap.BilinForm (ZMod 2) E)
    (U : Submodule (ZMod 2) E) (a : E) (f : Q → E) (x : P → E) (R : Finset Q)
    (L : Q → Module.Dual (ZMod 2) U) (hL : ∀ q y, L q y = B (f q) y.val)
    (hparity : Even (Fintype.card P+R.card))
    (hx : ∀ p, x p-a ∈ U) (hf : ∀ q ∈ R, f q-a ∈ U)
    (hrows : ∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
      G.adjMatrix (ZMod 2) (Sum.inr q) v) = 0)
    (hmain : ∀ q p, B (f q) (x p) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p))
    (hreserve : ∀ q r, B (f q) (f r) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) :
    ∃ w : U, w.val = (∑ p, x p)+∑ q ∈ R, f q ∧
      w ∈ (Submodule.span (ZMod 2) (Set.range L)).dualCoannihilator := by
  sorry


theorem reserve_baseline_adjacency_sum {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (G : SimpleGraph (P ⊕ Q)) (R : Finset Q) (q : Q) :
    (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
      G.adjMatrix (ZMod 2) (Sum.inr q) v) =
      (∑ p : P, G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p))+
        ∑ r ∈ R, G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r) := by
  sorry


theorem physical_reserve_sum_compatibility {P Q E : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] [AddCommGroup E] [Module (ZMod 2) E]
    (G : SimpleGraph (P ⊕ Q)) (B : LinearMap.BilinForm (ZMod 2) E)
    (f : Q → E) (x : P → E) (R : Finset Q)
    (hrows : ∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
      G.adjMatrix (ZMod 2) (Sum.inr q) v) = 0)
    (hmain : ∀ q p, B (f q) (x p) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p))
    (hreserve : ∀ q r, B (f q) (f r) = G.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) :
    ∀ y ∈ Submodule.span (ZMod 2) (Set.range f), B y ((∑ p, x p)+∑ q ∈ R, f q) = 0 := by
  sorry


theorem exists_reserve_rows_compatible_completion {P Q : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (G : SimpleGraph (P ⊕ Q)) (R : Finset Q) (anchor : Q → Q)
    (hanchor : ∀ q, q ∉ R → anchor q ∈ R)
    (Allowed : Finset (P ⊕ Q) → Prop)
    (hallowed : ∀ T, Allowed T → ∀ q, q ∉ R → ¬(Sum.inr q ∈ T ∧ Sum.inr (anchor q) ∈ T))
    (hselected : ∀ q ∈ R,
      (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
        G.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) :
    let S := (Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr
    ∃ H : SimpleGraph (P ⊕ Q),
      (∀ q, (∑ v ∈ S, H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, H.Adj u v ↔ G.Adj u v) ∧
      ∀ T, Allowed T → ∀ u ∈ T, ∀ v ∈ T, H.Adj u v ↔ G.Adj u v := by
  sorry


theorem selected_adjacency_row_sum {A V : Type*} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V] (G : SimpleGraph V) (f : A → V)
    (hf : Function.Injective f) (a : A) :
    (∑ v ∈ Finset.univ.image f, G.adjMatrix (ZMod 2) (f a) v) =
      ((G.comap f).degree a : ZMod 2) := by
  sorry


theorem even_selected_degree_adjacency_row_zero {A V : Type*} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V] (G : SimpleGraph V) (f : A → V)
    (hf : Function.Injective f) (a : A) (hd : Even ((G.comap f).degree a)) :
    (∑ v ∈ Finset.univ.image f, G.adjMatrix (ZMod 2) (f a) v) = 0 := by
  sorry


theorem source_moment_completion_exponent (E g q lam ell B L : ℝ)
    (hlam : 0 ≤ lam) (hell : 0 ≤ ell) (hq : ell/2 ≤ q) (hg : lam/2 ≤ g)
    (hbudget : E+B*L ≤ lam*ell/8) :
    Real.exp (E-g*q) ≤ Real.exp (-B*L) := by
  sorry


theorem eventually_source_dyadic_moment_block_length :
    ∀ᶠ r : ℝ in atTop, ∀ ell k : ℕ,
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) →
      (2:ℝ)^(2*k) ≤ r → 2*(2^k) ≤ ell/2 := by
  sorry


theorem source_slicing_distance_rounding (K s L : ℝ) (m : ℕ)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hsquare : 4*(K+2)*(s+L)^2 ≤ (m : ℝ)/24) :
    let D := ⌈3*(K+2)*(s+L)⌉₊
    let R := D/3
    0 < D ∧ K*(s+L) ≤ (R : ℝ) ∧
      (D : ℝ) ≤ 4*(K+2)*(s+L) ∧ (D : ℝ) ≤ (m : ℝ)/24 ∧
      s*(D : ℝ) ≤ (m : ℝ)/24 ∧ 2*R < D+1 ∧
      ∀ J : ℕ, (J : ℝ) ≤ s*(D : ℝ) → J ≤ m ∧ 2*R < m-J := by
  sorry


theorem eventually_source_controller_error_budget (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ m t M width Δ : ℝ,
      |m-Real.sqrt r*(Real.log r)^6| ≤ 1 → m ≤ t → t*(Real.log r)^2 ≤ M →
      m/2 ≤ width → |Δ| ≤ C*r*Real.sqrt (Real.log r) →
      t+Real.log r+M/t+C*Real.sqrt (r*Real.log r)+|Δ|/width+1 ≤ ε*M := by
  sorry

theorem exists_balanced_binary_panel_family (t k m : ℕ) (ht : 0 < t)
    (p q : (Fin k ⊕ Fin m) → ℕ) (hp : ∀ j, p j ≤ t) (hq : ∀ j, q j ≤ t)
    (hlo : ∀ j : Fin k, p (Sum.inl j)*q (Sum.inl j) = 2^(j:ℕ))
    (hhi : ∀ j : Fin m, p (Sum.inr j)*q (Sum.inr j) = 2^k) :
    ∃ C : ∀ j : Fin k ⊕ Fin m, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t),
    ∃ ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ,
      (∀ j a, (C j (Sum.inl a)).card = q j) ∧
      (∀ j a, (C j (Sum.inr a)).card = p j) ∧
      (∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0) ∧
      (∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2:ℤ)^(j:ℕ)) ∧
      (∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2:ℤ)^k) ∧
      ∀ j i, |(ℓ j i : ℝ)-(∑ a, (ℓ j a : ℝ))/t| ≤ 1 := by
  sorry


theorem exists_balanced_panel_controller_sets (t p q : ℕ) (ht : 0 < t)
    (hp : p ≤ t) (hq : q ≤ t) :
    ∃ C : (Fin p ⊕ Fin q) → Finset (Fin t),
      (∀ a, (C (Sum.inl a)).card = q) ∧ (∀ a, (C (Sum.inr a)).card = p) ∧
      (∑ i : Fin t, ∑ a : Fin p ⊕ Fin q, if i ∈ C a then (1:ℤ) else 0) = 2*(p:ℤ)*q ∧
      ∀ i : Fin t,
        |((∑ a : Fin p ⊕ Fin q, if i ∈ C a then (1:ℤ) else 0) : ℝ)-(2*(p:ℝ)*q)/t| ≤ 1 := by
  sorry


theorem exists_source_panel_top_scale (t : ℕ) (ht : 8 ≤ t) :
    ∃ k : ℕ, (t:ℝ)/16 ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (t:ℝ)/8 := by
  sorry


theorem source_top_panel_capacity (t M k : ℕ) (ht : 0 < t)
    (hL : (t:ℝ)/16 ≤ (2:ℝ)^k) :
    let m := ⌈(t:ℝ)*M/(2*((2:ℝ)^k)^2)⌉₊
    t*M ≤ 2*(m*2^(2*k)) ∧ (m:ℝ) ≤ 128*(M:ℝ)/t+1 := by
  sorry


theorem source_panel_pair_budget (t M k : ℕ) (ht : 512 ≤ t)
    (hM : 4*(2*k+1) ≤ M) (hL : (t:ℝ)/16 ≤ (2:ℝ)^k) :
    2*k+⌈(t:ℝ)*M/(2*((2:ℝ)^k)^2)⌉₊ ≤ M := by
  sorry


theorem exists_binary_reserve_selection_amalgamation {B A₁ A₂ C₁ C₂ : Type*}
    [Fintype B] [DecidableEq B] [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂]
    (H : SimpleGraph B) (G₁ : SimpleGraph (B ⊕ A₁)) (G₂ : SimpleGraph (B ⊕ A₂))
    (hbase₁ : ∀ x y, ¬G₁.Adj (Sum.inl x) (Sum.inl y))
    (hbase₂ : ∀ x y, ¬G₂.Adj (Sum.inl x) (Sum.inl y)) :
    ∃ Γ : SimpleGraph (B ⊕ (A₁ ⊕ A₂)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      ∀ (f₁ : C₁ → A₁) (f₂ : C₂ → A₂), Function.Injective f₁ → Function.Injective f₂ →
        Function.Injective (Sum.map f₁ f₂) ∧
        (∀ c : C₁, (Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree (Sum.inr (Sum.inl c)) =
          (G₁.comap (Sum.map id f₁)).degree (Sum.inr c)) ∧
        (∀ c : C₂, (Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree (Sum.inr (Sum.inr c)) =
          (G₂.comap (Sum.map id f₂)).degree (Sum.inr c)) ∧
        ∀ b : B, ((Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree (Sum.inl b) : ℤ) =
          (H.degree b : ℤ)+((G₁.comap (Sum.map id f₁)).degree (Sum.inl b) : ℤ)+
            ((G₂.comap (Sum.map id f₂)).degree (Sum.inl b) : ℤ) := by
  sorry


theorem exists_block_choice_anchors {Q B : Type*} [DecidableEq Q]
    (R : Finset Q) (block : Q → B) (alt : Q → Bool) (baseline : B → Bool)
    (hR : ∀ q, q ∈ R ↔ alt q = baseline (block q))
    (hblock : ∀ b, ∃ q ∈ R, block q = b) :
    ∃ anchor : Q → Q, (∀ q, anchor q ∈ R) ∧ (∀ q, block (anchor q) = block q) ∧
      ∀ T : Finset Q, (∃ bits : B → Bool, ∀ q ∈ T, alt q = bits (block q)) →
        ∀ q, q ∉ R → ¬(q ∈ T ∧ anchor q ∈ T) := by
  sorry


theorem exists_even_defect_full_reserve {K : Type*} [Fintype K] [DecidableEq K]
    (t h d p₀ k m M : ℕ) (ht : Even t) (htd : t ≤ d)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ)
    (p q : (Fin k ⊕ Fin m) → ℕ) (hp : ∀ j, p j ≤ t) (hq : ∀ j, q j ≤ t)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t))
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (htpos : 0 < t) (hpairs : k+m ≤ M) (hcapacity : t*M ≤ 2*(m*2^k))
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2:ℤ)^(j:ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2:ℤ)^k)
    (hbal : ∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1)
    (htransfer : ∀ w : Fin t → ℤ, (∑ i, w i) = 0 →
      (∀ i, |(w i:ℝ)| ≤ 3*(M:ℝ)) →
      ∃ a : K → ℤ, (∀ j, |a j| ≤ (cap j:ℤ)) ∧ ∀ i, w i = ∑ j, a j*v j i)
    (RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h))
    (hRT : ∀ u b, (RT u b).card = d-t/2)
    (RP : ∀ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h))
    (hRPp : ∀ u a, (RP u (Sum.inl a)).card = d-q u.1)
    (hRPq : ∀ u a, (RP u (Sum.inr a)).card = d-p u.1)
    (RF : Fin p₀ → Finset (Fin h)) (hRF : ∀ a, (RF a).card = d-t) :
    let T := (Σ j, Fin (cap j))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    ∃ Γ : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
    ∃ (sT₀ : T → Bool → Bool) (sP₀ : (Fin k ⊕ Fin m) → Bool → Bool),
      let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
      let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
      let f₀ : P → Q := Sum.map (Sum.map fT₀ fP₀) id
      (∀ x y, ¬Γ.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ j, cap j)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ j, cap j)+(∑ j, 4*(p j+q j))+p₀ ∧
      Function.Injective f₀ ∧
      (∀ c : P, (Γ.comap (Sum.map id f₀)).degree (Sum.inr c) = d) ∧
      (∀ o : Fin h, ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o)):ℤ) =
        (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
        (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
        ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
      ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
        ∃ (sT : T → Bool → Bool) (sP : (Fin k ⊕ Fin m) → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (Γ.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, (Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) =
            (Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o))) ∧
          ∀ i : Fin t, ((Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)):ℤ) =
            ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ)+u i := by
  sorry


theorem exists_fixed_reserve_graph_with_loads {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (p d : ℕ) (hd : Fintype.card I ≤ d)
    (R : Fin p → Finset O) (hR : ∀ a, (R a).card = d-Fintype.card I) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ Fin p),
      (∀ x y, ¬G.Adj (Sum.inl x) (Sum.inl y)) ∧
      (∀ a b, ¬G.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ i a, G.Adj (Sum.inl (Sum.inl i)) (Sum.inr a)) ∧
      (∀ o a, G.Adj (Sum.inl (Sum.inr o)) (Sum.inr a) ↔ o ∈ R a) ∧
      (∀ a, G.degree (Sum.inr a) = d) ∧
      (∀ i, G.degree (Sum.inl (Sum.inl i)) = p) ∧
      ∀ o, G.degree (Sum.inl (Sum.inr o)) = ∑ a : Fin p, if o ∈ R a then 1 else 0 := by
  sorry


theorem exists_full_reserve_graph {K J : Type*} [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J]
    (t h d p₀ : ℕ) (ht : Even t) (htd : t ≤ d)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ)
    (p q : J → ℕ) (hp : ∀ j, p j ≤ t) (hq : ∀ j, q j ≤ t)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t))
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (ℓ : J → Fin t → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h))
    (hRT : ∀ u b, (RT u b).card = d-t/2)
    (RP : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h))
    (hRPp : ∀ u a, (RP u (Sum.inl a)).card = d-q u.1)
    (hRPq : ∀ u a, (RP u (Sum.inr a)).card = d-p u.1)
    (RF : Fin p₀ → Finset (Fin h)) (hRF : ∀ a, (RF a).card = d-t) :
    let T := (Σ k, Fin (cap k))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    ∃ Γ : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
      (∀ x y, ¬Γ.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ k, cap k)+(∑ j, 4*(p j+q j))+p₀ ∧
      ∀ (a : K → ℤ) (δ : J → ℤ), (∀ k, |a k| ≤ (cap k:ℤ)) →
        (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) →
        ∃ (sT : T → Bool → Bool) (sP : J → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (Γ.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, ((Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) : ℤ) =
            (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
            (∑ u : J × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
            ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
          ∀ i : Fin t, ((Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)) : ℤ) =
            Fintype.card T+(∑ j, ℓ j i)+p₀+(∑ k, a k*v k i)+(∑ j, δ j*ℓ j i) := by
  sorry


theorem exists_full_reserve_ordinary_allocation {K J : Type*} [Fintype K] [Fintype J]
    (t h d p₀ : ℕ) (hh : 0 < h) (hd : d ≤ h)
    (cap : K → ℕ) (p q : J → ℕ) :
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
      (∀ u b, (RT u b).card = d-t/2) ∧
      (∀ u a, (RP u (Sum.inl a)).card = d-q u.1) ∧
      (∀ u a, (RP u (Sum.inr a)).card = d-p u.1) ∧
      (∀ a, (RF a).card = d-t) ∧
      ∀ o : Fin h,
        |((∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : J × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-
          (2*(∑ k, (cap k:ℝ))*((d-t/2:ℕ):ℝ)+
            (∑ j, (2*(p j:ℝ)*((d-q j:ℕ):ℝ)+2*(q j:ℝ)*((d-p j:ℕ):ℝ)))+
            (p₀:ℝ)*((d-t:ℕ):ℝ))/h| ≤ 1 := by
  sorry


theorem moment_uniform_conditioned_block_marginal {A I J E : Type*}
    [Fintype A] [Nonempty A] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : X (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : X (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (X (.inr j))| ≤ Real.exp (-g))
    (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε)
    (target : A → E) :
    let T := Finset.univ.filter (fun xy : A × (∀ i, X i) => ∑ i, f i (xy.2 i) = target xy.1)
    T.Nonempty ∧ ∀ x : A,
      (1-4*ε)/(Fintype.card A : ℝ) ≤
        ((Finset.univ.filter (fun y : (∀ i, X i) => ∑ i, f i (y i) = target x)).card : ℝ)/T.card ∧
      ((Finset.univ.filter (fun y : (∀ i, X i) => ∑ i, f i (y i) = target x)).card : ℝ)/T.card ≤
        (1+4*ε)/(Fintype.card A : ℝ) := by
  sorry


theorem exists_three_reserve_selection_amalgamation {B A₁ A₂ A₃ C₁ C₂ C₃ : Type*}
    [Fintype B] [DecidableEq B] [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype A₃] [DecidableEq A₃]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂] [Fintype C₃] [DecidableEq C₃]
    (H : SimpleGraph B) (G₁ : SimpleGraph (B ⊕ A₁)) (G₂ : SimpleGraph (B ⊕ A₂))
    (G₃ : SimpleGraph (B ⊕ A₃))
    (hbase₁ : ∀ x y, ¬G₁.Adj (Sum.inl x) (Sum.inl y))
    (hbase₂ : ∀ x y, ¬G₂.Adj (Sum.inl x) (Sum.inl y))
    (hbase₃ : ∀ x y, ¬G₃.Adj (Sum.inl x) (Sum.inl y)) :
    ∃ Γ : SimpleGraph (B ⊕ ((A₁ ⊕ A₂) ⊕ A₃)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      ∀ (f₁ : C₁ → A₁) (f₂ : C₂ → A₂) (f₃ : C₃ → A₃),
        Function.Injective f₁ → Function.Injective f₂ → Function.Injective f₃ →
        Function.Injective (Sum.map (Sum.map f₁ f₂) f₃) ∧
        (∀ c : C₁, (Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inr (Sum.inl (Sum.inl c))) =
          (G₁.comap (Sum.map id f₁)).degree (Sum.inr c)) ∧
        (∀ c : C₂, (Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inr (Sum.inl (Sum.inr c))) =
          (G₂.comap (Sum.map id f₂)).degree (Sum.inr c)) ∧
        (∀ c : C₃, (Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inr (Sum.inr c)) =
          (G₃.comap (Sum.map id f₃)).degree (Sum.inr c)) ∧
        ∀ b : B, ((Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inl b) : ℤ) =
          (H.degree b : ℤ)+((G₁.comap (Sum.map id f₁)).degree (Sum.inl b) : ℤ)+
            ((G₂.comap (Sum.map id f₂)).degree (Sum.inl b) : ℤ)+
              ((G₃.comap (Sum.map id f₃)).degree (Sum.inl b) : ℤ) := by
  sorry


theorem exists_uniform_graph_construction_setup (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ z₀ : ℝ, 16 ≤ C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F → (reg G : ℝ) ≤ (Real.log N) ^ 2 →
        ∀ {C : Type*} [Fintype C] [Nonempty C],
        (Fintype.card C : ℝ) ≤ (Real.log N) ^ a₀ →
        ∃ (X : Finset (Fin N)) (a : LabelSpace G)
          (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
          X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
          (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
           let u := recenteredLabels (vertexLabel G) X a ha
           let S := binarySpectrum u X
             (Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₁ * F ^ 2))))
           Module.finrank (ZMod 2) U ≤ binaryRank G ∧
           (∀ (Q : AffineSubspace (ZMod 2) U) (j : ℕ),
             j+Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
             ((X.filter (fun v => u v ∈ Q)).card : ℝ)/X.card ≤ Real.exp (-(c₀/F)*j)) ∧
           (∀ L : Module.Dual (ZMod 2) U, L ≠ 0 →
             |binaryFourier u X L| ≤ 2*Real.exp (-(c₀/F))-1) ∧
           (∀ L : Module.Dual (ZMod 2) U,
             (X.filter (fun y => traceLinearForm G U y = L)).card ≤ 2*reg G) ∧
           (S.card : ℝ) ≤ Real.exp (κ*Real.log N) ∧
           ∃ B : C → Finset (Fin N),
             (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
             (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
             (∀ i, (B i).Nonempty ∧
               |((B i).card : ℝ)-X.card/Fintype.card C| ≤
                 (Real.exp (-Real.log N/10)/4)*X.card/Fintype.card C ∧
               (X.card : ℝ) ≤ 2*Fintype.card C*(B i).card ∧
               ∀ L : Module.Dual (ZMod 2) U,
                 |binaryFourier u (B i) L-binaryFourier u X L| ≤ Real.exp (-Real.log N/10)) ∧
             ∀ (n : ℕ), (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log (Real.log N)) →
             ∀ (ρ : Fin n → C) (H : SimpleGraph (Fin n)),
             ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ B (ρ i)) ∧
               LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
               IsProtected (Submodule.span (ZMod 2)
                 (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
               (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j)) := by
  sorry

theorem exists_calibrated_full_reserve_allocation {K J : Type*} [Fintype K] [Fintype J]
    (t h : ℕ) (ht : Even t) (htpos : 0 < t) (hh : 16 ≤ h)
    (hth : (t:ℝ) ≤ (h:ℝ)/4) (cap : K → ℕ) (p q : J → ℕ)
    (hp : ∀ j, (p j:ℝ) ≤ (t:ℝ)/8) (hq : ∀ j, (q j:ℝ) ≤ (t:ℝ)/8)
    (hsmall : ((2*(∑ k, cap k):ℕ):ℝ)+((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ (h:ℝ)/1000) :
    ∃ p₀ d : ℕ,
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
      Even (h+t+2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀) ∧ Even d ∧ t ≤ d ∧ d ≤ h ∧
      (p₀:ℝ) ≤ 4*((2*(∑ k, cap k):ℕ):ℝ)^2/h+16*((∑ j, 2*(p j+q j):ℕ):ℝ)+1 ∧
      (∀ u b, (RT u b).card = d-t/2) ∧
      (∀ u a, (RP u (Sum.inl a)).card = d-q u.1) ∧
      (∀ u a, (RP u (Sum.inr a)).card = d-p u.1) ∧
      (∀ a, (RF a).card = d-t) ∧
      |(d:ℝ)-(((h:ℝ)+t-1)/2+((2*(∑ k, cap k):ℕ):ℝ)/2+
        (∑ j, 2*(p j:ℝ)*q j)/t+p₀)| ≤ 1 ∧
      ∀ o : Fin h,
        |(((h:ℝ)+t-1)/2+
          (∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : J × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-(d:ℝ)| ≤ 3 := by
  sorry


theorem exists_even_defect_full_reserve_with_baseline_loads {K : Type*} [Fintype K] [DecidableEq K]
    (t h d p₀ k m M : ℕ) (ht : Even t) (htd : t ≤ d)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ)
    (p q : (Fin k ⊕ Fin m) → ℕ) (hp : ∀ j, p j ≤ t) (hq : ∀ j, q j ≤ t)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t))
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (htpos : 0 < t) (hpairs : k+m ≤ M) (hcapacity : t*M ≤ 2*(m*2^k))
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2:ℤ)^(j:ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2:ℤ)^k)
    (hbal : ∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1)
    (htransfer : ∀ w : Fin t → ℤ, (∑ i, w i) = 0 →
      (∀ i, |(w i:ℝ)| ≤ 3*(M:ℝ)) →
      ∃ a : K → ℤ, (∀ j, |a j| ≤ (cap j:ℤ)) ∧ ∀ i, w i = ∑ j, a j*v j i)
    (RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h))
    (hRT : ∀ u b, (RT u b).card = d-t/2)
    (RP : ∀ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h))
    (hRPp : ∀ u a, (RP u (Sum.inl a)).card = d-q u.1)
    (hRPq : ∀ u a, (RP u (Sum.inr a)).card = d-p u.1)
    (RF : Fin p₀ → Finset (Fin h)) (hRF : ∀ a, (RF a).card = d-t) :
    let T := (Σ j, Fin (cap j))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    ∃ Γ : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
    ∃ (sT₀ : T → Bool → Bool) (sP₀ : (Fin k ⊕ Fin m) → Bool → Bool),
      let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
      let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
      let f₀ : P → Q := Sum.map (Sum.map fT₀ fP₀) id
      (∀ x y, ¬Γ.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ j, cap j)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ j, cap j)+(∑ j, 4*(p j+q j))+p₀ ∧
      Function.Injective f₀ ∧
      (∀ c : P, (Γ.comap (Sum.map id f₀)).degree (Sum.inr c) = d) ∧
      (∀ o : Fin h, ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o)):ℤ) =
        (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
        (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
        ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
      (∀ i : Fin t, ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ) =
        Fintype.card T+(∑ j, ℓ j i)+p₀) ∧
      ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
        ∃ (sT : T → Bool → Bool) (sP : (Fin k ⊕ Fin m) → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (Γ.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, (Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) =
            (Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o))) ∧
          ∀ i : Fin t, ((Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)):ℤ) =
            ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ)+u i := by
  sorry


theorem exists_full_reserve_choice_blocks {K J : Type*} [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] (cap : K → ℕ) (p q : J → ℕ) (p₀ : ℕ)
    (hside : ∀ j, Nonempty (Fin (p j) ⊕ Fin (q j))) :
    let T := Σ k, Fin (cap k)
    let AT := Σ _u : T, Bool × Bool
    let CT := T × Bool
    let AP := Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))
    let CP := Σ u : J × Bool, Fin (p u.1) ⊕ Fin (q u.1)
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    let B := (CT ⊕ (J × Bool)) ⊕ Fin p₀
    let S := (T → Bool → Bool) × (J → Bool → Bool)
    let f : S → P → Q := fun s => Sum.map
      (Sum.map (fun x : CT => (⟨x.1,(x.2,s.1 x.1 x.2)⟩ : AT))
        (fun x : CP => (⟨x.1,(s.2 x.1.1 x.1.2,x.2)⟩ : AP))) id
    ∃ (block : Q → B) (alt : Q → Bool) (bits : S → B → Bool),
      (∀ s, Function.Injective (f s)) ∧
      (∀ s z, z ∈ Finset.univ.image (f s) ↔ alt z = bits s (block z)) ∧
      (∀ s b, ∃ z ∈ Finset.univ.image (f s), block z = b) ∧
      ∀ s c, alt (f s c) = bits s (block (f s c)) := by
  sorry


theorem full_reserve_selection_parity_completion {Main K J : Type*} [Fintype Main] [DecidableEq Main] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] (cap : K → ℕ) (p q : J → ℕ) (p₀ : ℕ)
    (hside : ∀ j, Nonempty (Fin (p j) ⊕ Fin (q j))) :
    let T := Σ k, Fin (cap k)
    let AT := Σ _u : T, Bool × Bool
    let CT := T × Bool
    let AP := Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))
    let CP := Σ u : J × Bool, Fin (p u.1) ⊕ Fin (q u.1)
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    let B := (CT ⊕ (J × Bool)) ⊕ Fin p₀
    let S := (T → Bool → Bool) × (J → Bool → Bool)
    let f : S → P → Q := fun s => Sum.map
      (Sum.map (fun x : CT => (⟨x.1,(x.2,s.1 x.1 x.2)⟩ : AT))
        (fun x : CP => (⟨x.1,(s.2 x.1.1 x.1.2,x.2)⟩ : AP))) id
    ∀ (G : SimpleGraph (Main ⊕ Q)) (baseline : S),
      (∀ c, Even ((G.comap (Sum.map id (f baseline))).degree (Sum.inr c))) →
      ∃ H : SimpleGraph (Main ⊕ Q),
        (∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : Main → Main ⊕ Q)) ∪
          (Finset.univ.image (f baseline)).image Sum.inr),
            H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
        (∀ x y, H.Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj (Sum.inl x) (Sum.inl y)) ∧
        (∀ s, H.comap (Sum.map id (f s)) = G.comap (Sum.map id (f s))) ∧
        ∀ s v, (H.comap (Sum.map id (f s))).degree v = (G.comap (Sum.map id (f s))).degree v := by
  sorry


theorem exists_selection_family_reserve_completion {P Q C S B : Type*}
    [Fintype P] [Fintype Q] [Fintype C] [DecidableEq P] [DecidableEq Q] [DecidableEq C]
    (G : SimpleGraph (P ⊕ Q)) (f : S → C → Q) (hf : ∀ s, Function.Injective (f s))
    (baseline : S) (block : Q → B) (alt : Q → Bool) (baseBits : B → Bool)
    (hbaseline : ∀ q, q ∈ Finset.univ.image (f baseline) ↔ alt q = baseBits (block q))
    (hblock : ∀ b, ∃ q ∈ Finset.univ.image (f baseline), block q = b)
    (hchoices : ∀ s, ∃ bits : B → Bool, ∀ c, alt (f s c) = bits (block (f s c)))
    (heven : ∀ c, Even ((G.comap (Sum.map id (f baseline))).degree (Sum.inr c))) :
    let R := Finset.univ.image (f baseline)
    let A := (Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr
    ∃ H : SimpleGraph (P ⊕ Q),
      (∀ q, (∑ v ∈ A, H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ p p', H.Adj (Sum.inl p) (Sum.inl p') ↔ G.Adj (Sum.inl p) (Sum.inl p')) ∧
      (∀ s, H.comap (Sum.map id (f s)) = G.comap (Sum.map id (f s))) ∧
      ∀ s v, (H.comap (Sum.map id (f s))).degree v = (G.comap (Sum.map id (f s))).degree v := by
  sorry

theorem sum_affine_adjacency_records {I V : Type*} [Fintype I]
    [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (U : Submodule (ZMod 2) V) (a : V) (x : I → V) :
    (∑ i, ((B (x i)).comp U.subtype,B (x i) a)) =
      ((B (∑ i, x i)).comp U.subtype,B (∑ i, x i) a) := by
  sorry


theorem affine_packet_sum_record_registered (m : ℕ) {Ω V : Type*}
    [DecidableEq Ω] [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (U : Submodule (ZMod 2) V) (a W : V)
    (label : Ω → V) (T : Finset (Fin m → Ω)) (ν : (Fin m → Ω) → ℝ)
    (hmass : 0 < ∑ ω ∈ T, ν ω)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2]
      (Module.Dual (ZMod 2) U × ZMod 2))
    (hF : ∀ ω c, F ω c = ∑ j, c j • ((B (label (ω j))).comp U.subtype,B (label (ω j)) a))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2)) (α : ℝ) (hα : α < 1)
    (hflat : ∀ c ∉ K, ∀ z,
      (∑ ω ∈ T.filter (fun ω => F ω c = z), ν ω) ≤ α*(∑ ω ∈ T, ν ω))
    (hrecord : ∀ ω ∈ T, (∑ j, label (ω j)) = W) :
    (fun _ : Fin m => (1:ZMod 2)) ∈ K := by
  sorry


theorem conditioned_product_rectangle_factorization {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (μ : Ω → ℝ) (ν : X → ℝ) (S : Finset Ω) (T : Finset X)
    (hS : 0 < ∑ ω ∈ S, μ ω) (hT : 0 < ∑ x ∈ T, ν x) :
    let Z := ∑ p : Ω × X, if p.1 ∈ S ∧ p.2 ∈ T then μ p.1*ν p.2 else 0
    0 < Z ∧ ∀ ω x,
      (if ω ∈ S ∧ x ∈ T then μ ω*ν x else 0)/Z =
        (if ω ∈ S then μ ω/(∑ η ∈ S, μ η) else 0)*
        (if x ∈ T then ν x/(∑ y ∈ T, ν y) else 0) := by
  sorry


theorem constant_class_event_product_factorization {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (μ : Ω → ℝ) (ν : X → ℝ) (S : Finset Ω) (T : Finset X) (E : Ω → X → Prop)
    (hS : 0 < ∑ ω ∈ S, μ ω) (hT : 0 < ∑ x ∈ T, ν x)
    (hE : ∀ ω ∈ S, ∀ x, E ω x ↔ x ∈ T) :
    let Z := ∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 then μ p.1*ν p.2 else 0
    0 < Z ∧ ∀ ω x,
      (if ω ∈ S ∧ E ω x then μ ω*ν x else 0)/Z =
        (if ω ∈ S then μ ω/(∑ η ∈ S, μ η) else 0)*
        (if x ∈ T then ν x/(∑ y ∈ T, ν y) else 0) := by
  sorry


theorem exists_four_record_terminal_packet_family (m H r : ℕ) {Ω E V : Type*}
    [Fintype Ω] [DecidableEq Ω] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (C u z : ℝ) (hC : 0 ≤ C) (hr : 2 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hH : H ≤ 2*r) (hm : m ≤ r)
    (hdim : (Module.finrank (ZMod 2) V:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ))
    (hscale : 10*Real.log (r:ℝ) ≤ u*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u*z))
    (adj : Fin H → Ω → Prop) (label : Ω → V)
    (parity : (Fin m → Ω) → Fin m → ZMod 2)
    (A : Finset (Fin m → Ω)) (hAmass : (∑ ω ∈ A, ∏ j, μ j (ω j)) ≤ 1) :
    let Rec := (Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)
    let C₀ := 2*(C+5)
    ∃ rec : (Fin m → Ω) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin m => adj i (y' j))).card) ∧
        (∀ j : Fin m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
      (∑ c : Rec, ∑ ω ∈ R c, ∏ j, μ j (ω j)) ≤ 2*Real.exp (-10*Real.log r) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*r*Real.log r/(u*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-u*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  sorry


theorem packet_record_regular_scale_bound (H m d r : ℕ) (C : ℝ)
    (hr : 2 ≤ r) (hC : 0 ≤ C) (hH : H ≤ 2*r) (hm : m ≤ r)
    (hd : (d:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ)) :
    (((m+1)^H*(H+1)^m*2^(d+m):ℕ):ℝ) ≤
      Real.exp ((2*(C+5))*(r:ℝ)*Real.log (r:ℝ)) := by
  sorry


theorem exists_recorded_terminal_packet_family (m : ℕ) {Ω E Rec : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Rec] [DecidableEq Rec] [Nonempty Rec]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (C u z r : ℝ) (hC : 0 ≤ C) (hr : 1 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10*Real.log r ≤ u*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u*z))
    (A : Finset (Fin m → Ω)) (rec : (Fin m → Ω) → Rec)
    (hAmass : (∑ ω ∈ A, ∏ j, μ j (ω j)) ≤ 1)
    (hcount : (Fintype.card Rec:ℝ) ≤ Real.exp (C*r*Real.log r)) :
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
      (∑ c : Rec, ∑ ω ∈ R c, ∏ j, μ j (ω j)) ≤ 2*Real.exp (-10*Real.log r) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C+20)*r*Real.log r/(u*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-u*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  sorry


theorem exists_reference_four_record_terminal_family (m H r : ℕ) {Ω E V : Type*}
    [Fintype Ω] [DecidableEq Ω] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (C u z : ℝ) (hC : 0 ≤ C) (hr : 2 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hH : H ≤ 2*r) (hm : m ≤ r)
    (hdim : (Module.finrank (ZMod 2) V:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ))
    (hscale : 10*Real.log (r:ℝ) ≤ u*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u*z))
    (adj : Fin H → Ω → Prop) (label : Ω → V)
    (parity : (Fin m → Ω) → Fin m → ZMod 2)
    (A : Finset (Fin m → Ω)) (hAmass : (∑ ω ∈ A, ∏ j, μ j (ω j)) ≤ 1)
    (ν : (Fin m → Ω) → ℝ) (D η : ℝ) (hD : 0 ≤ D)
    (hν : ∀ ω, ν ω ≤ D*(∏ j, μ j (ω j)))
    (hbad : (∑ ω, if ω ∉ A then ∏ j, μ j (ω j) else 0) ≤ η) :
    let Rec := (Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)
    let C₀ := 2*(C+5)
    ∃ rec : (Fin m → Ω) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin m => adj i (y' j))).card) ∧
        (∀ j : Fin m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
      (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ D*(η+2*Real.exp (-10*Real.log r)) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*r*Real.log r/(u*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-u*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  sorry


theorem reference_packet_discard_bound {Ω Rec : Type*} [Fintype Ω] [Fintype Rec]
    [DecidableEq Ω] (w ν : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (A : Finset Ω) (rec : Ω → Rec) (R : Rec → Finset Ω)
    (C η ζ : ℝ) (hC : 0 ≤ C) (hν : ∀ ω, ν ω ≤ C*w ω)
    (hA : (∑ ω, if ω ∉ A then w ω else 0) ≤ η)
    (hR : (∑ c : Rec, ∑ ω ∈ R c, w ω) ≤ ζ) :
    (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ C*(η+ζ) := by
  sorry


theorem protected_sup_generic_registered_image {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype E]
    [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E) (S : Finset E)
    (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ v : V, v ≠ 0 → L v ∉ (D:Set E).toFinset+S+S)
    (K : Submodule (ZMod 2) V) : IsProtected (D ⊔ K.map L) S := by
  sorry


theorem generic_registered_protected_structure {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E) (S : Finset E)
    (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ v : V, v ≠ 0 → L v ∉ (D:Set E).toFinset+S+S)
    (K : Submodule (ZMod 2) V) :
    IsProtected (D ⊔ K.map L) S ∧ Disjoint D (K.map L) ∧
      Module.finrank (ZMod 2) (K.map L) = Module.finrank (ZMod 2) K ∧
      Module.finrank (ZMod 2) (D ⊔ K.map L : Submodule (ZMod 2) E) =
        Module.finrank (ZMod 2) D+Module.finrank (ZMod 2) K := by
  sorry


theorem source_slicing_column_error_bound (ell a b L : ℝ) (hell : 1 ≤ ell)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = ell) (hL : 1 ≤ L) :
    4*Real.sqrt (a*L)+4*Real.sqrt (b*L)+1 ≤ 9*Real.sqrt (ell*L) := by
  sorry


theorem terminal_registered_protected_trace_space {Ω C E : Type*}
    [DecidableEq Ω] [AddCommGroup C] [Module (ZMod 2) C] [Module.Finite (ZMod 2) C]
    [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    (T : Finset Ω) (hT : T.Nonempty)
    (F : Ω → C →ₗ[ZMod 2] (E × ZMod 2)) (g : C →ₗ[ZMod 2] (E × ZMod 2))
    (K : Submodule (ZMod 2) C)
    (hreg : ∀ ω ∈ T, ∀ c ∈ K, F ω c = g c)
    (D : Submodule (ZMod 2) E) (S : Finset E) (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ ω ∈ T, ∀ c : C, c ≠ 0 → (F ω c).1 ∉ (D:Set E).toFinset+S+S) :
    let L := fun ω => (LinearMap.fst (ZMod 2) E (ZMod 2)).comp (F ω)
    let H := K.map ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp g)
    (∀ ω ∈ T, K.map (L ω) = H) ∧
      IsProtected (D ⊔ H) S ∧ Disjoint D H ∧
      Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) K ∧
      Module.finrank (ZMod 2) (D ⊔ H : Submodule (ZMod 2) E) =
        Module.finrank (ZMod 2) D+Module.finrank (ZMod 2) K ∧
      ∀ ω ∈ T, ∀ c ∈ K, L ω c ∈ D ⊔ H := by
  sorry


theorem terminal_sum_record_protected_structure (m : ℕ) {Ω V E : Type*}
    [DecidableEq Ω] [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    (A : V →ₗ[ZMod 2] (E × ZMod 2)) (label : Ω → V) (W : V)
    (T : Finset (Fin m → Ω)) (ν : (Fin m → Ω) → ℝ) (hmass : 0 < ∑ ω ∈ T, ν ω)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
    (hF : ∀ ω c, F ω c = ∑ j, c j • A (label (ω j)))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (g : (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
    (hreg : ∀ ω ∈ T, ∀ c ∈ K, F ω c = g c)
    (α : ℝ) (hα : α < 1)
    (hflat : ∀ c ∉ K, ∀ z, (∑ ω ∈ T.filter (fun ω => F ω c = z), ν ω) ≤ α*(∑ ω ∈ T, ν ω))
    (hrecord : ∀ ω ∈ T, (∑ j, label (ω j)) = W)
    (D : Submodule (ZMod 2) E) (S : Finset E) (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ ω ∈ T, ∀ c : Fin m → ZMod 2, c ≠ 0 → (F ω c).1 ∉ (D:Set E).toFinset+S+S) :
    let L := fun ω => (LinearMap.fst (ZMod 2) E (ZMod 2)).comp (F ω)
    let H := K.map ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp g)
    (fun _ : Fin m => (1:ZMod 2)) ∈ K ∧ (∀ ω ∈ T, K.map (L ω) = H) ∧
      IsProtected (D ⊔ H) S ∧ Disjoint D H ∧
      Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) K ∧
      Module.finrank (ZMod 2) (D ⊔ H : Submodule (ZMod 2) E) =
        Module.finrank (ZMod 2) D+Module.finrank (ZMod 2) K ∧
      ∀ ω ∈ T, ∀ c ∈ K, L ω c ∈ D ⊔ H := by
  sorry


theorem exists_uniform_frozen_weight_slicing :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell : ℕ,
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) →
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) → (ell : ℝ) ≤ r →
      ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
      (Module.finrank (ZMod 2) K : ℝ) ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      (fun _ : Fin m => (1:ZMod 2)) ∈ K →
      ∃ S : Finset (Fin m),
        (S.card : ℝ) ≤ A*((Module.finrank (ZMod 2) K : ℝ)+Real.log r)^2 ∧
        (S.card : ℝ) ≤ (m : ℝ)/24 ∧
        ∀ (w : Fin (ell/2) → ℕ) (z : Fin (ell-ell/2) → ℕ)
          (u : Fin (ell/2) → Fin m → ZMod 2) (v : Fin (ell-ell/2) → Fin m → ZMod 2),
          (∀ i, (m : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*m/3) →
          (∀ j, (m : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*m/3) →
          (∀ i, (∑ l, u i l) = (w i : ZMod 2)) →
          (∀ j, (∑ l, v j l) = (z j : ZMod 2)) →
          ∃ x : Fin (ell/2) → Fin m → ZMod 2,
          ∃ y : Fin (ell-ell/2) → Fin m → ZMod 2,
            (∀ i l, l ∈ S → x i l = u i l) ∧ (∀ j l, l ∈ S → y j l = v j l) ∧
            (∀ i, (Finset.univ.filter (fun l => x i l = 1)).card = w i) ∧
            (∀ j, (Finset.univ.filter (fun l => y j l = 1)).card = z j) ∧
            (∀ i a, a ∈ K → (∑ l, a l*x i l) = ∑ l, a l*u i l) ∧
            (∀ j a, a ∈ K → (∑ l, a l*y j l) = ∑ l, a l*v j l) ∧
            (∑ i, x i)+(∑ j, y j) = (∑ i, u i)+(∑ j, v j) ∧
            ∀ l : {l : Fin m // l ∉ S},
              |((∑ i, if x i l.val = 1 then (1:ℝ) else 0)+
                  (∑ j, if y j l.val = 1 then (1:ℝ) else 0))-
                ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S})+
                  (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S}))| <
                9*Real.sqrt ((ell : ℝ)*Real.log r) := by
  sorry


theorem eventually_uniform_registered_dimension (C b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ z s : ℝ,
      Real.exp ((1-b)*Real.log r) ≤ z → s ≤ C*(r*Real.log r/z) →
      s ≤ Real.exp ((1/100 : ℝ)*Real.log r) := by
  sorry


theorem exists_uniform_source_slicing_parameters (C κ : ℝ) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell s : ℕ,
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) →
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) → (ell : ℝ) ≤ r →
      (s : ℝ) ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      let D := ⌈3*(K+2)*((s : ℝ)+Real.log r)⌉₊
      let R := D/3
      2 ≤ m ∧ 0 < D ∧ (D : ℝ) ≤ 4*(K+2)*((s : ℝ)+Real.log r) ∧
      (D : ℝ) ≤ (m : ℝ)/24 ∧ (s : ℝ)*D ≤ (m : ℝ)/24 ∧ 2*R < D+1 ∧
      (∀ J : ℕ, (J : ℝ) ≤ (s : ℝ)*D → J ≤ m ∧ 2*R < m-J) ∧
      (∀ n s' : ℕ, n ≤ m → s' ≤ s →
        (2:ℝ)^s'*C*Real.sqrt n*Real.exp (-κ*R) ≤ 1/8 ∧
        (2:ℝ)^s'*C*Real.sqrt n*Real.exp (-κ*D) ≤ Real.exp (-40*Real.log r)) ∧
      0 < ell/2 ∧ 0 < ell-ell/2 ∧
      (∀ n : ℕ, n ≤ m →
        (2:ℝ)^n*(13/16:ℝ)^(ell/2) ≤ Real.exp (-40*Real.log r) ∧
        (2:ℝ)^n*(13/16:ℝ)^(ell-ell/2) ≤ Real.exp (-40*Real.log r)) ∧
      (ell : ℝ)*Real.exp (-40*Real.log r) ≤ 1 ∧
      (∀ n : ℕ, n ≤ m →
        (1+4*Real.exp (-40*Real.log r))*
          ((n : ℝ)*(2*Real.exp (-(4*Real.sqrt ((ell/2 : ℕ)*Real.log r))^2/(4*(ell/2 : ℕ))))+
          (n : ℝ)*(2*Real.exp (-(4*Real.sqrt ((ell-ell/2 : ℕ)*Real.log r))^2/(4*(ell-ell/2 : ℕ))))) < 1) := by
  sorry

theorem finite_terminal_incidence_weight_table_replacement (m q₀ : ℕ) {Ω I V Q R : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)] [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B ε δ M Z : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, π w ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (A : (Fin m → Ω) → D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ ω, 0 < ν ω → ∀ w x, e (π w) (A ω x) = F ω w x.val)
    (G : (∀ i, X i) → (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (offset : (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ ω, 0 < ν ω →
      ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v),
      ∀ i, (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hrowSmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hrowSmall₂ : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (hbudget₂ : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R × R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (θ : ℝ) (hθ : 128 ≤ θ) (hεbound : ε ≤ Real.exp (-θ/8)) (hθz : θ ≤ 4*c*z)
    (k : ℕ)
    (P : ((I → Fin (m+1)) × (I → Fin k → ZMod 2)) →
      Finset (sumZeroRowSpace (I := I) (E := R)))
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*k : ℕ):ℝ)*Real.log 2 ≤ θ/32) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ∃ b, (P b).Nonempty ∧ ¬∃ ω, 0 < ν ω ∧ G x ω ∈ P b)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      Real.exp (-θ/32) := by
  sorry


theorem protected_double_sumset_exponential_card_bound {E : Type*}
    [Fintype E] [DecidableEq E] [AddCommGroup E] [Module (ZMod 2) E]
    (D : Submodule (ZMod 2) E) (S : Finset E) (n κ z : ℝ)
    (hdim : (Module.finrank (ZMod 2) D : ℝ) ≤ n)
    (hS : (S.card : ℝ) ≤ Real.exp (κ*z)) :
    (((D:Set E).toFinset+S+S).card : ℝ) ≤ Real.exp (n*Real.log 2+2*κ*z) := by
  sorry


theorem exists_reference_generic_terminal_packet_family (m H r : ℕ) {Ω E V : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → (E × ZMod 2))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (D₀ : Submodule (ZMod 2) E) (S : Finset E) (C z n κ : ℝ)
    (hC : 0 ≤ C) (hr : 2 ≤ r) (hz : 0 < z)
    (hDdim : (Module.finrank (ZMod 2) D₀:ℝ) ≤ n)
    (hSpectrum : (S.card:ℝ) ≤ Real.exp (κ*z))
    (hentropy : (m:ℝ)*Real.log 2+n*Real.log 2+2*κ*z ≤ z/4)
    (hH : H ≤ 2*r) (hm : m ≤ r)
    (hdim : (Module.finrank (ZMod 2) V:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ))
    (hscale : 10*Real.log (r:ℝ) ≤ (1/2:ℝ)*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if (f j x).1 = a then μ j x else 0) ≤ Real.exp (-(1/2:ℝ)*z))
    (adj : Fin H → Ω → Prop) (label : Ω → V)
    (parity : (Fin m → Ω) → Fin m → ZMod 2)
    (ν : (Fin m → Ω) → ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hν : ∀ ω, ν ω ≤ Λ*(∏ j, μ j (ω j))) :
    letI : DecidableEq (E × ZMod 2) := Classical.decEq _
    let A := Finset.univ.filter (fun ω : Fin m → Ω => ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∑ j, c j • (f j (ω j)).1) ∉ (D₀:Set E).toFinset+S+S)
    let Rec := (Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)
    let C₀ := 2*(C+5)
    ∃ rec : (Fin m → Ω) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin m => adj i (y' j))).card) ∧
        (∀ j : Fin m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))) × Finset (Fin m → Ω))),
      (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ Λ*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r)) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*r*Real.log r/((1/2:ℝ)*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-(1/2:ℝ)*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  sorry


theorem source_group_concentration_budget {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty J]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Z : J → Ω → ℝ) (m B : J → ℝ)
    (r ell h L σ : ℝ) (hr : 1 ≤ r) (hell : 1 ≤ ell) (hellr : ell ≤ r)
    (hh : 0 ≤ h) (hhr : h ≤ 2*r) (hL : 0 < L) (hσ : 0 ≤ σ) (hσr : σ ≤ 1/r^4)
    (hmean : ∀ j, |m j| ≤ B j)
    (hV : ∀ j, (∑ x, μ x*(Z j x-m j)^2) ≤ 2*ell*h+(ell*h)^2*σ) :
    (∑ x, if ∃ j, B j+4*Real.sqrt (r*ell*(Fintype.card J:ℝ)*L) ≤ |Z j x|
      then μ x else 0) ≤ 1/(2*L) := by
  sorry


theorem source_group_deviation_scale_bound (r ell g L : ℝ)
    (hr : 0 ≤ r) (hell : 0 ≤ ell) (hg : 0 ≤ g) (hL : 0 ≤ L) (hpositions : ell*g ≤ 2*r) :
    4*Real.sqrt (r*ell*g*L) ≤ 6*r*Real.sqrt L := by
  sorry


theorem binary_incidence_domain_frequency_card_bound {I R U : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [AddCommGroup U] [Module (ZMod 2) U] [Module.Finite (ZMod 2) U]
    [Fintype (sumZeroRowSpace (I := I) (E := R))] [Fintype (Module.Dual (ZMod 2) U)]
    (m : ℕ) (d : ℝ) (hR : Module.finrank (ZMod 2) R ≤ 2*m)
    (hU : (Module.finrank (ZMod 2) U : ℝ) ≤ d) :
    (Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)*
      Fintype.card (Module.Dual (ZMod 2) U) ≤
        Real.exp ((2*(m : ℝ)*((Fintype.card I : ℝ)-1)+d)*Real.log 2) := by
  sorry


theorem source_actual_incidence_fourier_budget {I R U : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [AddCommGroup U] [Module (ZMod 2) U] [Module.Finite (ZMod 2) U]
    [Fintype (sumZeroRowSpace (I := I) (E := R))] [Fintype (Module.Dual (ZMod 2) U)]
    (m : ℕ) (d θ M Z : ℝ) (hθ : 128 ≤ θ) (hM : 0 ≤ M) (hZ : 1/2 ≤ Z)
    (hell : 4 ≤ Fintype.card I) (hR : Module.finrank (ZMod 2) R ≤ 2*m)
    (hU : (Module.finrank (ZMod 2) U : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32)
    (hmoment : M ≤ Real.exp (θ/16)) :
    (Fintype.card I : ℝ)*((2:ℝ)^Module.finrank (ZMod 2) R*Real.exp (-(1/2:ℝ)*θ)) ≤ 1/2 ∧
    2*(M/Z)*Fintype.card I*(2:ℝ)^Module.finrank (ZMod 2) R*Real.exp (-(1/2:ℝ)*θ)+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) U):ℝ)*
          Real.exp (-(1/2:ℝ)*θ)^(Fintype.card I-Fintype.card I/2)/Z) ≤ Real.exp (-(1/8:ℝ)*θ) := by
  sorry


theorem source_terminal_weight_table_replacement (m q₀ : ℕ) {Ω I V Q R : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)] [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B M Z θ : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, π w ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (A : (Fin m → Ω) → D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ ω, 0 < ν ω → ∀ w x, e (π w) (A ω x) = F ω w x.val)
    (G : (∀ i, X i) → (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (offset : (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ ω, 0 < ν ω →
      ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v),
      ∀ i, (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i)
    (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ (Real.exp (-(1/2:ℝ)*θ)))
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (d : ℝ) (hθ : 128 ≤ θ) (hZ : 1/2 ≤ Z)
    (hell : 4 ≤ Fintype.card I) (hdimR : Module.finrank (ZMod 2) R ≤ m)
    (hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32) (hMθ : M ≤ Real.exp (θ/16)) (hθz : θ ≤ 4*c*z)
    (k : ℕ)
    (P : ((I → Fin (m+1)) × (I → Fin k → ZMod 2)) →
      Finset (sumZeroRowSpace (I := I) (E := R)))
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*k : ℕ):ℝ)*Real.log 2 ≤ θ/32) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ∃ b, (P b).Nonempty ∧ ¬∃ ω, 0 < ν ω ∧ G x ω ∈ P b)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      Real.exp (-θ/32) := by
  sorry


theorem exists_terminal_physical_incidence_chart {C I J V : Type*}
    [DecidableEq C] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (T : Finset C) (ν : C → ℝ) (hν : ∀ ω, 0 < ν ω → ω ∈ T)
    (f : C → J → Module.Dual (ZMod 2) V)
    (F : C → (J → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω a, F ω a = ∑ j, a j • f ω j)
    (hregistered : ∀ ω ∈ T, ∀ a ∈ K, (∑ j, a j • f ω j) ∈ D)
    {X : I → Type*} (rowLabel : ∀ i, X i → D.dualCoannihilator)
    (v : D.dualCoannihilator) (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (M : (∀ i, X i) → C → I → J → ZMod 2) (c : C → I → J → ZMod 2)
    (hphysical : ∀ x ω i j, M x ω i j = f ω j (rowLabel i (x i)).val+c ω i j)
    (ref : I → J → ZMod 2)
    (hcommon : ∀ x, (∑ i, rowLabel i (x i)) = v → ∀ ω ∈ T,
      (∑ i, M x ω i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*M x ω i j) = ∑ j, a j*ref i j) :
    let R := (K.map e.toLinearMap).dualCoannihilator
    ∃ chart : {N : I → J → ZMod 2 // (∑ i, N i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j} ≃ sumZeroRowSpace (I := I) (E := R),
    ∃ q : ((J → ZMod 2) ⧸ K) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R,
    ∃ A : C → D.dualCoannihilator →ₗ[ZMod 2] R,
    ∃ G : (∀ i, X i) → C → sumZeroRowSpace (I := I) (E := R),
    ∃ offset : C → sumZeroRowSpace (I := I) (E := R),
      (∀ N i j, ((chart N).val i).val j = N.val i j-ref i j) ∧
      (∀ a x, q (K.mkQ a) x = e a x.val) ∧
      (∀ ω, 0 < ν ω → ∀ x j, (A ω x).val j = f ω j x.val) ∧
      (∀ ω, 0 < ν ω → ∀ a x, q (K.mkQ a) (A ω x) = F ω a x.val) ∧
      (∀ ω, 0 < ν ω → ∀ x, (∑ i, rowLabel i (x i)) = v → ∀ i,
        (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i) ∧
      ∀ ω, 0 < ν ω → ∀ x, (∑ i, rowLabel i (x i)) = v →
        (chart.symm (G x ω)).val = M x ω := by
  sorry


theorem eventually_uniform_source_exceptional_parameters (c₀ C A κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/16) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hκ : κ ≤ 1/1000000) :
    ∀ᶠ r : ℝ in atTop, ∀ (F a z n s H B : ℝ) (m ell : ℕ),
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → a ≤ 1 → a*r ≤ z →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      0 ≤ n → n ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      0 ≤ s → s ≤ Real.exp ((1/100:ℝ)*Real.log r) →
      (m:ℝ) ≤ Real.exp ((51/100:ℝ)*Real.log r) →
      (ell:ℝ) ≤ a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 →
      0 ≤ H → H ≤ A*r*Real.log r → B ≤ (n+s)*Real.log 2+2*κ*z →
      let t := ((ell-1:ℕ):ℝ)*Real.log 2
      let q := ⌈4*H/((1/4:ℝ)*z)⌉₊+1
      (c₀/F)*z*Real.exp (-C*F^2) ≤ z/16 ∧
      (m:ℝ)*Real.log 2+B ≤ (1/2:ℝ)*z/2 ∧
      ((m+m:ℕ):ℝ)*Real.log 2+B+Real.log 2 ≤ ((1/16:ℝ)-1/64)*z ∧
      ((m+m:ℕ):ℝ)*Real.log 2+B ≤ ((1/2:ℝ)-1/4)*z ∧
      0 ≤ t ∧ 1 ≤ (1/4:ℝ)*z-t ∧ 8 ≤ (1/64:ℝ)*z ∧
      t*(q:ℝ) ≤ (1/64:ℝ)*z/4 ∧
      2*H-((1/4:ℝ)*z-t)*((q+1:ℕ):ℝ) ≤ -(1/64:ℝ)*z := by
  sorry


theorem exists_uniform_frozen_affine_events :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell : ℕ,
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) →
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) → (ell : ℝ) ≤ r →
      ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
      (Module.finrank (ZMod 2) K : ℝ) ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      (fun _ : Fin m => (1:ZMod 2)) ∈ K →
      ∃ S : Finset (Fin m),
        (S.card : ℝ) ≤ A*((Module.finrank (ZMod 2) K : ℝ)+Real.log r)^2 ∧
        (S.card : ℝ) ≤ (m : ℝ)/24 ∧
        ∀ (ref : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2)
          (w : Fin (ell/2) → ℕ) (z : Fin (ell-ell/2) → ℕ)
          (u : Fin (ell/2) → Fin m → ZMod 2) (v : Fin (ell-ell/2) → Fin m → ZMod 2),
          (∀ i, (m : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*m/3) →
          (∀ j, (m : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*m/3) →
          (∀ i, (∑ l, u i l) = (w i : ZMod 2)) →
          (∀ j, (∑ l, v j l) = (z j : ZMod 2)) →
          (∑ i, u i)+(∑ j, v j) = (∑ i, ref i) →
          (∀ i a, a ∈ K → (∑ l, a l*u i l) = ∑ l, a l*ref (Sum.inl i) l) →
          (∀ j a, a ∈ K → (∑ l, a l*v j l) = ∑ l, a l*ref (Sum.inr j) l) →
          (Finset.univ.filter (fun M : {M : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2 //
            (∑ i, M i) = ∑ i, ref i ∧
            ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} =>
            (∀ i l, l ∈ S → M.val (Sum.inl i) l = u i l) ∧
            (∀ j l, l ∈ S → M.val (Sum.inr j) l = v j l) ∧
            (∀ i, (Finset.univ.filter (fun l => M.val (Sum.inl i) l = 1)).card = w i) ∧
            (∀ j, (Finset.univ.filter (fun l => M.val (Sum.inr j) l = 1)).card = z j) ∧
            ∀ l : {l : Fin m // l ∉ S},
              |((∑ i, if M.val (Sum.inl i) l.val = 1 then (1:ℝ) else 0)+
                  (∑ j, if M.val (Sum.inr j) l.val = 1 then (1:ℝ) else 0))-
                ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S})+
                  (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S}))| <
                9*Real.sqrt ((ell : ℝ)*Real.log r))).Nonempty := by
  sorry


theorem eventually_source_frozen_table_entropy (c C A B : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell m s J : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → a ≤ 1 → 0 < z → a*r ≤ z →
      0 ≤ ell → ell ≤ a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 →
      0 ≤ m → m ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      0 ≤ s → s ≤ B*(r*Real.log r/z) → 0 ≤ J → J ≤ A*(s+Real.log r)^2 →
      ell*Real.log (m+1)+ell*J*Real.log 2 ≤ ((c/F)*z*Real.exp (-C*F^2))/32 := by
  sorry


theorem eventually_uniform_trace_cell_atom_budget (a₀ : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ (X T P r : ℝ) (n : ℕ),
      Real.exp ((9/10:ℝ)*z) ≤ X → 0 < P → P ≤ z^a₀ →
      0 ≤ r → r ≤ z^2 → 0 ≤ T → X ≤ 4*P*(2:ℝ)^n*T →
      (n : ℝ) ≤ Real.exp ((9/10:ℝ)*Real.log z) →
      2*r/T ≤ Real.exp (-(1/2:ℝ)*z) := by
  sorry


theorem physical_trace_cell_atom_bound {Ω E : Type*}
    [Fintype Ω] [DecidableEq Ω] [DecidableEq E]
    (X T : Finset Ω) (hTX : T ⊆ X) (f : Ω → E) (r : ℕ) (z : ℝ)
    (hcount : ∀ e, (X.filter (fun x => f x=e)).card ≤ 2*r)
    (hbudget : 2*(r:ℝ)/(T.card:ℝ) ≤ Real.exp (-(1/2:ℝ)*z)) (e : E) :
    (∑ x : Ω, if f x=e then (if x ∈ T then 1/(T.card:ℝ) else 0) else 0) ≤
      Real.exp (-(1/2:ℝ)*z) := by
  sorry

theorem constant_class_counting_row_failure_bound {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (S : Finset Ω) (T : Finset X)
    (E bad : Ω → X → Prop) (rowBad : X → Prop) (ε : ℝ)
    (hE : ∀ ω ∈ S, ∀ x, E ω x ↔ x ∈ T)
    (hbad : ∀ ω ∈ S, 0 < μ ω → ∀ x ∈ T, bad ω x → rowBad x)
    (hrows : ((T.filter rowBad).card:ℝ) ≤ ε*(T.card:ℝ)) :
    (∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 ∧ bad p.1 p.2 then μ p.1 else 0) ≤
      ε*(∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 then μ p.1 else 0) := by
  sorry


theorem sum_record_trace_row_failure_bound {Ω X V : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X] [AddCommGroup V]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (S : Finset Ω)
    (f : Ω → V) (g : X → V) (W v : V) (P rowBad : X → Prop) (bad : Ω → X → Prop)
    (hrecord : ∀ ω ∈ S, f ω=W) (ε : ℝ)
    (hbad : ∀ ω ∈ S, 0 < μ ω → ∀ x ∈ Finset.univ.filter (fun x => g x=v-W ∧ P x),
      bad ω x → rowBad x)
    (hrows : (((Finset.univ.filter (fun x => g x=v-W ∧ P x)).filter rowBad).card:ℝ) ≤
      ε*((Finset.univ.filter (fun x => g x=v-W ∧ P x)).card:ℝ)) :
    (∑ p : Ω × X, if p.1 ∈ S ∧ f p.1+g p.2=v ∧ P p.2 ∧ bad p.1 p.2 then μ p.1 else 0) ≤
      ε*(∑ p : Ω × X, if p.1 ∈ S ∧ f p.1+g p.2=v ∧ P p.2 then μ p.1 else 0) := by
  sorry


theorem physical_terminal_weight_table_replacement (m q₀ : ℕ) {Ω I V : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B M Z θ : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, w ∉ K → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (ref : I → Fin m → ZMod 2)
    (Mat : (∀ i, X i) → (Fin m → Ω) → I → Fin m → ZMod 2)
    (const : (Fin m → Ω) → I → Fin m → ZMod 2)
    (hphysical : ∀ x ω i j, Mat x ω i j = f j (ω j) (rowLabel i (x i)).val+const ω i j)
    (hcommon : ∀ x, (∑ i, rowLabel i (x i)) = v → ∀ ω ∈ T,
      (∑ i, Mat x ω i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*Mat x ω i j) = ∑ j, a j*ref i j)
    (hregistered : ∀ ω ∈ T, ∀ a ∈ K, (∑ j, a j • f j (ω j)) ∈ D)
    (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ (Real.exp (-(1/2:ℝ)*θ)))
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (d : ℝ) (hθ : 128 ≤ θ) (hZ : 1/2 ≤ Z)
    (hell : 4 ≤ Fintype.card I)
    (hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32) (hMθ : M ≤ Real.exp (θ/16)) (hθz : θ ≤ 4*c*z)
    (k : ℕ)
    (P : ((I → Fin (m+1)) × (I → Fin k → ZMod 2)) →
      Finset {N : I → Fin m → ZMod 2 // (∑ i, N i) = ∑ i, ref i ∧
        ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j})
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*k : ℕ):ℝ)*Real.log 2 ≤ θ/32) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ∃ b, (P b).Nonempty ∧ ¬∃ ω, 0 < ν ω ∧ ∃ N ∈ P b, N.val = Mat x ω)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      Real.exp (-θ/32) := by
  sorry


theorem source_degree_tail_budget (r δ η : ℝ) (N : ℕ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hN : 0 < N) (hNr : (N:ℝ) ≤ 3*r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ Real.exp (-20*Real.log r))
    (hη : η ≤ Real.exp (-20*Real.log r)) :
    16*Real.sqrt (r*Real.log r)+(N:ℝ)*δ ≤ 17*Real.sqrt (r*Real.log r) ∧
      2*(η+2*Real.exp (-(16*Real.sqrt (r*Real.log r))^2/(4*(N:ℝ)))) ≤
        6*Real.exp (-20*Real.log r) ∧
      17*Real.sqrt (r*Real.log r)+3 ≤ 20*Real.sqrt (r*Real.log r) := by
  sorry


theorem source_full_group_concentration_budget {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty J]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Z : J → Ω → ℝ) (m B : J → ℝ)
    (r ell h L σ : ℝ) (hr : 3 ≤ r) (hell : 1 ≤ ell) (hellr : ell ≤ r)
    (hh : 0 ≤ h) (hhr : h ≤ 3*r) (hL : 0 < L) (hσ : 0 ≤ σ) (hσr : σ ≤ 1/r^6)
    (hpositions : ell*(Fintype.card J:ℝ) ≤ 2*r)
    (hmean : ∀ j, |m j| ≤ B j)
    (hV : ∀ j, (∑ x, μ x*(Z j x-m j)^2) ≤ 2*ell*h+(ell*h)^2*σ) :
    (∑ x, if ∃ j, B j+9*r*Real.sqrt L ≤ |Z j x| then μ x else 0) ≤ 1/(2*L) := by
  sorry


theorem eventually_source_exponential_error_bound (p c B : ℝ)
    (hp : 0 < p) (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ r : ℝ in atTop, ∀ x : ℝ,
      Real.exp (p*Real.log r) ≤ x → Real.exp (-c*x) ≤ Real.exp (-B*Real.log r) := by
  sorry


theorem eventually_source_reference_failure_budget :
    ∀ᶠ r : ℝ in atTop, ∀ g θ z : ℝ, 0 ≤ g → g ≤ r →
      Real.exp ((94/100:ℝ)*Real.log r) ≤ θ →
      Real.exp ((94/100:ℝ)*Real.log r) ≤ z →
      g*(2*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r))+Real.exp (-θ/32))+
        32*r^2*Real.exp (-10*Real.log r)+1/(2*Real.log r) < 1/4 := by
  sorry


theorem exists_uniform_frozen_matrix_event_family :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell : ℕ,
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) →
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) → (ell : ℝ) ≤ r →
      ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
      (Module.finrank (ZMod 2) K : ℝ) ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      (fun _ : Fin m => (1:ZMod 2)) ∈ K →
      ∃ S : Finset (Fin m),
        (S.card : ℝ) ≤ A*((Module.finrank (ZMod 2) K : ℝ)+Real.log r)^2 ∧
        (S.card : ℝ) ≤ (m : ℝ)/24 ∧
        ∀ ref : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2,
        ∃ P : (((Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin (m+1)) ×
          ((Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin S.card → ZMod 2)) →
          Finset {N : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2 //
            (∑ i, N i) = ∑ i, ref i ∧
            ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j},
          ∀ B : {N : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2 //
            (∑ i, N i) = ∑ i, ref i ∧
            ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j},
          ∀ w : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin (m+1),
            (∀ i, (m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*m/3) →
            (∀ i, (∑ l, B.val i l) = ((w i:ℕ):ZMod 2)) →
            ∃ β : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin S.card → ZMod 2,
              (P (w,β)).Nonempty ∧ ∀ N ∈ P (w,β),
                (∀ i l, l ∈ S → N.val i l = B.val i l) ∧
                (∀ i, (Finset.univ.filter (fun l => N.val i l=1)).card = (w i:ℕ)) ∧
                ∀ l : {l : Fin m // l ∉ S},
                  |(∑ i, if N.val i l.val=1 then (1:ℝ) else 0)-
                    (∑ i, (((w i:ℕ)-(S.filter (fun a => B.val i a=1)).card:ℕ):ℝ)/
                      Fintype.card {l : Fin m // l ∉ S})| < 9*Real.sqrt ((ell:ℝ)*Real.log r) := by
  sorry


theorem exists_uniform_physical_packet_replacement :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell q₀ : ℕ,
      let I := Fin (ell/2) ⊕ Fin (ell-ell/2)
      ∀ {Ω V : Type*}
    [Fintype Ω] 
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (hmlo : Real.exp ((49/100:ℝ)*Real.log r) ≤ (m:ℝ))
    (hmhi : (m:ℝ) ≤ Real.exp ((51/100:ℝ)*Real.log r))
    (helllo : Real.exp ((97/100:ℝ)*Real.log r) ≤ (ell:ℝ)) (hellr : (ell:ℝ) ≤ r)
    (hdimK : (Module.finrank (ZMod 2) K:ℝ) ≤ Real.exp ((1/100:ℝ)*Real.log r))
    (hones : (fun _ : Fin m => (1:ZMod 2)) ∈ K)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B M Z θ : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, w ∉ K → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (ref : I → Fin m → ZMod 2)
    (Mat : (∀ i, X i) → (Fin m → Ω) → I → Fin m → ZMod 2)
    (const : (Fin m → Ω) → I → Fin m → ZMod 2)
    (hphysical : ∀ x ω i j, Mat x ω i j = f j (ω j) (rowLabel i (x i)).val+const ω i j)
    (hcommon : ∀ x, (∑ i, rowLabel i (x i)) = v → ∀ ω ∈ T,
      (∑ i, Mat x ω i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*Mat x ω i j) = ∑ j, a j*ref i j)
    (hregistered : ∀ ω ∈ T, ∀ a ∈ K, (∑ j, a j • f j (ω j)) ∈ D)
    (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ (Real.exp (-(1/2:ℝ)*θ)))
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (d : ℝ) (hθ : 128 ≤ θ) (hZ : 1/2 ≤ Z)
    (hell : 4 ≤ Fintype.card I)
    (hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32) (hMθ : M ≤ Real.exp (θ/16)) (hθz : θ ≤ 4*c*z)
    (hentropy : (Fintype.card I:ℝ)*Real.log (m+1:ℕ)+
      (Fintype.card I:ℝ)*(A*((Module.finrank (ZMod 2) K:ℝ)+Real.log r)^2)*Real.log 2 ≤ θ/32),
    ∃ J : Finset (Fin m),
      (J.card:ℝ) ≤ A*((Module.finrank (ZMod 2) K:ℝ)+Real.log r)^2 ∧
      (J.card:ℝ) ≤ (m:ℝ)/24 ∧
      ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
        ∃ ω₀, 0 < ν ω₀ ∧ ∃ w : I → Fin (m+1),
          (∀ i, (m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*m/3) ∧
          (∀ i, (∑ j, Mat x ω₀ i j) = ((w i:ℕ):ZMod 2)) ∧
          ¬∃ ω, 0 < ν ω ∧ (∀ i j, j ∈ J → Mat x ω i j = Mat x ω₀ i j) ∧
            (∀ i, (Finset.univ.filter (fun j => Mat x ω i j=1)).card = (w i:ℕ)) ∧
            ∀ j : {j : Fin m // j ∉ J},
              |(∑ i, if Mat x ω i j.val=1 then (1:ℝ) else 0)-
                (∑ i, (((w i:ℕ)-(J.filter (fun k => Mat x ω₀ i k=1)).card:ℕ):ℝ)/
                  Fintype.card {j : Fin m // j ∉ J})| < 9*Real.sqrt ((ell:ℝ)*Real.log r))).card:ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i)=v)).card ≤ Real.exp (-θ/32) := by
  sorry

theorem exists_calibrated_completed_full_reserve {K : Type*} [Fintype K] [DecidableEq K]
    (t h k m M : ℕ) (ht : Even t) (htpos : 0 < t) (hh : 16 ≤ h)
    (hth : (t:ℝ) ≤ (h:ℝ)/4)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ)
    (p q : (Fin k ⊕ Fin m) → ℕ) (hp : ∀ j, (p j:ℝ) ≤ (t:ℝ)/8) (hq : ∀ j, (q j:ℝ) ≤ (t:ℝ)/8)
    (hside : ∀ j, Nonempty (Fin (p j) ⊕ Fin (q j)))
    (hsmall : ((2*(∑ j, cap j):ℕ):ℝ)+((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ (h:ℝ)/1000)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t))
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (hpairs : k+m ≤ M) (hcapacity : t*M ≤ 2*(m*2^k))
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2:ℤ)^(j:ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2:ℤ)^k)
    (hbal : ∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1)
    (htransfer : ∀ w : Fin t → ℤ, (∑ i, w i) = 0 →
      (∀ i, |(w i:ℝ)| ≤ 3*(M:ℝ)) →
      ∃ a : K → ℤ, (∀ j, |a j| ≤ (cap j:ℤ)) ∧ ∀ i, w i = ∑ j, a j*v j i)
 :
    ∃ p₀ d : ℕ,
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
      (
      Even (h+t+2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀) ∧ Even d ∧ t ≤ d ∧ d ≤ h ∧
      (p₀:ℝ) ≤ 4*((2*(∑ k, cap k):ℕ):ℝ)^2/h+16*((∑ j, 2*(p j+q j):ℕ):ℝ)+1 ∧
      (∀ u b, (RT u b).card = d-t/2) ∧
      (∀ u a, (RP u (Sum.inl a)).card = d-q u.1) ∧
      (∀ u a, (RP u (Sum.inr a)).card = d-p u.1) ∧
      (∀ a, (RF a).card = d-t) ∧
      |(d:ℝ)-(((h:ℝ)+t-1)/2+((2*(∑ k, cap k):ℕ):ℝ)/2+
        (∑ j, 2*(p j:ℝ)*q j)/t+p₀)| ≤ 1 ∧
      ∀ o : Fin h,
        |(((h:ℝ)+t-1)/2+
          (∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-(d:ℝ)| ≤ 3
      ) ∧
    let T := (Σ j, Fin (cap j))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
  letI : DecidableEq Q := Classical.decEq _
    let P := (CT ⊕ CP) ⊕ Fin p₀
    letI : DecidableEq Q := Classical.decEq _
    ∃ H : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
    ∃ (sT₀ : T → Bool → Bool) (sP₀ : (Fin k ⊕ Fin m) → Bool → Bool),
      let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
      let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
      let f₀ : P → Q := Sum.map (Sum.map fT₀ fP₀) id
      (∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : (Fin t ⊕ Fin h) → (Fin t ⊕ Fin h) ⊕ Q)) ∪
        (Finset.univ.image f₀).image Sum.inr), H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ x y, ¬H.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ j, cap j)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ j, cap j)+(∑ j, 4*(p j+q j))+p₀ ∧
      Function.Injective f₀ ∧
      (∀ c : P, (H.comap (Sum.map id f₀)).degree (Sum.inr c) = d) ∧
      (∀ o : Fin h, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o)):ℤ) =
        (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
        (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
        ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
      (∀ i : Fin t, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ) =
        Fintype.card T+(∑ j, ℓ j i)+p₀) ∧
      ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
        ∃ (sT : T → Bool → Bool) (sP : (Fin k ⊕ Fin m) → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (H.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, (H.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) =
            (H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o))) ∧
          ∀ i : Fin t, ((H.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)):ℤ) =
            ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ)+u i := by
  sorry


theorem completed_reserve_reference_configuration {I J Q E : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Fintype Q]
    [AddCommGroup E] [Module (ZMod 2) E]
    (H : SimpleGraph ((I ⊕ J) ⊕ Q)) (B : LinearMap.BilinForm (ZMod 2) E)
    (U : Submodule (ZMod 2) E) (a : E) (f : Q → E) (base : I ⊕ J → E) (R : Finset Q)
    (L : Q → Module.Dual (ZMod 2) U) (hL : ∀ q y, L q y=B (f q) y.val)
    (hparity : Even (Fintype.card (I ⊕ J)+R.card))
    (hbase : ∀ i, base i-a ∈ U) (hf : ∀ q ∈ R, f q-a ∈ U)
    (hrows : ∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : (I ⊕ J) → (I ⊕ J) ⊕ Q)) ∪ R.image Sum.inr),
      H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0)
    (hmain : ∀ q i, B (f q) (base i)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl i))
    (hreserve : ∀ q r, B (f q) (f r)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) :
    let W := (Submodule.span (ZMod 2) (Set.range L)).dualCoannihilator
    ∀ [Fintype (Module.Dual (ZMod 2) W)] {X : I ⊕ J → Type*}
      [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      (raw : ∀ i, X i → E) (row : ∀ i, X i → W)
      (hrow : ∀ i x, ((row i x).val:U).val=raw i x-base i) (E₀ g ε : ℝ),
      (∀ i : I, ∑ φ : Module.Dual (ZMod 2) W,
        |(∑ x : X (.inl i), binarySign (φ (row (.inl i) x))) / Fintype.card (X (.inl i))|^
          Fintype.card I ≤ Real.exp E₀) →
      (∀ i : J, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
        |(∑ x : X (.inr i), binarySign (φ (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g)) →
      Real.exp (E₀-g*Fintype.card J) ≤ ε → ε < 1 →
      (Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+(∑ q ∈ R, f q)=0)).Nonempty ∧
        (1-ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) ≤
          ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+(∑ q ∈ R, f q)=0)).card:ℝ)/
            Fintype.card (∀ i, X i) ∧
        ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+(∑ q ∈ R, f q)=0)).card:ℝ)/
            Fintype.card (∀ i, X i) ≤ (1+ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) := by
  sorry


theorem physical_reference_completion_of_moments {I J W E : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (raw : ∀ i, X i → E) (base : I ⊕ J → E) (reserve : E)
    (row : ∀ i, X i → W) (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (w : W) (hw : j w=(∑ i, base i)+reserve)
    (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) W,
      |(∑ x : X (.inl i), binarySign (L (row (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ i : J, ∀ L : Module.Dual (ZMod 2) W, L ≠ 0 →
      |(∑ x : X (.inr i), binarySign (L (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) (hε : ε < 1) :
    (Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+reserve=0)).Nonempty ∧
      (1-ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) ≤
        ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+reserve=0)).card:ℝ)/
          Fintype.card (∀ i, X i) ∧
      ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+reserve=0)).card:ℝ)/
          Fintype.card (∀ i, X i) ≤ (1+ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) := by
  sorry


theorem physical_reference_conditioned_marginal {Ω I J W E : Type*}
    [Fintype Ω] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω=1)
    (raw : ∀ i, X i → E) (base : I ⊕ J → E) (reserve : E)
    (row : ∀ i, X i → W) (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (exposed : Ω → E) (exposedBase : E) (shift : Ω → W)
    (hshift : ∀ ω, j (shift ω)=exposed ω-exposedBase)
    (w : W) (hw : j w=(∑ i, base i)+exposedBase+reserve)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ i : I, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X (.inl i), binarySign (φ (row (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ i : J, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X (.inr i), binarySign (φ (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) :
    let Z := ∑ p : Ω × (∀ i, X i), if (∑ i, raw i (p.2 i))+exposed p.1+reserve=0
      then μ p.1*(1/(Fintype.card (∀ i, X i):ℝ)) else 0
    let marginal := fun ω : Ω =>
      (∑ x : (∀ i, X i), if (∑ i, raw i (x i))+exposed ω+reserve=0
        then μ ω*(1/(Fintype.card (∀ i, X i):ℝ)) else 0)/Z
    0 < Z ∧ (∀ ω, 0 ≤ marginal ω) ∧ (∑ ω, marginal ω)=1 ∧
      ∀ ω, (1-4*ε)*μ ω ≤ marginal ω ∧ marginal ω ≤ (1+4*ε)*μ ω := by
  sorry


theorem uniform_cell_subtype_character_average {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (T : Finset V) (φ : Module.Dual (ZMod 2) E) :
    (∑ x : T, binarySign (φ (f x.val)))/(Fintype.card T:ℝ) = binaryFourier f T φ := by
  sorry


theorem translated_trace_cell_physical_difference {N : ℕ} (G : SimpleGraph (Fin N))
    (X B : Finset (Fin N)) (hBX : B ⊆ X) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))) :
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) U)) (α : Module.Dual (ZMod 2) D)
      (x₀ : Fin N), x₀ ∈ traceCell u B D α →
    ∀ t : Fin N → D.dualCoannihilator,
      (∀ x ∈ traceCell u B D α, (t x).val=u x-u x₀) →
      ∀ x ∈ traceCell u B D α,
        ((t x).val:U).val=vertexLabel G x-vertexLabel G x₀ := by
  sorry


theorem exists_protected_physical_reserve_setup {P Q : Type*} [Fintype Q]
    {N : ℕ} (G : SimpleGraph (Fin N)) (H : SimpleGraph (P ⊕ Q))
    (X : Finset (Fin N)) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N))))
    (banks : P ⊕ Q → Finset (Fin N)) (hsub : ∀ i, banks i ⊆ X) :
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    ∀ S : Finset (Module.Dual (ZMod 2) U),
    (∀ (ρ : Fin (Fintype.card Q) → P ⊕ Q) (A : SimpleGraph (Fin (Fintype.card Q))),
      ∃ v : Fin (Fintype.card Q) → Fin N, Function.Injective v ∧
        (∀ i, v i ∈ banks (ρ i)) ∧
        LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
        IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
        ∀ i j, G.Adj (v i) (v j) ↔ A.Adj i j) →
    (∀ L : Q → Module.Dual (ZMod 2) U, LinearIndependent (ZMod 2) L →
      IsProtected (Submodule.span (ZMod 2) (Set.range L)) S → ∀ p α,
      (traceCell u (banks (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) α).Nonempty) →
    ∃ v : Q → Fin N, Function.Injective v ∧ (∀ q, v q ∈ banks (Sum.inr q)) ∧
      let L := fun q => traceLinearForm G U (v q)
      LinearIndependent (ZMod 2) L ∧ IsProtected (Submodule.span (ZMod 2) (Set.range L)) S ∧
      (∀ q r, G.adjMatrix (ZMod 2) (v q) (v r)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) ∧
      ∃ α : P → Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)),
      ∃ x₀ : P → Fin N,
        (∀ p, x₀ p ∈ traceCell u (banks (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p)) ∧
        (∀ p, x₀ p ∈ banks (Sum.inl p)) ∧
        ∀ p x, x ∈ traceCell u (banks (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p) →
          ∀ q, G.adjMatrix (ZMod 2) (v q) x=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p) := by
  sorry


theorem eventually_source_common_trace_moment_budget (c C b K ε : ℝ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hK : 0 < K) (hε : 0 < ε)
    (hb : 3*b ≤ (c/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell n : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z → 0 ≤ n →
      Real.exp ((97/100:ℝ)*Real.log r) ≤ ell →
      n*F^2 ≤ Real.exp ((86/100:ℝ)*Real.log r) →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10:ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ (c/240000)*Real.log r/(4*F) →
      ∃ k : ℕ, ∃ E : ℝ, 0 ≤ E ∧ (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
        Real.sqrt r+(E+Real.log r)/(c/F) ≤ ε*ell ∧
        ∀ b₀ d : ℝ, b₀ ≤ n+2 → 0 ≤ d → d ≤ z*F →
        ∀ {P Ξ : Type*} [Fintype Ξ] (A : P → Ξ → ℝ),
          (∀ p (j : ℕ), (∑ ξ : Ξ, |A p ξ|^(2*2^j)) ≤
            Real.exp (Real.exp (-(c/F)*j/120000)*d+(b₀+120000)/(c/F))) →
          ∀ p, (∑ ξ : Ξ, |A p ξ|^(2*2^k)) ≤ Real.exp E := by
  sorry


theorem exists_uniform_physical_graph_setup (a₀ : ℕ) (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1 / 10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ z₀ : ℝ, 16 ≤ C₁ ∧ 0 < z₀ ∧
      ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
        z₀ ≤ Real.log N → 1 ≤ F → F ^ 3 ≤ Real.log (Real.log N) →
        (binaryRank G : ℝ) ≤ Real.log N * F → (reg G : ℝ) ≤ (Real.log N) ^ 2 →
        ∀ {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty (P ⊕ Q)],
        (Fintype.card (P ⊕ Q) : ℝ) ≤ (Real.log N) ^ a₀ →
        (Fintype.card Q : ℝ) ≤ Real.exp ((9/10:ℝ)*Real.log (Real.log N)) →
        ∃ (X : Finset (Fin N)) (a : LabelSpace G)
          (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
          X.Nonempty ∧ Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
          (let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
           let u := recenteredLabels (vertexLabel G) X a ha
           let S := binarySpectrum u X
             (Real.exp (-(c₀ / F * Real.log N * Real.exp (-C₁ * F ^ 2))))
           Module.finrank (ZMod 2) U ≤ binaryRank G ∧
           (∀ (Q : AffineSubspace (ZMod 2) U) (j : ℕ),
             j+Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
             ((X.filter (fun v => u v ∈ Q)).card : ℝ)/X.card ≤ Real.exp (-(c₀/F)*j)) ∧
           (∀ L : Module.Dual (ZMod 2) U, L ≠ 0 →
             |binaryFourier u X L| ≤ 2*Real.exp (-(c₀/F))-1) ∧
           (∀ L : Module.Dual (ZMod 2) U,
             (X.filter (fun y => traceLinearForm G U y = L)).card ≤ 2*reg G) ∧
           (S.card : ℝ) ≤ Real.exp (κ*Real.log N) ∧
           ∃ B : (P ⊕ Q) → Finset (Fin N),
             (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
             (∀ v ∈ X, ∃! i : (P ⊕ Q), v ∈ B i) ∧
             (∀ i, (B i).Nonempty ∧
               |((B i).card : ℝ)-X.card/Fintype.card (P ⊕ Q)| ≤
                 (Real.exp (-Real.log N/10)/4)*X.card/Fintype.card (P ⊕ Q) ∧
               (X.card : ℝ) ≤ 2*Fintype.card (P ⊕ Q)*(B i).card ∧
               ∀ L : Module.Dual (ZMod 2) U,
                 |binaryFourier u (B i) L-binaryFourier u X L| ≤ Real.exp (-Real.log N/10)) ∧
             (∀ (n : ℕ), (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log (Real.log N)) →
             ∀ (ρ : Fin n → (P ⊕ Q)) (H : SimpleGraph (Fin n)),
             ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ B (ρ i)) ∧
               LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
               IsProtected (Submodule.span (ZMod 2)
                 (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
               (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j)) ∧
             ∀ H : SimpleGraph (P ⊕ Q),
    ∃ v : Q → Fin N, Function.Injective v ∧ (∀ q, v q ∈ B (Sum.inr q)) ∧
      let L := fun q => traceLinearForm G U (v q)
      LinearIndependent (ZMod 2) L ∧ IsProtected (Submodule.span (ZMod 2) (Set.range L)) S ∧
      (∀ q r, G.adjMatrix (ZMod 2) (v q) (v r)=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inr r)) ∧
      ∃ α : P → Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)),
      ∃ x₀ : P → Fin N,
        (∀ p, x₀ p ∈ traceCell u (B (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p)) ∧
        (∀ p, x₀ p ∈ B (Sum.inl p)) ∧
        ∀ p x, x ∈ traceCell u (B (Sum.inl p)) (Submodule.span (ZMod 2) (Set.range L)) (α p) →
          ∀ q, G.adjMatrix (ZMod 2) (v q) x=H.adjMatrix (ZMod 2) (Sum.inr q) (Sum.inl p)) := by
  sorry

theorem exists_additional_trace_product_equiv {I V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (B : I → Finset V)
    (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : I → Module.Dual (ZMod 2) D) (β : I → Module.Dual (ZMod 2) H) (x₀ : I → V)
    (hD : ∀ i, x₀ i ∈ traceCell f (B i) D (α i))
    (hH : ∀ i, x₀ i ∈ traceCell f (B i) H (β i)) :
    ∃ e : {x : ∀ i, traceCell f (B i) D (α i) //
        ∀ i, restrictedEvaluation H (f (x i).val)=β i} ≃
      (∀ i, traceCell f (B i) (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f (x₀ i)))),
      ∀ x i, (e x i).val=(x.val i).val := by
  sorry


theorem physical_product_equiv_event_card {I V : Type*}
    [Fintype I] [DecidableEq I] (A B : I → Finset V)
    (e : (∀ i, A i) ≃ (∀ i, B i))
    (he : ∀ x i, (e x i).val=(x i).val) (P : (I → V) → Prop) :
    (Finset.univ.filter (fun x : ∀ i, A i => P (fun i => (x i).val))).card=
      (Finset.univ.filter (fun y : ∀ i, B i => P (fun i => (y i).val))).card := by
  sorry


theorem exists_dependent_configuration_split {S P Q E : Type*}
    [Fintype S] [Fintype P] [Fintype Q] [AddCommMonoid E]
    (X : S → Type*) (e : P ⊕ Q ≃ S) (raw : ∀ s, X s → E) :
    ∃ ec : (∀ s, X s) ≃ (∀ p, X (e (.inl p))) × (∀ q, X (e (.inr q))),
      (∀ x p, (ec x).1 p=x (e (.inl p))) ∧
      (∀ x q, (ec x).2 q=x (e (.inr q))) ∧
      ∀ x, (∑ s, raw s (x s))=
        (∑ p, raw (e (.inl p)) ((ec x).1 p))+
        (∑ q, raw (e (.inr q)) ((ec x).2 q)) := by
  sorry


theorem dependent_uniform_product_factorization {I : Type*} [Fintype I]
    [DecidableEq I] (X : I → Type*) [∀ i, Fintype (X i)] :
    (1/(Fintype.card (∀ i, X i):ℝ))=∏ i, (1/(Fintype.card (X i):ℝ)) := by
  sorry


theorem finite_independent_mass_dependent {I : Type*} {Ω : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) :
    (∑ ω : ∀ i, Ω i, ∏ i, μ i (ω i)) = 1 := by
  sorry


theorem finite_independent_centered_exponential_sum_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]
    (μ Z : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hmean : ∀ i, (∑ x, μ i x * Z i x) = 0) (hbound : ∀ i x, |Z i x| ≤ 1) (t : ℝ) :
    (∑ ω : ∀ i, Ω i, (∏ i, μ i (ω i)) * Real.exp (t * (∑ i, Z i (ω i)))) ≤
      Real.exp (t ^ 2 * Fintype.card I / 2) := by
  sorry


theorem finite_independent_bounded_sum_abs_tail_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] [Nonempty I]
    (μ Z : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hmean : ∀ i, (∑ x, μ i x * Z i x) = 0) (hbound : ∀ i x, |Z i x| ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∑ ω : ∀ i, Ω i, if ε ≤ |∑ i, Z i (ω i)| then ∏ i, μ i (ω i) else 0) ≤
      2 * Real.exp (-ε ^ 2 / (4 * Fintype.card I)) := by
  sorry


theorem independent_sum_tail_of_approximate_means_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ω i)]
    (μ X : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1) (a : I → ℝ) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ i, |(∑ x, μ i x * X i x)-a i| ≤ δ) :
    (∑ ω : ∀ i, Ω i, if ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|
      then ∏ i, μ i (ω i) else 0) ≤ 2*Real.exp (-ε^2/(4*Fintype.card I)) := by
  sorry


theorem density_sum_tail_of_approximate_means_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ω i)]
    (μ X : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1) (a : I → ℝ) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ i, |(∑ x, μ i x * X i x)-a i| ≤ δ)
    (ν : (∀ i, Ω i) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdensity : ∀ ω, ν ω ≤ C*(∏ i, μ i (ω i))) :
    (∑ ω : ∀ i, Ω i, if ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|
      then ν ω else 0) ≤ C*(2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem conditional_center_degree_tail_dependent {I X : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ω i)] [Fintype X]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (μ : ∀ i, Ω i → ℝ) (hμ : ∀ i y, 0 ≤ μ i y) (hmass : ∀ i, (∑ y, μ i y) = 1)
    (edge : X → ∀ i, Ω i → ℝ) (hedge : ∀ x i y, 0 ≤ edge x i y ∧ edge x i y ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ ε η C : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hbad : (∑ x : X, if bad x then μ₀ x else 0) ≤ η)
    (hmean : ∀ x, ¬bad x → ∀ i, |(∑ y, μ i y*edge x i y)-1/2| ≤ δ)
    (ν : (X × (∀ i, Ω i)) → ℝ)
    (hdensity : ∀ xy, ν xy ≤ C*(μ₀ xy.1*∏ i, μ i (xy.2 i))) :
    (∑ xy : X × (∀ i, Ω i), if ε+(Fintype.card I : ℝ)*δ ≤
      |(∑ i, edge xy.1 i (xy.2 i))-(Fintype.card I : ℝ)/2| then ν xy else 0) ≤
        C*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem physical_bank_reference_degree_tail_dependent {I X V : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [Fintype X]
    [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (banks : ∀ i, Finset (Ω i)) (hbank : ∀ i, (banks i).Nonempty) (f : ∀ i, Ω i → V)
    (L : X → Module.Dual (ZMod 2) V) (c : X → ZMod 2)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) (S : Finset (Module.Dual (ZMod 2) V))
    (p δ ε C : ℝ) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hatom : ∀ w, (∑ x, if L x = w then μ₀ x else 0) ≤ p)
    (hfourier : ∀ i w, w ∉ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S → |binaryFourier (f i) (banks i) w| ≤ δ)
    (ν : X × (∀ i, Ω i) → ℝ)
    (hdensity : ∀ xy, ν xy ≤ C*(μ₀ xy.1*∏ i,
      if xy.2 i ∈ banks i then (1 : ℝ)/(banks i).card else 0)) :
    (∑ xy : X × (∀ i, Ω i), if ε+(Fintype.card I : ℝ)*(δ/2) ≤
      |(∑ i, if L xy.1 (f i (xy.2 i))+c xy.1 = 1 then (1 : ℝ) else 0)-(Fintype.card I : ℝ)/2|
      then ν xy else 0) ≤
        C*((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p+
          2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem dependent_trace_class_partition {Ω X K : Type*}
    [Fintype Ω] [Fintype X] [Fintype K] {Y : K → Type*} [∀ k, Fintype (Y k)]
    (S : K → Finset Ω) (hS : Pairwise (fun k l => Disjoint (S k) (S l)))
    (tag : ∀ k, X → Y k) (valid : Ω → X → Prop) :
    let A : (Σ k, Y k) → Finset (Ω × X) := fun a => Finset.univ.filter
      (fun p => p.1 ∈ S a.1 ∧ tag a.1 p.2=a.2 ∧ valid p.1 p.2)
    Pairwise (fun a b => Disjoint (A a) (A b)) ∧
      ∀ p : Ω × X, p ∈ Finset.univ.biUnion A ↔ (∃ k, p.1 ∈ S k) ∧ valid p.1 p.2 := by
  sorry


theorem disjoint_class_failure_mass_bound {Ω K : Type*}
    [Fintype Ω] [Fintype K]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x=1)
    (A : K → Finset Ω) (hA : Pairwise (fun k l => Disjoint (A k) (A l)))
    (bad : Ω → Prop) (δ ε : ℝ) (hε : 0 ≤ ε)
    (houtside : (∑ x, if x ∉ Finset.univ.biUnion A then μ x else 0) ≤ δ)
    (hclass : ∀ k, (∑ x ∈ A k, if bad x then μ x else 0) ≤ ε*(∑ x ∈ A k, μ x)) :
    (∑ x, if bad x then μ x else 0) ≤ δ+ε := by
  sorry


theorem finite_pushforward_expectation {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (f : Ω → Ξ) (g : Ξ → ℝ) :
    (∑ x, μ x*g (f x)) = ∑ y : Ξ, (∑ x, if f x=y then μ x else 0)*g y := by
  sorry


theorem uniform_conditioned_equiv_expectation {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (P : Ω → Prop) (Q : Ξ → Prop) (hP : ∀ x, P x ↔ Q (e x))
    (g : Ξ → ℝ) :
    (∑ x : Ω, (if P x then 1/((Finset.univ.filter P).card:ℝ) else 0)*g (e x)) =
      ∑ y : Ξ, (if Q y then 1/((Finset.univ.filter Q).card:ℝ) else 0)*g y := by
  sorry


theorem uniform_conditioned_equiv_marginal {Ω A Y : Type*}
    [Fintype Ω] [Fintype A] [Fintype Y]
    (e : Ω ≃ A × Y) (P : Ω → Prop) (Q : (A × Y) → Prop) (hP : ∀ x, P x ↔ Q (e x)) (a : A) :
    (∑ x : Ω, if (e x).1=a then (if P x then 1/((Finset.univ.filter P).card:ℝ) else 0) else 0) =
      ((Finset.univ.filter (fun y : Y => Q (a,y))).card:ℝ)/((Finset.univ.filter Q).card:ℝ) := by
  sorry


theorem exists_injective_exposure_moment_split {S P : Type*} [Fintype S] [Fintype P]
    (p : P ↪ S) (k : ℕ) (hk : k ≤ Fintype.card S-Fintype.card P) :
    ∃ e : P ⊕ (Fin k ⊕ Fin (Fintype.card S-Fintype.card P-k)) ≃ S,
      ∀ a, e (.inl a)=p a := by
  sorry


theorem uniform_sum_reference_injective_marginal {S P W : Type*}
    [Fintype S] [Fintype P]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W) (p : P ↪ S) (k : ℕ) (hkpos : 0 < k)
    (hk : k ≤ Fintype.card S-Fintype.card P)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^k ≤ Real.exp E₀)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*(Fintype.card S-Fintype.card P-k:ℕ)) ≤ ε) :
    (Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).Nonempty ∧
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧ ∀ ω : ∀ a, X (p a),
      (1-4*ε)*(1/(Fintype.card (∀ a, X (p a)):ℝ)) ≤
        (∑ c, if (fun a => c (p a))=ω then ν c else 0) ∧
      (∑ c, if (fun a => c (p a))=ω then ν c else 0) ≤
        (1+4*ε)*(1/(Fintype.card (∀ a, X (p a)):ℝ)) := by
  sorry


theorem binaryFourier_cell_subtype_univ {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (T : Finset V) (φ : Module.Dual (ZMod 2) E) :
    binaryFourier (fun x : T => f x.val) Finset.univ φ=binaryFourier f T φ := by
  sorry


theorem translated_cell_intrinsic_small_fourier {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (T : Finset V)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (S : Finset (Module.Dual (ZMod 2) E)) (a : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ T, (u v:E)=f v-a) (δ : ℝ)
    (hsmall : ∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L+h.val ∉ S) →
      |binaryFourier f T L| ≤ δ)
    (ξ : Module.Dual (ZMod 2) D.dualCoannihilator)
    (hξ : ξ ∉ S.image D.dualCoannihilator.dualRestrict) :
    |binaryFourier (fun x : T => u x.val) Finset.univ ξ| ≤ δ := by
  sorry


theorem cell_subtype_higher_fourier_moment {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (u : V → E) (T : Finset V) (hT : T.Nonempty) (p q : ℕ) (hpq : p ≤ q) (M : ℝ)
    (hmoment : (∑ ξ : Module.Dual (ZMod 2) E, |binaryFourier u T ξ|^p) ≤ M) :
    (∑ ξ : Module.Dual (ZMod 2) E,
      |binaryFourier (fun x : T => u x.val) Finset.univ ξ|^q) ≤ M := by
  sorry


theorem physical_reserve_degree_decomposition {V P Q C : Type*}
    [Fintype P] [Fintype Q] [Fintype C]
    (G : SimpleGraph V) (H : SimpleGraph (P ⊕ Q))
    (x : P → V) (v : Q → V) (hbase : ∀ p p', ¬H.Adj (Sum.inl p) (Sum.inl p'))
    (hmain : ∀ p q, G.Adj (x p) (v q) ↔ H.Adj (Sum.inl p) (Sum.inr q))
    (hreserve : ∀ q r, G.Adj (v q) (v r) ↔ H.Adj (Sum.inr q) (Sum.inr r)) :
    ∀ s : C → Q,
      (∀ c, (G.comap (Sum.elim x (fun c => v (s c)))).degree (Sum.inr c) =
        (H.comap (Sum.map id s)).degree (Sum.inr c)) ∧
      ∀ p, (G.comap (Sum.elim x (fun c => v (s c)))).degree (Sum.inl p) =
        (G.comap x).degree p+(H.comap (Sum.map id s)).degree (Sum.inl p) := by
  sorry


theorem regular_order_of_physical_reserve_correction {P Q R : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [Fintype R]
    {N : ℕ} (G : SimpleGraph (Fin N)) (H : SimpleGraph (P ⊕ Q))
    (x : P → Fin N) (v : Q → Fin N) (hx : Function.Injective x) (hv : Function.Injective v)
    (hdisjoint : ∀ p q, x p ≠ v q)
    (hbase : ∀ p p', ¬H.Adj (Sum.inl p) (Sum.inl p'))
    (hmain : ∀ p q, G.Adj (x p) (v q) ↔ H.Adj (Sum.inl p) (Sum.inr q))
    (hreserve : ∀ q r, G.Adj (v q) (v r) ↔ H.Adj (Sum.inr q) (Sum.inr r))
    (s₀ : R → Q) (hs₀ : Function.Injective s₀)
    (controllers : Finset P) (d : ℕ) (hd : Even d) (M : ℝ)
    (hR₀ : ∀ r, (H.comap (Sum.map id s₀)).degree (Sum.inr r)=d)
    (hfixed : ∀ p, p ∉ controllers →
      (G.comap (Sum.elim x (fun r => v (s₀ r)))).degree (Sum.inl p)=d)
    (herror : ∀ p ∈ controllers,
      |(((d:ℤ)-(G.comap (Sum.elim x (fun r => v (s₀ r)))).degree (Sum.inl p):ℤ):ℝ)| ≤ M)
    (hcorrector : ∀ u : controllers → ℤ, Even (∑ p, u p) →
      (∀ p, |(u p:ℝ)| ≤ M) → ∃ s : R → Q, Function.Injective s ∧
        (∀ r, (H.comap (Sum.map id s)).degree (Sum.inr r)=d) ∧
        (∀ p, p ∉ controllers → (H.comap (Sum.map id s)).degree (Sum.inl p)=
          (H.comap (Sum.map id s₀)).degree (Sum.inl p)) ∧
        ∀ p : controllers, ((H.comap (Sum.map id s)).degree (Sum.inl p.val):ℤ)=
          ((H.comap (Sum.map id s₀)).degree (Sum.inl p.val):ℤ)+u p) :
    Fintype.card P+Fintype.card R ≤ reg G := by
  sorry


theorem reference_exposed_degree_tail {C I X : Type*} {Y : I → Type*}
    [Fintype C] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype X] [∀ i, Fintype (Y i)]
    (ν : C → ℝ) (expose : C → X × (∀ i, Y i))
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x=1)
    (μ : ∀ i, Y i → ℝ) (hμ : ∀ i y, 0 ≤ μ i y) (hmass : ∀ i, (∑ y, μ i y)=1)
    (edge : X → ∀ i, Y i → ℝ) (hedge : ∀ x i y, 0 ≤ edge x i y ∧ edge x i y ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ ε η D : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hbad : (∑ x, if bad x then μ₀ x else 0) ≤ η)
    (hmean : ∀ x, ¬bad x → ∀ i, |(∑ y, μ i y*edge x i y)-1/2| ≤ δ)
    (hdensity : ∀ xy, (∑ c, if expose c=xy then ν c else 0) ≤
      D*(μ₀ xy.1*∏ i, μ i (xy.2 i))) :
    (∑ c, if ε+(Fintype.card I:ℝ)*δ ≤
      |(∑ i, edge (expose c).1 i ((expose c).2 i))-(Fintype.card I:ℝ)/2|
      then ν c else 0) ≤ D*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem finite_split_degree_tail {C : Type*} [Fintype C]
    (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (A B : C → ℝ)
    (a b t u α β : ℝ)
    (hA : (∑ c, if t ≤ |A c-a| then ν c else 0) ≤ α)
    (hB : (∑ c, if u ≤ |B c-b| then ν c else 0) ≤ β) :
    (∑ c, if t+u ≤ |A c+B c-(a+b)| then ν c else 0) ≤ α+β := by
  sorry


theorem source_split_degree_tail_budget (r δ η : ℝ) (N₁ N₂ : ℕ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hNr₁ : (N₁:ℝ) ≤ 3*r/2) (hNr₂ : (N₂:ℝ) ≤ 3*r/2)
    (hδ : 0 ≤ δ) (hδr : δ ≤ Real.exp (-20*Real.log r))
    (hη : η ≤ Real.exp (-20*Real.log r)) :
    16*Real.sqrt (r*Real.log r)+((N₁+N₂:ℕ):ℝ)*δ+3 ≤
      20*Real.sqrt (r*Real.log r) ∧
    (2*(η+2*Real.exp (-(8*Real.sqrt (r*Real.log r))^2/(4*(N₁:ℝ)))))+
      (2*(η+2*Real.exp (-(8*Real.sqrt (r*Real.log r))^2/(4*(N₂:ℝ))))) ≤
        12*Real.exp (-10*Real.log r) := by
  sorry


theorem restricted_evaluation_sup_eq_iff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) (x y : E) :
    restrictedEvaluation (D ⊔ H) x = restrictedEvaluation (D ⊔ H) y ↔
      restrictedEvaluation D x = restrictedEvaluation D y ∧
      restrictedEvaluation H x = restrictedEvaluation H y := by
  sorry


theorem trace_cell_sup_eq_intersection {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (B : Finset V) (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (β : Module.Dual (ZMod 2) H) (x₀ : V)
    (hD : x₀ ∈ traceCell f B D α) (hH : x₀ ∈ traceCell f B H β) :
    traceCell f B (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f x₀)) =
      traceCell f B D α ∩ traceCell f B H β := by
  sorry


theorem exists_additional_trace_cell_equiv {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (B : Finset V) (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (β : Module.Dual (ZMod 2) H) (x₀ : V)
    (hD : x₀ ∈ traceCell f B D α) (hH : x₀ ∈ traceCell f B H β) :
    ∃ e : {x : traceCell f B D α // restrictedEvaluation H (f x.val)=β} ≃
        traceCell f B (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f x₀)),
      ∀ x, (e x).val=x.val.val := by
  sorry


theorem trace_partition_reference_failure_bound {Ω X K : Type*}
    [Fintype Ω] [Fintype X] [Fintype K] {Y : K → Type*} [∀ k, Fintype (Y k)]
    (μ : (Ω × X) → ℝ) (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p=1)
    (S : K → Finset Ω) (hS : Pairwise (fun k l => Disjoint (S k) (S l)))
    (tag : ∀ k, X → Y k) (valid : Ω → X → Prop) (bad : (Ω × X) → Prop)
    (hsupport : ∀ p, ¬valid p.1 p.2 → μ p=0) (δ ε : ℝ) (hε : 0 ≤ ε)
    (hdiscard : (∑ p, if ¬∃ k, p.1 ∈ S k then μ p else 0) ≤ δ)
    (hclass : ∀ k γ,
      (∑ p : Ω × X, if p.1 ∈ S k ∧ tag k p.2=γ ∧ valid p.1 p.2 ∧ bad p then μ p else 0) ≤
        ε*(∑ p : Ω × X, if p.1 ∈ S k ∧ tag k p.2=γ ∧ valid p.1 p.2 then μ p else 0)) :
    (∑ p, if bad p then μ p else 0) ≤ δ+ε := by
  sorry


theorem uniform_conditioned_equiv_product_marginal {C A Y : Type*}
    [Fintype C] [Fintype A] [Fintype Y] [Nonempty A] [Nonempty Y]
    (e : C ≃ A × Y) (P : C → Prop) (Q : (A × Y) → Prop)
    (hP : ∀ x, P x ↔ Q (e x)) (a : A) :
    (∑ x : C, if (e x).1=a then
      (if P x then 1/((Finset.univ.filter P).card:ℝ) else 0) else 0) =
      (∑ y : Y, if Q (a,y) then (1/(Fintype.card A:ℝ))*(1/(Fintype.card Y:ℝ)) else 0)/
      (∑ p : A × Y, if Q p then (1/(Fintype.card A:ℝ))*(1/(Fintype.card Y:ℝ)) else 0) := by
  sorry


theorem physical_reference_global_exposed_marginal {C Ω I J W E : Type*}
    [Fintype C] [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (e : C ≃ Ω × (∀ i, X i)) (total : C → E)
    (raw : ∀ i, X i → E) (base : I ⊕ J → E) (reserve : E)
    (row : ∀ i, X i → W) (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (exposed : Ω → E) (exposedBase : E) (shift : Ω → W)
    (htotal : ∀ c, total c=(∑ i, raw i ((e c).2 i))+exposed (e c).1+reserve)
    (hshift : ∀ ω, j (shift ω)=exposed ω-exposedBase)
    (w : W) (hw : j w=(∑ i, base i)+exposedBase+reserve)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ i : I, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X (.inl i), binarySign (φ (row (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ i : J, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X (.inr i), binarySign (φ (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) :
    (Finset.univ.filter (fun c => total c=0)).Nonempty ∧
    let ν := fun c : C => if total c=0 then
      1/((Finset.univ.filter (fun c => total c=0)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧ ∀ ω,
      (1-4*ε)*(1/(Fintype.card Ω:ℝ)) ≤ (∑ c, if (e c).1=ω then ν c else 0) ∧
      (∑ c, if (e c).1=ω then ν c else 0) ≤ (1+4*ε)*(1/(Fintype.card Ω:ℝ)) := by
  sorry


theorem uniform_sum_reference_block_marginal {S P I J W : Type*}
    [Fintype S] [Fintype P] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W) (e : P ⊕ (I ⊕ J) ≃ S)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) :
    (Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).Nonempty ∧
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧ ∀ ω : ∀ p, X (e (.inl p)),
      (1-4*ε)*(1/(Fintype.card (∀ p, X (e (.inl p))):ℝ)) ≤
        (∑ c, if (fun p => c (e (.inl p)))=ω then ν c else 0) ∧
      (∑ c, if (fun p => c (e (.inl p)))=ω then ν c else 0) ≤
        (1+4*ε)*(1/(Fintype.card (∀ p, X (e (.inl p))):ℝ)) := by
  sorry

theorem exists_uniform_actual_terminal_packet_replacement :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell q₀ : ℕ,
      let I := Fin (ell/2) ⊕ Fin (ell-ell/2)
      ∀ {Ω Y V : Type*}
    [Fintype Ω] 
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (hmlo : Real.exp ((49/100:ℝ)*Real.log r) ≤ (m:ℝ))
    (hmhi : (m:ℝ) ≤ Real.exp ((51/100:ℝ)*Real.log r))
    (helllo : Real.exp ((97/100:ℝ)*Real.log r) ≤ (ell:ℝ)) (hellr : (ell:ℝ) ≤ r)
    (hdimK : (Module.finrank (ZMod 2) K:ℝ) ≤ Real.exp ((1/100:ℝ)*Real.log r))
    (hones : (fun _ : Fin m => (1:ZMod 2)) ∈ K)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (cells : I → Finset Y) (hcell : ∀ i, (cells i).Nonempty)
    (rawRow : Y → V) (center : I → V) (urow : I → Y → D.dualCoannihilator)
    (htranslate : ∀ i y, y ∈ cells i → (urow i y:V)=rawRow y-center i)
    (v : D.dualCoannihilator)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B θ : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, w ∉ K → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (affineConst : Fin m → Ω → ZMod 2)
    (g : (Fin m → ZMod 2) →ₗ[ZMod 2] (Module.Dual (ZMod 2) V × ZMod 2))
    (hCandConst : ∀ ω w, C ω w=∑ j, w j*affineConst j (ω j))
    (hreg : ∀ ω ∈ T, ∀ w ∈ K, (F ω w,C ω w)=g w)
    (hgD : ∀ w ∈ K, (g w).1 ∈ D)
    (parity : Fin m → ZMod 2)
    (hparity : ∀ ω ∈ T, ∀ j, f j (ω j) ((v:V)+∑ i, center i)+
      (Fintype.card I:ZMod 2)*affineConst j (ω j)=parity j)
    (x₀ : ∀ i, cells i) (hx₀ : (∑ i, urow i (x₀ i).val)=v)
    (ω₀ : Fin m → Ω) (hω₀ : ω₀ ∈ T)
    (E₀ lam : ℝ) (p : ℕ) (hdyad : p ≤ ell/2)
    (hmomentcell : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (urow i) (cells i) ξ|^p) ≤ Real.exp E₀)
    (hcellgap : ∀ i ξ, ξ ≠ 0 →
      |binaryFourier (urow i) (cells i) ξ| ≤ 1-lam/4)
    (hambient : ∀ i L, (∀ h : D, L+h.val ∉ S) →
      |binaryFourier rawRow (cells i) L| ≤ Real.exp (-(1/2:ℝ)*θ))
    (hmix : Real.exp (E₀-(lam/4)*(ell-ell/2:ℕ)) ≤ 1/2)
    (hEθ : E₀ ≤ θ/16)
    (d : ℝ) (hθ : 128 ≤ θ)
    (hell : 4 ≤ Fintype.card I)
    (hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32) (hθz : θ ≤ 4*c*z)
    (hentropy : (Fintype.card I:ℝ)*Real.log (m+1:ℕ)+
      (Fintype.card I:ℝ)*(A*((Module.finrank (ZMod 2) K:ℝ)+Real.log r)^2)*Real.log 2 ≤ θ/32),
    let Mat := fun (x : ∀ i, cells i) (ω : Fin m → Ω) i j =>
      f j (ω j) (rawRow (x i).val)+affineConst j (ω j)
    ∃ J : Finset (Fin m),
      (J.card:ℝ) ≤ A*((Module.finrank (ZMod 2) K:ℝ)+Real.log r)^2 ∧
      (J.card:ℝ) ≤ (m:ℝ)/24 ∧
      ((Finset.univ.filter (fun x : (∀ i, cells i) => (∑ i, urow i (x i).val) = v ∧
        ∃ ω₀, 0 < ν ω₀ ∧ ∃ w : I → Fin (m+1),
          (∀ i, (m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*m/3) ∧
          (∀ i, (∑ j, Mat x ω₀ i j) = ((w i:ℕ):ZMod 2)) ∧
          ¬∃ ω, 0 < ν ω ∧ (∀ i j, j ∈ J → Mat x ω i j = Mat x ω₀ i j) ∧
            (∀ i, (Finset.univ.filter (fun j => Mat x ω i j=1)).card = (w i:ℕ)) ∧
            ∀ j : {j : Fin m // j ∉ J},
              |(∑ i, if Mat x ω i j.val=1 then (1:ℝ) else 0)-
                (∑ i, (((w i:ℕ)-(J.filter (fun k => Mat x ω₀ i k=1)).card:ℕ):ℝ)/
                  Fintype.card {j : Fin m // j ∉ J})| < 9*Real.sqrt ((ell:ℝ)*Real.log r))).card:ℝ)/
        (Finset.univ.filter (fun x : (∀ i, cells i) => ∑ i, urow i (x i).val=v)).card ≤ Real.exp (-θ/32) := by
  sorry


theorem finite_fibre_equiv_event_card {X Z : Type*} [Fintype X] [Fintype Z]
    (P Q : X → Prop) [DecidablePred P] [DecidablePred Q] (e : {x : X // P x} ≃ Z) :
    (Finset.univ.filter (fun x => P x ∧ Q x)).card=
      (Finset.univ.filter (fun z : Z => Q (e.symm z).val)).card := by
  sorry


theorem finite_fibre_equiv_failure_bound {X Z : Type*} [Fintype X] [Fintype Z]
    (P valid bad : X → Prop) [DecidablePred P] [DecidablePred valid] [DecidablePred bad] (e : {x : X // P x} ≃ Z)
    (validZ badZ : Z → Prop) [DecidablePred validZ] [DecidablePred badZ] (ε : ℝ)
    (hvalid : ∀ x : {x : X // P x}, valid x.val ↔ validZ (e x))
    (hbad : ∀ x : {x : X // P x}, valid x.val → bad x.val → badZ (e x))
    (hrows : ((Finset.univ.filter (fun z => validZ z ∧ badZ z)).card:ℝ) ≤
      ε*((Finset.univ.filter validZ).card:ℝ)) :
    ((Finset.univ.filter (fun x => P x ∧ valid x ∧ bad x)).card:ℝ) ≤
      ε*((Finset.univ.filter (fun x => P x ∧ valid x)).card:ℝ) := by
  sorry


theorem exists_uniform_physical_cell_packet_replacement :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell q₀ : ℕ,
      let I := Fin (ell/2) ⊕ Fin (ell-ell/2)
      ∀ {Ω Y V : Type*}
    [Fintype Ω] 
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (hmlo : Real.exp ((49/100:ℝ)*Real.log r) ≤ (m:ℝ))
    (hmhi : (m:ℝ) ≤ Real.exp ((51/100:ℝ)*Real.log r))
    (helllo : Real.exp ((97/100:ℝ)*Real.log r) ≤ (ell:ℝ)) (hellr : (ell:ℝ) ≤ r)
    (hdimK : (Module.finrank (ZMod 2) K:ℝ) ≤ Real.exp ((1/100:ℝ)*Real.log r))
    (hones : (fun _ : Fin m => (1:ZMod 2)) ∈ K)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    (cells : I → Finset Y) (hcell : ∀ i, (cells i).Nonempty)
    (rawRow : I → Y → V) (center : I → V) (urow : I → Y → D.dualCoannihilator)
    (htranslate : ∀ i y, y ∈ cells i → (urow i y:V)=rawRow i y-center i)
    (v : D.dualCoannihilator)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B θ : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, w ∉ K → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (ref : I → Fin m → ZMod 2)
    (Mat : (∀ i, cells i) → (Fin m → Ω) → I → Fin m → ZMod 2)
    (const : (Fin m → Ω) → I → Fin m → ZMod 2)
    (hphysical : ∀ x ω i j, Mat x ω i j = f j (ω j) (urow i (x i).val).val+const ω i j)
    (hcommon : ∀ x, (∑ i, urow i (x i).val) = v → ∀ ω ∈ T,
      (∑ i, Mat x ω i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*Mat x ω i j) = ∑ j, a j*ref i j)
    (hregistered : ∀ ω ∈ T, ∀ a ∈ K, (∑ j, a j • f j (ω j)) ∈ D)
    (E₀ lam : ℝ) (p : ℕ) (hdyad : p ≤ ell/2)
    (hmomentcell : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (urow i) (cells i) ξ|^p) ≤ Real.exp E₀)
    (hcellgap : ∀ i ξ, ξ ≠ 0 →
      |binaryFourier (urow i) (cells i) ξ| ≤ 1-lam/4)
    (hambient : ∀ i L, (∀ h : D, L+h.val ∉ S) →
      |binaryFourier (rawRow i) (cells i) L| ≤ Real.exp (-(1/2:ℝ)*θ))
    (hmix : Real.exp (E₀-(lam/4)*(ell-ell/2:ℕ)) ≤ 1/2)
    (hEθ : E₀ ≤ θ/16)
    (d : ℝ) (hθ : 128 ≤ θ)
    (hell : 4 ≤ Fintype.card I)
    (hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32) (hθz : θ ≤ 4*c*z)
    (hentropy : (Fintype.card I:ℝ)*Real.log (m+1:ℕ)+
      (Fintype.card I:ℝ)*(A*((Module.finrank (ZMod 2) K:ℝ)+Real.log r)^2)*Real.log 2 ≤ θ/32),
    ∃ J : Finset (Fin m),
      (J.card:ℝ) ≤ A*((Module.finrank (ZMod 2) K:ℝ)+Real.log r)^2 ∧
      (J.card:ℝ) ≤ (m:ℝ)/24 ∧
      ((Finset.univ.filter (fun x : (∀ i, cells i) => (∑ i, urow i (x i).val) = v ∧
        ∃ ω₀, 0 < ν ω₀ ∧ ∃ w : I → Fin (m+1),
          (∀ i, (m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*m/3) ∧
          (∀ i, (∑ j, Mat x ω₀ i j) = ((w i:ℕ):ZMod 2)) ∧
          ¬∃ ω, 0 < ν ω ∧ (∀ i j, j ∈ J → Mat x ω i j = Mat x ω₀ i j) ∧
            (∀ i, (Finset.univ.filter (fun j => Mat x ω i j=1)).card = (w i:ℕ)) ∧
            ∀ j : {j : Fin m // j ∉ J},
              |(∑ i, if Mat x ω i j.val=1 then (1:ℝ) else 0)-
                (∑ i, (((w i:ℕ)-(J.filter (fun k => Mat x ω₀ i k=1)).card:ℕ):ℝ)/
                  Fintype.card {j : Fin m // j ∉ J})| < 9*Real.sqrt ((ell:ℝ)*Real.log r))).card:ℝ)/
        (Finset.univ.filter (fun x : (∀ i, cells i) => ∑ i, urow i (x i).val=v)).card ≤ Real.exp (-θ/32) := by
  sorry


theorem physical_packet_ordinary_degree_formula {J K O R V : Type*}
    [Fintype J] [Fintype K] [Fintype O] [Fintype R]
    (G : SimpleGraph V) (y : J → K → V) (x : O → V) (v : R → V) (o : O) :
    (G.comap (Sum.elim (Sum.elim (fun c : J × K => y c.1 c.2) x) v)).degree (.inl (.inr o))=
      ((∑ o', if G.Adj (x o) (x o') then 1 else 0)+
        (∑ r, if G.Adj (x o) (v r) then 1 else 0))+
      ∑ j, ∑ k, if G.Adj (x o) (y j k) then 1 else 0 := by
  sorry


theorem physical_simultaneous_packet_ordinary_degrees {J K O R V : Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [Fintype O] [Fintype R]
    (G : SimpleGraph V) (y₀ y : J → K → V) (x : O → V) (v : R → V)
    (group : O → J) (d : ℕ)
    (hfeasible : ∀ o,
      (G.comap (Sum.elim (Sum.elim (fun c : J × K => y₀ c.1 c.2) x) v)).degree (.inl (.inr o)) ≤
        (∑ k, if G.Adj (x o) (y₀ (group o) k) then 1 else 0)+d)
    (hown : ∀ o, (∑ k, if G.Adj (x o) (y (group o) k) then 1 else 0)=
      (∑ k, if G.Adj (x o) (y₀ (group o) k) then 1 else 0)+d-
        (G.comap (Sum.elim (Sum.elim (fun c : J × K => y₀ c.1 c.2) x) v)).degree (.inl (.inr o)))
    (hexterior : ∀ o j, j ≠ group o →
      (∑ k, if G.Adj (x o) (y j k) then 1 else 0)=
        (∑ k, if G.Adj (x o) (y₀ j k) then 1 else 0)) :
    ∀ o, (G.comap (Sum.elim (Sum.elim (fun c : J × K => y c.1 c.2) x) v)).degree (.inl (.inr o))=d := by
  sorry


theorem reference_packet_refined_class_failure_bound {Ω X K V : Type*}
    [Fintype Ω] [Fintype X] [Fintype K] [AddCommGroup V]
    {Γ : K → Type*} [∀ k, Fintype (Γ k)]
    {Row : ∀ k, Γ k → Type*} [∀ k γ, Fintype (Row k γ)]
    (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (Z : ℝ) (hZ : 0 < Z)
    (f : Ω → V) (g : X → V) (v : V)
    (μ : Ω × X → ℝ)
    (hμ : ∀ p, μ p=if f p.1+g p.2=v then ρ p.1/Z else 0)
    (hmass : ∑ p, μ p=1)
    (S : K → Finset Ω) (hS : Pairwise (fun k l => Disjoint (S k) (S l)))
    (W : K → V) (hrecord : ∀ k ω, ω ∈ S k → f ω=W k)
    (tag : ∀ k, X → Γ k)
    (e : ∀ k γ, {x : X // tag k x=γ} ≃ Row k γ)
    (validRow rowBad : ∀ k γ, Row k γ → Prop) (bad : Ω × X → Prop)
    (hvalid : ∀ k γ (x : {x : X // tag k x=γ}), g x.val=v-W k ↔ validRow k γ (e k γ x))
    (hbad : ∀ k γ (x : {x : X // tag k x=γ}) ω,
      ω ∈ S k → 0 < ρ ω → g x.val=v-W k → bad (ω,x.val) → rowBad k γ (e k γ x))
    (δ ε : ℝ) (hε : 0 ≤ ε)
    (hdiscard : (∑ p, if ¬∃ k, p.1 ∈ S k then μ p else 0) ≤ δ)
    (hrows : ∀ k γ,
      ((Finset.univ.filter (fun z => validRow k γ z ∧ rowBad k γ z)).card:ℝ) ≤
        ε*((Finset.univ.filter (validRow k γ)).card:ℝ)) :
    (∑ p, if bad p then μ p else 0) ≤ δ+ε := by
  sorry


theorem finite_pushforward_conditioned_law {C A : Type*} [Fintype C]
    [DecidableEq A] (μ : C → ℝ) (f : C → A) (P : A → Prop) [DecidablePred P]
    (Z : ℝ) (a : A) :
    (∑ c, if f c=a then (if P (f c) then μ c/Z else 0) else 0)=
      if P a then (∑ c, if f c=a then μ c else 0)/Z else 0 := by
  sorry


theorem finite_pushforward_covariance_identity {C A : Type*} [Fintype C] [Fintype A]
    (μ : C → ℝ) (f : C → A) (g h : A → ℝ) :
    (∑ c, μ c*g (f c)*h (f c))-(∑ c, μ c*g (f c))*(∑ c, μ c*h (f c))=
      (∑ a, (∑ c, if f c=a then μ c else 0)*g a*h a)-
        (∑ a, (∑ c, if f c=a then μ c else 0)*g a)*
          (∑ a, (∑ c, if f c=a then μ c else 0)*h a) := by
  sorry


theorem exists_source_complete_panel_family (t M : ℕ) (ht : 512 ≤ t) (hM : 4*t ≤ M) :
    ∃ k m : ℕ, ∃ p q : (Fin (2*k) ⊕ Fin m) → ℕ,
    ∃ C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t),
    ∃ ℓ : (Fin (2*k) ⊕ Fin m) → Fin t → ℤ,
      (∀ j, 0 < p j ∧ 0 < q j ∧ (p j:ℝ) ≤ (t:ℝ)/8 ∧ (q j:ℝ) ≤ (t:ℝ)/8) ∧
      ((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ 32*(M:ℝ)+2*t ∧
      2*k+m ≤ M ∧ ((2*k+m:ℕ):ℝ) ≤ 4*Real.log t+128*(M:ℝ)/t+1 ∧
      t*M ≤ 2*(m*2^(2*k)) ∧
      (∀ j a, (C j (.inl a)).card=q j) ∧ (∀ j a, (C j (.inr a)).card=p j) ∧
      (∀ j i, ℓ j i=∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0) ∧
      (∀ j : Fin (2*k), (∑ i, ℓ (.inl j) i)=2*(2:ℤ)^(j:ℕ)) ∧
      (∀ j : Fin m, (∑ i, ℓ (.inr j) i)=2*(2:ℤ)^(2*k)) ∧
      (∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1) ∧
      ∀ i, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/t| ≤ ((2*k+m:ℕ):ℝ) := by
  sorry


theorem eventually_source_completed_reserve_inputs (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ r : ℝ in atTop, ∀ t h M : ℕ,
      Real.exp ((49/100:ℝ)*Real.log r) ≤ (t:ℝ) →
      (t:ℝ) ≤ Real.exp ((55/100:ℝ)*Real.log r) →
      (M:ℝ) ≤ Real.exp ((56/100:ℝ)*Real.log r) →
      r ≤ h → (t:ℝ)*(Real.log r)^2 ≤ M →
      512 ≤ t ∧ 16 ≤ h ∧ (t:ℝ) ≤ (h:ℝ)/4 ∧ 4*t ≤ M ∧
      (t:ℝ)*Real.sqrt (Real.log (4*(t:ℝ)+4)) ≤ M ∧
      B*(M:ℝ)*Real.sqrt (t:ℝ)+32*(M:ℝ)+2*t ≤ (h:ℝ)/1000 := by
  sorry


theorem source_physical_role_budget (r z main reserve b : ℝ)
    (hr : 4 ≤ r) (hb : b ≤ 1/10000)
    (hz : Real.exp ((1-b)*Real.log r) ≤ z)
    (hmain : main ≤ 3*r) (hreserve : reserve ≤ Real.exp ((85/100:ℝ)*Real.log r)) :
    main+reserve ≤ z^4 ∧ reserve ≤ Real.exp ((9/10:ℝ)*Real.log z) := by
  sorry


theorem source_common_trace_conditioning_cost (r z roles q s : ℝ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hz : 0 < z) (hzupper : z ≤ 2*r)
    (hroles : 1 ≤ roles) (hrolesupper : roles ≤ z^4) (hq : 0 ≤ q)
    (hs : s ≤ 136*(r*Real.log r/z)) :
    q+s+Real.log (4*roles) ≤ 200*(q+r*Real.log r/z+1) := by
  sorry


theorem translated_cell_common_incidence_constraints {A I J Y V : Type*}
    [Fintype I] [Fintype J] [AddCommGroup V] [Module (ZMod 2) V]
    (cells : I → Finset Y) (raw : Y → V) (center : I → V)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (u : I → Y → D.dualCoannihilator)
    (hu : ∀ i y, y ∈ cells i → (u i y:V)=raw y-center i)
    (T : Finset A) (L : A → J → Module.Dual (ZMod 2) V) (c : A → J → ZMod 2)
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (g : (J → ZMod 2) →ₗ[ZMod 2] (Module.Dual (ZMod 2) V × ZMod 2))
    (hreg : ∀ a ∈ T, ∀ w ∈ K, (∑ j, w j • (L a j,c a j))=g w)
    (hD : ∀ w ∈ K, (g w).1 ∈ D)
    (v : D.dualCoannihilator) (parity : J → ZMod 2)
    (hparity : ∀ a ∈ T, ∀ j, L a j ((v:V)+∑ i, center i)+
      (Fintype.card I:ZMod 2)*c a j=parity j)
    (x₀ : ∀ i, cells i) (hx₀ : (∑ i, u i (x₀ i).val)=v) (a₀ : A) (ha₀ : a₀ ∈ T) :
    let Mat := fun (x : ∀ i, cells i) a i j => L a j (raw (x i).val)+c a j
    (∀ x a i j, Mat x a i j=L a j (u i (x i).val).val+(L a j (center i)+c a j)) ∧
      ∀ x, (∑ i, u i (x i).val)=v → ∀ a ∈ T,
        (∑ i, Mat x a i)=∑ i, Mat x₀ a₀ i ∧
        ∀ i w, w ∈ K → (∑ j, w j*Mat x a i j)=∑ j, w j*Mat x₀ a₀ i j := by
  sorry


theorem translated_physical_row_sum_iff {I W E : Type*} [Fintype I]
    [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I → Type*} (raw : ∀ i, X i → E) (base : I → E) (row : ∀ i, X i → W)
    (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (target : E) (w : W) (hw : j w=target-∑ i, base i) (x : ∀ i, X i) :
    (∑ i, raw i (x i))=target ↔ (∑ i, row i (x i))=w := by
  sorry


theorem exists_uniform_calibrated_completed_reserve :
    ∃ B : ℝ, 0 < B ∧ ∀ t h M : ℕ, Even t → 512 ≤ t → 16 ≤ h →
      (t:ℝ) ≤ (h:ℝ)/4 → 4*t ≤ M →
      (t:ℝ)*Real.sqrt (Real.log (4*(t:ℝ)+4)) ≤ M →
      B*(M:ℝ)*Real.sqrt (t:ℝ)+32*(M:ℝ)+2*t ≤ (h:ℝ)/1000 →
    ∃ J k m : ℕ, ∃ cap : (Fin J ⊕ Fin (t-1)) → ℕ,
    ∃ p q : (Fin k ⊕ Fin m) → ℕ,
    ∃ C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t),
    ∃ ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ,
      ((2*(∑ j, cap j):ℕ):ℝ) ≤ B*(M:ℝ)*Real.sqrt (t:ℝ) ∧
      ((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ 32*(M:ℝ)+2*t ∧
      k+m ≤ M ∧ ((k+m:ℕ):ℝ) ≤ 4*Real.log t+128*(M:ℝ)/t+1 ∧
      (∀ j, 0 < p j ∧ 0 < q j ∧ (p j:ℝ) ≤ (t:ℝ)/8 ∧ (q j:ℝ) ≤ (t:ℝ)/8) ∧
      (∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1) ∧
      (∀ i, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/t| ≤ ((k+m:ℕ):ℝ)) ∧
    ∃ p₀ d : ℕ,
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
      (
      Even (h+t+2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀) ∧ Even d ∧ t ≤ d ∧ d ≤ h ∧
      (p₀:ℝ) ≤ 4*((2*(∑ k, cap k):ℕ):ℝ)^2/h+16*((∑ j, 2*(p j+q j):ℕ):ℝ)+1 ∧
      (∀ u b, (RT u b).card = d-t/2) ∧
      (∀ u a, (RP u (Sum.inl a)).card = d-q u.1) ∧
      (∀ u a, (RP u (Sum.inr a)).card = d-p u.1) ∧
      (∀ a, (RF a).card = d-t) ∧
      |(d:ℝ)-(((h:ℝ)+t-1)/2+((2*(∑ k, cap k):ℕ):ℝ)/2+
        (∑ j, 2*(p j:ℝ)*q j)/t+p₀)| ≤ 1 ∧
      ∀ o : Fin h,
        |(((h:ℝ)+t-1)/2+
          (∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-(d:ℝ)| ≤ 3
      ) ∧
    let T := (Σ j, Fin (cap j))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
  letI : DecidableEq Q := Classical.decEq _
    let P := (CT ⊕ CP) ⊕ Fin p₀
    letI : DecidableEq Q := Classical.decEq _
    ∃ H : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
    ∃ (sT₀ : T → Bool → Bool) (sP₀ : (Fin k ⊕ Fin m) → Bool → Bool),
      let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
      let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
      let f₀ : P → Q := Sum.map (Sum.map fT₀ fP₀) id
      (∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : (Fin t ⊕ Fin h) → (Fin t ⊕ Fin h) ⊕ Q)) ∪
        (Finset.univ.image f₀).image Sum.inr), H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ x y, ¬H.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ j, cap j)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ j, cap j)+(∑ j, 4*(p j+q j))+p₀ ∧
      Function.Injective f₀ ∧
      (∀ c : P, (H.comap (Sum.map id f₀)).degree (Sum.inr c) = d) ∧
      (∀ o : Fin h, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o)):ℤ) =
        (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
        (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
        ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
      (∀ i : Fin t, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ) =
        Fintype.card T+(∑ j, ℓ j i)+p₀) ∧
      ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
        ∃ (sT : T → Bool → Bool) (sP : (Fin k ⊕ Fin m) → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (H.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, (H.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) =
            (H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o))) ∧
          ∀ i : Fin t, ((H.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)):ℤ) =
            ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ)+u i := by
  sorry


theorem exists_uniform_complete_transfer_directions :
    ∃ B : ℝ, 0 < B ∧ ∀ t M : ℕ, Even t → 0 < t →
      (t:ℝ) ≤ M → (t:ℝ)*Real.sqrt (Real.log (4*(t:ℝ)+4)) ≤ M →
      ∃ J : ℕ, ∃ v : (Fin J ⊕ Fin (t-1)) → Fin t → ℤ,
      ∃ cap : (Fin J ⊕ Fin (t-1)) → ℕ,
        (∀ j i, v j i = -1 ∨ v j i = 0 ∨ v j i = 1) ∧
        (∀ j, ∑ i, v j i=0) ∧
        ((2*(∑ j, cap j):ℕ):ℝ) ≤ B*(M:ℝ)*Real.sqrt (t:ℝ) ∧
        ∀ u : Fin t → ℤ, (∑ i, u i)=0 → (∀ i, |(u i:ℝ)| ≤ 3*(M:ℝ)) →
          ∃ a : (Fin J ⊕ Fin (t-1)) → ℤ,
            (∀ j, |a j| ≤ (cap j:ℤ)) ∧ ∀ i, u i=∑ j, a j*v j i := by
  sorry


theorem exists_uniform_source_completed_reserve :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop, ∀ t h M : ℕ, Even t →
      Real.exp ((49/100:ℝ)*Real.log r) ≤ (t:ℝ) →
      (t:ℝ) ≤ Real.exp ((55/100:ℝ)*Real.log r) →
      (M:ℝ) ≤ Real.exp ((56/100:ℝ)*Real.log r) →
      r ≤ h → (t:ℝ)*(Real.log r)^2 ≤ M →
    ∃ J k m : ℕ, ∃ cap : (Fin J ⊕ Fin (t-1)) → ℕ,
    ∃ p q : (Fin k ⊕ Fin m) → ℕ,
    ∃ C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t),
    ∃ ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ,
      ((2*(∑ j, cap j):ℕ):ℝ) ≤ B*(M:ℝ)*Real.sqrt (t:ℝ) ∧
      ((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ 32*(M:ℝ)+2*t ∧
      k+m ≤ M ∧ ((k+m:ℕ):ℝ) ≤ 4*Real.log t+128*(M:ℝ)/t+1 ∧
      (∀ j, 0 < p j ∧ 0 < q j ∧ (p j:ℝ) ≤ (t:ℝ)/8 ∧ (q j:ℝ) ≤ (t:ℝ)/8) ∧
      (∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1) ∧
      (∀ i, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/t| ≤ ((k+m:ℕ):ℝ)) ∧
    ∃ p₀ d : ℕ,
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
      (
      Even (h+t+2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀) ∧ Even d ∧ t ≤ d ∧ d ≤ h ∧
      (p₀:ℝ) ≤ 4*((2*(∑ k, cap k):ℕ):ℝ)^2/h+16*((∑ j, 2*(p j+q j):ℕ):ℝ)+1 ∧
      (∀ u b, (RT u b).card = d-t/2) ∧
      (∀ u a, (RP u (Sum.inl a)).card = d-q u.1) ∧
      (∀ u a, (RP u (Sum.inr a)).card = d-p u.1) ∧
      (∀ a, (RF a).card = d-t) ∧
      |(d:ℝ)-(((h:ℝ)+t-1)/2+((2*(∑ k, cap k):ℕ):ℝ)/2+
        (∑ j, 2*(p j:ℝ)*q j)/t+p₀)| ≤ 1 ∧
      ∀ o : Fin h,
        |(((h:ℝ)+t-1)/2+
          (∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-(d:ℝ)| ≤ 3
      ) ∧
    let T := (Σ j, Fin (cap j))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
  letI : DecidableEq Q := Classical.decEq _
    let P := (CT ⊕ CP) ⊕ Fin p₀
    letI : DecidableEq Q := Classical.decEq _
    ∃ H : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
    ∃ (sT₀ : T → Bool → Bool) (sP₀ : (Fin k ⊕ Fin m) → Bool → Bool),
      let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
      let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
      let f₀ : P → Q := Sum.map (Sum.map fT₀ fP₀) id
      (∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : (Fin t ⊕ Fin h) → (Fin t ⊕ Fin h) ⊕ Q)) ∪
        (Finset.univ.image f₀).image Sum.inr), H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ x y, ¬H.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ j, cap j)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ j, cap j)+(∑ j, 4*(p j+q j))+p₀ ∧
      Function.Injective f₀ ∧
      (∀ c : P, (H.comap (Sum.map id f₀)).degree (Sum.inr c) = d) ∧
      (∀ o : Fin h, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o)):ℤ) =
        (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
        (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
        ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
      (∀ i : Fin t, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ) =
        Fintype.card T+(∑ j, ℓ j i)+p₀) ∧
      ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
        ∃ (sT : T → Bool → Bool) (sP : (Fin k ⊕ Fin m) → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (H.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, (H.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) =
            (H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o))) ∧
          ∀ i : Fin t, ((H.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)):ℤ) =
            ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ)+u i := by
  sorry

theorem global_covariance_bound_of_exposed_marginal {C A : Type*} [Fintype C] [Fintype A]
    (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c=1)
    (expose : C → A) (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a=1)
    (f g : A → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (ρ σ : ℝ)
    (hdensity : ∀ a, |(∑ c, if expose c=a then ν c else 0)-μ a| ≤ ρ*μ a)
    (hcov : |(∑ a, μ a*f a*g a)-(∑ a, μ a*f a)*(∑ a, μ a*g a)| ≤ σ) :
    |(∑ c, ν c*f (expose c)*g (expose c))-
      (∑ c, ν c*f (expose c))*(∑ c, ν c*g (expose c))| ≤ σ+3*ρ := by
  sorry


theorem edge_covariance_bound_of_distinct_blocks {Ω I : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (edge : I → I → Ω → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hsym : ∀ a b ω, edge a b ω=edge b a ω) (hzero : ∀ a ω, edge a a ω=0)
    (hshared : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      |(∑ ω, μ ω*edge a b ω*edge a c ω)-
        (∑ ω, μ ω*edge a b ω)*(∑ ω, μ ω*edge a c ω)| ≤ σ)
    (hdisjoint : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      |(∑ ω, μ ω*edge a b ω*edge c d ω)-
        (∑ ω, μ ω*edge a b ω)*(∑ ω, μ ω*edge c d ω)| ≤ σ) :
    ∀ a b c d, ¬((c=a ∧ d=b) ∨ (c=b ∧ d=a)) →
      |(∑ ω, μ ω*edge a b ω*edge c d ω)-
        (∑ ω, μ ω*edge a b ω)*(∑ ω, μ ω*edge c d ω)| ≤ σ := by
  sorry


theorem finite_random_group_degree_variance_of_distinct_blocks {Ω I : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω=1)
    (G : Ω → SimpleGraph I) (S : Finset I) (σ : ℝ) (hσ : 0 ≤ σ)
    (hshared : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      |(∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0)*(if (G ω).Adj a c then 1 else 0))-
        (∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0))*
        (∑ ω, μ ω*(if (G ω).Adj a c then 1 else 0))| ≤ σ)
    (hdisjoint : ∀ a b c d : I, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      |(∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0)*(if (G ω).Adj c d then 1 else 0))-
        (∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0))*
        (∑ ω, μ ω*(if (G ω).Adj c d then 1 else 0))| ≤ σ) :
    (∑ ω, μ ω*((∑ i ∈ S, ((G ω).degree i:ℝ))-
      (∑ y, μ y*(∑ i ∈ S, ((G y).degree i:ℝ))))^2) ≤
        2*(S.card:ℝ)*Fintype.card I+((S.card:ℝ)*Fintype.card I)^2*σ := by
  sorry


theorem panel_family_controller_mean_error {J I : Type*}
    [Fintype J] [Fintype I] [DecidableEq I]
    (p q : J → ℕ) (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset I)
    (hCp : ∀ j a, (C j (.inl a)).card=q j) (hCq : ∀ j a, (C j (.inr a)).card=p j)
    (ℓ : J → I → ℤ)
    (hℓ : ∀ j i, ℓ j i=∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (hbal : ∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/Fintype.card I| ≤ 1) :
    ∀ i, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/Fintype.card I| ≤ (Fintype.card J:ℝ) := by
  sorry


theorem physical_controller_degree_formula {C O R V : Type*}
    [Fintype C] [Fintype O] [DecidableEq O] [Fintype R]
    (G : SimpleGraph V) (y : C → V) (x : O → V) (v : R → V) (S : Finset O) (c : C) :
    (G.comap (Sum.elim (Sum.elim y x) v)).degree (.inl (.inl c))=
      (G.comap y).degree c+
      (∑ o ∈ S, if G.Adj (y c) (x o) then 1 else 0)+
      (∑ o ∈ Sᶜ, if G.Adj (y c) (x o) then 1 else 0)+
      (∑ r, if G.Adj (y c) (v r) then 1 else 0) := by
  sorry


theorem physical_controller_degree_error_bound {C O R V : Type*}
    [Fintype C] [Fintype O] [DecidableEq O] [Fintype R]
    (G : SimpleGraph V) (y : C → V) (x : O → V) (v : R → V) (S : Finset O) (c : C)
    (s β p Eown Eexterior Ereserve : ℝ) (d : ℕ)
    (hown : |((∑ o ∈ S, if G.Adj (y c) (x o) then 1 else 0):ℕ)-(S.card:ℝ)/2| ≤ Eown)
    (hext : |((∑ o ∈ Sᶜ, if G.Adj (y c) (x o) then 1 else 0):ℕ)-
      ((Fintype.card O:ℝ)-S.card)/2| ≤ Eexterior)
    (hreserve : |((∑ r, if G.Adj (y c) (v r) then 1 else 0):ℕ)-(s/2+β+p)| ≤ Ereserve)
    (htarget : |(d:ℝ)-(((Fintype.card O:ℝ)+Fintype.card C-1)/2+s/2+β+p)| ≤ 1) :
    |(d:ℝ)-(G.comap (Sum.elim (Sum.elim y x) v)).degree (.inl (.inl c))| ≤
      Eown+Eexterior+((Fintype.card C:ℝ)-1)/2+Ereserve+1 := by
  sorry


theorem recorded_terminal_lists_finite_partition {R A Ω : Type*} [Fintype R]
    (rec : Ω → R) (L : R → List A) (set : A → Finset Ω)
    (hrecord : ∀ r a, a ∈ L r → ∀ ω ∈ set a, rec ω=r)
    (hpair : ∀ r, (L r).Pairwise (fun a b => Disjoint (set a) (set b))) :
    let S := fun i : (Σ r, Fin (L r).length) => set ((L i.1).get i.2)
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      ∀ ω, (∃ i, ω ∈ S i) ↔ ∃ r a, a ∈ L r ∧ ω ∈ set a := by
  sorry


theorem recorded_terminal_finite_partition_discard {R A Ω : Type*} [Fintype R] [Fintype Ω]
    (rec : Ω → R) (L : R → List A) (set : A → Finset Ω)
    (hrecord : ∀ r a, a ∈ L r → ∀ ω ∈ set a, rec ω=r)
    (hpair : ∀ r, (L r).Pairwise (fun a b => Disjoint (set a) (set b)))
    (generic : Finset Ω) (remainder : R → Finset Ω)
    (hcover : ∀ ω ∈ generic, ω ∈ remainder (rec ω) ∨ ∃ a ∈ L (rec ω), ω ∈ set a)
    (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (δ : ℝ)
    (hdiscard : (∑ ω, if ω ∉ generic ∨ ω ∈ remainder (rec ω) then ν ω else 0) ≤ δ) :
    let S := fun i : (Σ r, Fin (L r).length) => set ((L i.1).get i.2)
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∑ ω, if ¬∃ i, ω ∈ S i then ν ω else 0) ≤ δ := by
  sorry


theorem uniform_sum_reference_star_marginal {S I W : Type*}
    [Fintype S] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W) (p : (Unit ⊕ I) ↪ S)
    (k : ℕ) (hkpos : 0 < k) (hk : k ≤ Fintype.card S-Fintype.card (Unit ⊕ I))
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^k ≤ Real.exp E₀)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*(Fintype.card S-Fintype.card (Unit ⊕ I)-k:ℕ)) ≤ ε) :
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    ∀ xy : X (p (.inl ())) × (∀ i, X (p (.inr i))),
      (1-4*ε)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) ≤
        (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ∧
      (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ≤
        (1+4*ε)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
          ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) := by
  sorry


theorem eventually_source_actual_controller_error :
    ∀ᶠ r : ℝ in atTop, ∀ m t M width Δ ell : ℝ,
      |m-Real.sqrt r*(Real.log r)^6| ≤ 1 → m ≤ t → t*(Real.log r)^2 ≤ M →
      m/2 ≤ width → 0 < width → 0 < t → 0 ≤ M →
      0 ≤ ell → ell ≤ r → |Δ| ≤ 40*r*Real.sqrt (Real.log r) →
      18*Real.sqrt (ell*Real.log r)+20*Real.sqrt (r*Real.log r)+|Δ|/width+
        (t-1)/2+(4*Real.log r+128*M/t+1)+1 ≤ M := by
  sorry


theorem source_reference_covariance_budget (r δ η ρ : ℝ)
    (hr : 0 < r) (hL : 2 ≤ Real.log r)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hδupper : δ ≤ Real.exp (-20*Real.log r))
    (hηupper : η ≤ Real.exp (-20*Real.log r))
    (hρupper : ρ ≤ 4*Real.exp (-20*Real.log r)) :
    0 ≤ 4*(δ+η)+3*ρ ∧ 4*(δ+η)+3*ρ ≤ 1/r^6 := by
  sorry

theorem canonical_physical_reference_target {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (base : Fin t ⊕ Fin h → Fin N)
    (hbase : ∀ p, base p ∈ traceCell (canonicalBankRaw G data.X data.a data.ha)
      (data.B (.inl p)) (canonicalReserveSpan G data.X data.reserve) (data.α p)) :
    let U := canonicalBankDirection G data.X
    let W := (canonicalReserveSpan G data.X data.reserve).dualCoannihilator
    ∃ w : W, (U.subtype.comp W.subtype) w=
      (∑ p, vertexLabel G (base p))+∑ a : pattern.R, vertexLabel G (data.reserve (pattern.baseline a)) := by
  sorry


theorem eventually_exists_source_reserve_pattern :
    ∀ᶠ r : ℝ in atTop, ∀ t h M : ℕ, Even t →
      Real.exp ((49/100:ℝ)*Real.log r) ≤ (t:ℝ) →
      (t:ℝ) ≤ Real.exp ((55/100:ℝ)*Real.log r) →
      (M:ℝ) ≤ Real.exp ((56/100:ℝ)*Real.log r) →
      r ≤ h → (t:ℝ)*(Real.log r)^2 ≤ M → Nonempty (SourceReservePattern r t h M) := by
  sorry


theorem exists_reference_supported_generic_terminal_packet_family (m H r : ℕ) {Ω E V : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → (E × ZMod 2))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (D₀ : Submodule (ZMod 2) E) (S : Finset E) (C z n κ : ℝ)
    (hC : 0 ≤ C) (hr : 2 ≤ r) (hz : 0 < z)
    (hDdim : (Module.finrank (ZMod 2) D₀:ℝ) ≤ n)
    (hSpectrum : (S.card:ℝ) ≤ Real.exp (κ*z))
    (hentropy : (m:ℝ)*Real.log 2+n*Real.log 2+2*κ*z ≤ z/4)
    (hH : H ≤ 2*r) (hm : m ≤ r)
    (hdim : (Module.finrank (ZMod 2) V:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ))
    (hscale : 10*Real.log (r:ℝ) ≤ (1/2:ℝ)*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if (f j x).1 = a then μ j x else 0) ≤ Real.exp (-(1/2:ℝ)*z))
    (adj : Fin H → Ω → Prop) (label : Ω → V)
    (parity : (Fin m → Ω) → Fin m → ZMod 2)
    (ν : (Fin m → Ω) → ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hν : ∀ ω, ν ω ≤ Λ*(∏ j, μ j (ω j))) :
    letI : DecidableEq (E × ZMod 2) := Classical.decEq _
    let A := Finset.univ.filter (fun ω : Fin m → Ω =>
      (0 < ∏ j, μ j (ω j)) ∧ (∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∑ j, c j • (f j (ω j)).1) ∉ (D₀:Set E).toFinset+S+S))
    let Rec := (Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)
    let C₀ := 2*(C+5)
    ∃ rec : (Fin m → Ω) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin m => adj i (y' j))).card) ∧
        (∀ j : Fin m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))) × Finset (Fin m → Ω))),
      (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ Λ*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r)) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*r*Real.log r/((1/2:ℝ)*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-(1/2:ℝ)*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  sorry


theorem eventually_source_conditioning_dimension (b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ q z : ℝ,
      q ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      Real.exp ((1-b)*Real.log r) ≤ z →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      q+136*(r*Real.log r/z) ≤ Real.exp ((9/10:ℝ)*Real.log z) := by
  sorry


theorem eventually_source_uniform_conditioning_cost (b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ q z F : ℝ, 0 ≤ q →
      q ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      Real.exp ((1-b)*Real.log r) ≤ z →
      1 ≤ F → F^3 ≤ Real.log r →
      (200*(q+r*Real.log r/z+1))*F^2 ≤ Real.exp ((86/100:ℝ)*Real.log r) := by
  sorry


theorem source_uniform_reference_marginals {S W : Type*} [Fintype S]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W)
    (r E lam : ℝ) (ell k : ℕ) (hL : 1 ≤ Real.log r) (hlam : 0 ≤ lam)
    (hblock : 2*(2^k) ≤ ell/2) (hell : ell ≤ Fintype.card S)
    (hbudget : E+20*Real.log r ≤ lam*(ell:ℝ)/16)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^(2*2^k) ≤ Real.exp E)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ 1-lam/4) :
    (Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).Nonempty ∧
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧
    ∀ {P : Type*} [Fintype P] (p : P ↪ S), ell ≤ Fintype.card S-Fintype.card P →
    ∀ ω : ∀ a, X (p a),
      (1-4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, X (p a)):ℝ)) ≤
        (∑ c, if (fun a => c (p a))=ω then ν c else 0) ∧
      (∑ c, if (fun a => c (p a))=ω then ν c else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, X (p a)):ℝ)) := by
  sorry


theorem terminal_positive_restriction_sum {Ω : Type*} [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (T : Finset Ω) (f : Ω → ℝ) :
    (∑ x ∈ T.filter (fun x => 0 < w x), w x*f x) = ∑ x ∈ T, w x*f x := by
  sorry


theorem terminal_positive_restriction_law {Ω : Type*} [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (T : Finset Ω) (x : Ω) :
    (if x ∈ T.filter (fun x => 0 < w x) then
      w x/(∑ y ∈ T.filter (fun y => 0 < w y), w y) else 0) =
    (if x ∈ T then w x/(∑ y ∈ T, w y) else 0) := by
  sorry


theorem terminal_positive_restriction_atom {Ω A : Type*} [DecidableEq Ω] [DecidableEq A]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (T : Finset Ω) (f : Ω → A) (a : A) :
    (∑ x ∈ T.filter (fun x => 0 < w x), if f x=a then w x else 0) =
      ∑ x ∈ T, if f x=a then w x else 0 := by
  sorry


theorem terminal_positive_restriction_coordinates (m : ℕ) {Ω : Type*} [Fintype Ω]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (T : Finset (Fin m → Ω)) (ω : Fin m → Ω)
    (hω : ω ∈ T.filter (fun ω => 0 < ∏ j, μ j (ω j))) :
    ω ∈ T ∧ ∀ j, 0 < μ j (ω j) := by
  sorry


theorem eventually_uniform_canonical_cell_atoms (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ (i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q))
      (α : Module.Dual (ZMod 2) D)
      (L : Module.Dual (ZMod 2) (canonicalBankDirection G data.X)),
      let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
      (∑ x : Fin N, if traceLinearForm G (canonicalBankDirection G data.X) x=L then
        (if x ∈ T then 1/(T.card:ℝ) else 0) else 0) ≤ Real.exp (-(1/2:ℝ)*Real.log N) := by
  sorry


theorem eventually_uniform_canonical_reference_law (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
      (canonicalReferenceValid data).Nonempty ∧
      (∑ x, canonicalReferenceLaw data x)=1 ∧
      ∀ {P : Type} [Fintype P]
        (p : P ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
        scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card P →
      ∀ ω : ∀ a, canonicalMainCell data (p a),
        (1-4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, canonicalMainCell data (p a)):ℝ)) ≤
          (∑ x, if (fun a => x (p a))=ω then canonicalReferenceLaw data x else 0) ∧
        (∑ x, if (fun a => x (p a))=ω then canonicalReferenceLaw data x else 0) ≤
          (1+4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, canonicalMainCell data (p a)):ℝ)) := by
  sorry


theorem exists_uniform_canonical_reserve_data (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ Z₀ : ℝ, 16 ≤ C₁ ∧ 0 < Z₀ ∧
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
      Z₀ ≤ Real.log N → 1 ≤ F → F^3 ≤ Real.log (Real.log N) →
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (r : ℝ) (t h M : ℕ) (pattern : SourceReservePattern r t h M) (b : ℝ),
      4 ≤ r → r ≤ h → ((t+h:ℕ):ℝ) ≤ 3*r → b ≤ 1/10000 →
      Real.exp ((1-b)*Real.log r) ≤ Real.log N →
      Nonempty (CanonicalReserveData G pattern c₀ C₁ κ F) := by
  sorry


theorem eventually_uniform_canonical_trace_moments (c₀ C₁ b κ ε : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∃ k : ℕ, ∃ E : ℝ, 0 ≤ E ∧ (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
      2*(2^k) ≤ scales.ell/2 ∧
      Real.sqrt r+(E+Real.log r)/(c₀/F) ≤ ε*(scales.ell:ℝ) ∧
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q),
    ∀ α : Module.Dual (ZMod 2) D,
      let raw := canonicalBankRaw G data.X data.a data.ha
      let T := traceCell raw (data.B i) D α
      ∃ v₀ ∈ T,
        |(Fintype.card D:ℝ)*T.card/(data.B i).card-1| ≤
          Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2) ∧
        affineSpan (ZMod 2) (raw '' (T:Set (Fin N)))=
          AffineSubspace.mk' (raw v₀) D.dualCoannihilator ∧
        (∀ L, (∀ h : D, L+h.val ∉ data.S) →
          |binaryFourier raw T L| ≤ Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)) ∧
        ∃ u : Fin N → D.dualCoannihilator,
          (∀ x ∈ T, (u x:canonicalBankDirection G data.X)=raw x-raw v₀) ∧
          (∀ L : Module.Dual (ZMod 2) D.dualCoannihilator, L ≠ 0 →
            |binaryFourier u T L| ≤ 1-(c₀/F)/4) ∧
          (∑ L : Module.Dual (ZMod 2) D.dualCoannihilator,
            |binaryFourier u T L|^(2*2^k)) ≤ Real.exp E := by
  sorry


theorem exists_uniform_source_construction (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ b c Z₀ : ℝ, 16 ≤ C₁ ∧ 0 < b ∧ b < 1/10000 ∧
      3*b ≤ (c₀/240000)/4 ∧ 0 < c ∧ c ≤ 1/4 ∧ 0 < Z₀ ∧
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
      Z₀ ≤ Real.log N → 1 ≤ F → F^3 ≤ c^3*Real.log (Real.log N) →
      (binaryRank G:ℝ) ≤ Real.log N*F →
      (reg G:ℝ) ≤ Real.exp ((1+b/F)*Real.log (Real.log N)) →
      ∃ scales : SourceScales (reg G) (Real.log N) F c₀ C₁ b (c₀/240000),
      ∃ pattern : SourceReservePattern (reg G) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget (reg G) scales.g scales.m),
        Nonempty (CanonicalReserveData G pattern c₀ C₁ κ F) := by
  sorry


theorem exists_uniform_source_scales (c₀ C τ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC : 16 ≤ C) (hτ : 0 < τ) :
    ∃ b c : ℝ, 0 < b ∧ b < 1/10000 ∧ 3*b ≤ τ/4 ∧
      0 < c ∧ c ≤ 1/4 ∧ 16*C*c^3 ≤ τ ∧ 2*c^3 ≤ 1 ∧
      ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ z → 1 ≤ F →
        F^3 ≤ c^3*Real.log z → r ≤ Real.exp ((1+b/F)*Real.log z) → z ≤ 2*r →
        Nonempty (SourceScales r z F c₀ C b τ) := by
  sorry

theorem eventually_uniform_canonical_ambient_marginals (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {P : Type} [Fintype P]
      (p : P ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card P →
    ∀ ω : P → Fin N,
      (1-4*Real.exp (-20*Real.log r))*(∏ a, if ω a ∈ canonicalMainCell data (p a) then
        (1:ℝ)/(canonicalMainCell data (p a)).card else 0) ≤
        (∑ x, if (fun a => (x (p a)).val)=ω then canonicalReferenceLaw data x else 0) ∧
      (∑ x, if (fun a => (x (p a)).val)=ω then canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*(∏ a, if ω a ∈ canonicalMainCell data (p a) then
          (1:ℝ)/(canonicalMainCell data (p a)).card else 0) := by
  sorry


theorem eventually_uniform_canonical_ambient_star_marginals (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {I : Type} [Fintype I]
      (p : (Unit ⊕ I) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ I) →
    ∀ xy : Fin N × (I → Fin N),
      let product := (if xy.1 ∈ canonicalMainCell data (p (.inl ())) then
        (1:ℝ)/(canonicalMainCell data (p (.inl ()))).card else 0)*
        ∏ i, if xy.2 i ∈ canonicalMainCell data (p (.inr i)) then
          (1:ℝ)/(canonicalMainCell data (p (.inr i))).card else 0
      (1-4*Real.exp (-20*Real.log r))*product ≤
        (∑ x, if ((x (p (.inl ()))).val,fun i => (x (p (.inr i))).val)=xy then
          canonicalReferenceLaw data x else 0) ∧
      (∑ x, if ((x (p (.inl ()))).val,fun i => (x (p (.inr i))).val)=xy then
          canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*product := by
  sorry


theorem canonical_trace_cell_neighbor_fraction {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
    (i : ((Fin t ⊕ Fin h) ⊕ pattern.Q)) (α : Module.Dual (ZMod 2) D)
    (v : Fin N) (δ : ℝ)
    (hT : (traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α).Nonempty)
    (hFourier : |binaryFourier (canonicalBankRaw G data.X data.a data.ha)
      (traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α)
      (traceLinearForm G (canonicalBankDirection G data.X) v)| ≤ δ) :
    let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
    |(((T.filter (fun y => G.Adj v y)).card:ℝ)/T.card)-1/2| ≤ δ/2 := by
  sorry


theorem canonical_physical_reserve_degree_decomposition {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (x : canonicalReferenceConfigurations data) (s : pattern.R → pattern.Q) :
    (∀ a : pattern.R,
      (G.comap (Sum.elim (fun p => (x p).val) (fun a => data.reserve (s a)))).degree (.inr a)=
        (pattern.H.comap (Sum.map id s)).degree (.inr a)) ∧
    ∀ p : Fin t ⊕ Fin h,
      (G.comap (Sum.elim (fun p => (x p).val) (fun a => data.reserve (s a)))).degree (.inl p)=
        (G.comap (fun p => (x p).val)).degree p+(pattern.H.comap (Sum.map id s)).degree (.inl p) := by
  sorry


theorem uniform_star_density_of_coordinate_marginal {S I : Type*}
    [Fintype S] [Fintype I] [DecidableEq I]
    (X : S → Type*) [∀ s, Fintype (X s)] (ν : (∀ s, X s) → ℝ)
    (p : (Unit ⊕ I) ↪ S) (ρ : ℝ)
    (hpoint : ∀ ω : ∀ a : Unit ⊕ I, X (p a),
      (1-ρ)*(1/(Fintype.card (∀ a : Unit ⊕ I, X (p a)):ℝ)) ≤
        (∑ c, if (fun a => c (p a))=ω then ν c else 0) ∧
      (∑ c, if (fun a => c (p a))=ω then ν c else 0) ≤
        (1+ρ)*(1/(Fintype.card (∀ a : Unit ⊕ I, X (p a)):ℝ))) :
    ∀ xy : X (p (.inl ())) × (∀ i, X (p (.inr i))),
      (1-ρ)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) ≤
        (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ∧
      (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ≤
        (1+ρ)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
          ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) := by
  sorry


theorem eventually_uniform_canonical_star_marginals (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (p : (Unit ⊕ I) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ I) →
    ∀ xy : canonicalMainCell data (p (.inl ())) × (∀ i, canonicalMainCell data (p (.inr i))),
      (1-4*Real.exp (-20*Real.log r))*((1/(Fintype.card (canonicalMainCell data (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (canonicalMainCell data (p (.inr i))):ℝ))) ≤
        (∑ x, if (x (p (.inl ())),fun i => x (p (.inr i)))=xy then canonicalReferenceLaw data x else 0) ∧
      (∑ x, if (x (p (.inl ())),fun i => x (p (.inr i)))=xy then canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*((1/(Fintype.card (canonicalMainCell data (p (.inl ()))):ℝ))*
          ∏ i, (1/(Fintype.card (canonicalMainCell data (p (.inr i))):ℝ))) := by
  sorry


theorem dependent_star_density_of_coordinate_marginal {C I Ω : Type*}
    [Fintype C] [Fintype I]
    (μ : Unit ⊕ I → Ω → ℝ) (ν : C → ℝ) (f : C → Unit ⊕ I → Ω) (ρ : ℝ)
    (hpoint : ∀ ω : Unit ⊕ I → Ω,
      (1-ρ)*(∏ a, μ a (ω a)) ≤ (∑ c, if f c=ω then ν c else 0) ∧
      (∑ c, if f c=ω then ν c else 0) ≤ (1+ρ)*(∏ a, μ a (ω a))) :
    ∀ xy : Ω × (I → Ω),
      (1-ρ)*(μ (.inl ()) xy.1*∏ i, μ (.inr i) (xy.2 i)) ≤
        (∑ c, if (f c (.inl ()),fun i => f c (.inr i))=xy then ν c else 0) ∧
      (∑ c, if (f c (.inl ()),fun i => f c (.inr i))=xy then ν c else 0) ≤
        (1+ρ)*(μ (.inl ()) xy.1*∏ i, μ (.inr i) (xy.2 i)) := by
  sorry


theorem finite_graph_degree_two_star_blocks {S I J : Type*}
    [Fintype S] [Fintype I] [Fintype J]
    (G : SimpleGraph S) (e : Unit ⊕ (I ⊕ J) ≃ S) (a : S) (ha : e (.inl ())=a) :
    (G.degree a:ℝ)=(∑ i, if G.Adj a (e (.inr (.inl i))) then (1:ℝ) else 0)+
      (∑ j, if G.Adj a (e (.inr (.inr j))) then (1:ℝ) else 0) := by
  sorry


theorem eventually_protected_spectrum_exception_budget :
    ∀ᶠ z : ℝ in atTop, ∀ n s κ : ℝ,
      n ≤ Real.exp ((9/10:ℝ)*Real.log z) →
      s ≤ Real.exp (κ*z) → κ ≤ 1/10 →
      Real.exp (n*Real.log 2)*s*Real.exp (-(1/2:ℝ)*z) ≤ Real.exp (-z/4) := by
  sorry


theorem eventually_source_reference_error_scales :
    ∀ᶠ r : ℝ in atTop, ∀ θ z : ℝ,
      Real.exp ((94/100:ℝ)*Real.log r) ≤ θ →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      2 ≤ Real.log r ∧
      Real.exp (-θ/2)/2 ≤ Real.exp (-20*Real.log r) ∧
      Real.exp (-z/4) ≤ Real.exp (-20*Real.log r) ∧
      4*Real.exp (-20*Real.log r) ≤ 1 := by
  sorry


theorem source_degree_mean_error_le_one (r δ n : ℝ) (hr : 0 < r)
    (hL : 1 ≤ Real.log r) (hn : n ≤ 3*r) (hδ : 0 ≤ δ)
    (hδr : δ ≤ Real.exp (-20*Real.log r)) : n*δ ≤ 1 := by
  sorry


theorem source_small_block_degree_tail_budget (r δ η : ℝ) (n : ℕ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hn : 0 < n) (hnr : (n:ℝ) ≤ 3*r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ Real.exp (-20*Real.log r))
    (hη : η ≤ Real.exp (-20*Real.log r)) :
    8*Real.sqrt ((n:ℝ)*Real.log r)+(n:ℝ)*δ ≤ 9*Real.sqrt ((n:ℝ)*Real.log r) ∧
      2*(η+2*Real.exp (-(8*Real.sqrt ((n:ℝ)*Real.log r))^2/(4*(n:ℝ)))) ≤
        6*Real.exp (-10*Real.log r) := by
  sorry


theorem eventually_uniform_canonical_concrete_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (p : (Unit ⊕ I) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ I) →
      (Fintype.card I:ℝ) ≤ 3*r →
      let deviation := fun x : canonicalReferenceConfigurations data =>
        |(∑ i, if G.Adj (x (p (.inl ()))).val (x (p (.inr i))).val then (1:ℝ) else 0)-
          (Fintype.card I:ℝ)/2|
      (∑ x, if 17*Real.sqrt (r*Real.log r) ≤ deviation x then canonicalReferenceLaw data x else 0) ≤
        6*Real.exp (-20*Real.log r) ∧
      (∑ x, if 9*Real.sqrt ((Fintype.card I:ℝ)*Real.log r) ≤ deviation x then canonicalReferenceLaw data x else 0) ≤
        6*Real.exp (-10*Real.log r) := by
  sorry


theorem eventually_uniform_canonical_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (p : (Unit ⊕ I) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Unit ⊕ I) →
    ∀ ε : ℝ, 0 ≤ ε →
      (∑ x, if ε+(Fintype.card I:ℝ)*(Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2) ≤
        |(∑ i, if G.Adj (x (p (.inl ()))).val (x (p (.inr i))).val then (1:ℝ) else 0)-
          (Fintype.card I:ℝ)/2| then canonicalReferenceLaw data x else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*(Real.exp (-Real.log N/4)+
          2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  sorry


theorem eventually_uniform_canonical_main_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (a : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) (q d : ℝ),
      |((((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ)-1)/2+q-d)| ≤ 3 →
      (∑ x : canonicalReferenceConfigurations data, if 20*Real.sqrt (r*Real.log r) ≤
        |((G.comap (fun p => (x p).val)).degree a:ℝ)+q-d| then canonicalReferenceLaw data x else 0) ≤
        12*Real.exp (-10*Real.log r) := by
  sorry


theorem eventually_uniform_canonical_neighbor_means (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ (i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q))
      (α : Module.Dual (ZMod 2) D) (v : Fin N),
      traceLinearForm G (canonicalBankDirection G data.X) v ∉ (D:Set _).toFinset+data.S →
      let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
      |(((T.filter (fun y => G.Adj v y)).card:ℝ)/T.card)-1/2| ≤
        Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2 := by
  sorry


theorem eventually_uniform_canonical_ordinary_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ o : Fin (scales.g*scales.ell),
      (∑ x : canonicalReferenceConfigurations data, if 20*Real.sqrt (r*Real.log r) ≤
        |((G.comap (Sum.elim (fun p => (x p).val)
          (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ)-
            pattern.target| then canonicalReferenceLaw data x else 0) ≤
        12*Real.exp (-10*Real.log r) := by
  sorry


theorem eventually_uniform_canonical_spectral_exceptions (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ (i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q))
      (α : Module.Dual (ZMod 2) D),
      let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
      (∑ x : Fin N, if traceLinearForm G (canonicalBankDirection G data.X) x ∈
        (D:Set _).toFinset+data.S then (if x ∈ T then 1/(T.card:ℝ) else 0) else 0) ≤
        Real.exp (-Real.log N/4) := by
  sorry


theorem uniform_subtype_exposure_density {C P Ω : Type*}
    [Fintype C] [Fintype P] [DecidableEq Ω]
    (T : P → Finset Ω) (ν : C → ℝ) (f : C → P → Ω)
    (hf : ∀ c p, f c p ∈ T p) (ρ : ℝ)
    (hpoint : ∀ ω : ∀ p, T p,
      (1-ρ)*(1/(Fintype.card (∀ p, T p):ℝ)) ≤
        (∑ c, if (fun p => (⟨f c p,hf c p⟩:T p))=ω then ν c else 0) ∧
      (∑ c, if (fun p => (⟨f c p,hf c p⟩:T p))=ω then ν c else 0) ≤
        (1+ρ)*(1/(Fintype.card (∀ p, T p):ℝ))) :
    ∀ ω : P → Ω,
      (1-ρ)*(∏ p, if ω p ∈ T p then (1:ℝ)/(T p).card else 0) ≤
        (∑ c, if f c=ω then ν c else 0) ∧
      (∑ c, if f c=ω then ν c else 0) ≤
        (1+ρ)*(∏ p, if ω p ∈ T p then (1:ℝ)/(T p).card else 0) := by
  sorry

theorem eventually_canonical_disjoint_edge_covariance (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ a b c d : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      |(∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0)*
          (if G.Adj (x c).val (x d).val then 1 else 0))-
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0))*
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x c).val (x d).val then 1 else 0))| ≤ 1/r^6 := by
  sorry


theorem eventually_canonical_edge_mean (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ a b : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell), a ≠ b →
      |(∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0))-1/2| ≤
        6*Real.exp (-20*Real.log r) := by
  sorry


theorem eventually_canonical_exterior_packet_discard (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {E : Type} [Fintype E]
      (p : (Fin scales.m ⊕ E) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Fin scales.m ⊕ E) →
    ∀ (bad : (Fin scales.m → Fin N) → (E → Fin N) → Prop) (δ : ℝ),
      (∀ η : E → Fin N,
        (∑ ω : Fin scales.m → Fin N, if bad ω η then
          (∏ j, if ω j ∈ canonicalMainCell data (p (.inl j)) then
            (1:ℝ)/(canonicalMainCell data (p (.inl j))).card else 0) else 0) ≤ δ) →
      (∑ x : canonicalReferenceConfigurations data,
        if bad (fun j => (x (p (.inl j))).val) (fun i => (x (p (.inr i))).val)
        then canonicalReferenceLaw data x else 0) ≤ 2*δ := by
  sorry


theorem eventually_canonical_group_defect_concentration (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ S : Fin scales.g → Finset (Fin (scales.g*scales.ell)),
      (∀ j, (S j).card ≤ scales.ell) →
      (∑ x : canonicalReferenceConfigurations data, if ∃ j : Fin scales.g, 40*r*Real.sqrt (Real.log r) ≤
        |Finset.sum (S j) (fun o : Fin (scales.g*scales.ell) => (pattern.target:ℝ)-
          ((G.comap (Sum.elim
            (fun p : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell) => (x p).val)
            (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ))|
        then canonicalReferenceLaw data x else 0) ≤ 1/(2*Real.log r) := by
  sorry


theorem eventually_canonical_group_degree_variance (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ S : Finset (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)),
      (∑ x, canonicalReferenceLaw data x*((∑ p ∈ S, ((G.comap (fun p => (x p).val)).degree p:ℝ))-
        (∑ y, canonicalReferenceLaw data y*(∑ p ∈ S, ((G.comap (fun p => (y p).val)).degree p:ℝ))))^2) ≤
        2*(S.card:ℝ)*(scales.g*scales.m+scales.g*scales.ell:ℕ)+
          ((S.card:ℝ)*(scales.g*scales.m+scales.g*scales.ell:ℕ))^2*(1/r^6) := by
  sorry


theorem eventually_canonical_ordinary_degree_mean (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ o : Fin (scales.g*scales.ell),
      |(∑ x, canonicalReferenceLaw data x*
        ((G.comap (Sum.elim (fun p => (x p).val)
          (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ))-
            pattern.target| ≤ 4 := by
  sorry


theorem canonical_reference_role_split {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    {A B : Type*} [Fintype A] [Fintype B]
    (e : A ⊕ B ≃ (Fin t ⊕ Fin h)) :
    ∃ split : canonicalReferenceConfigurations data ≃
        ((∀ a : A, canonicalMainCell data (e (.inl a))) ×
         (∀ b : B, canonicalMainCell data (e (.inr b)))),
      (∀ x a, (split x).1 a=x (e (.inl a))) ∧
      (∀ x b, (split x).2 b=x (e (.inr b))) ∧
      ∀ y, canonicalReferenceLaw data (split.symm y)=
        if (∑ a, vertexLabel G (y.1 a).val)+(∑ b, vertexLabel G (y.2 b).val)=
            -(∑ q : pattern.R, vertexLabel G (data.reserve (pattern.baseline q)))
        then 1/((canonicalReferenceValid data).card:ℝ) else 0 := by
  sorry


theorem eventually_canonical_shared_edge_covariance (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ a b c : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell),
      a ≠ b → a ≠ c → b ≠ c →
      |(∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0)*
          (if G.Adj (x a).val (x c).val then 1 else 0))-
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x b).val then 1 else 0))*
        (∑ x, canonicalReferenceLaw data x*(if G.Adj (x a).val (x c).val then 1 else 0))| ≤ 1/r^6 := by
  sorry


theorem eventually_canonical_supported_terminal_family (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/100) :
    ∀ᶠ r₀ : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F₀ : ℝ)
      (scales : SourceScales (r₀:ℝ) (Real.log N) F₀ c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern (r₀:ℝ) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r₀ scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F₀),
      (binaryRank G:ℝ) ≤ Real.log N*F₀ → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (p : Fin scales.m → (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)))
      (H : ℕ), H ≤ scales.g*scales.ell → ∀ (outside : Fin H → Fin N)
      (parity : (Fin scales.m → Fin N) → Fin scales.m → ZMod 2),
    let U := canonicalBankDirection G data.X
    let E := Module.Dual (ZMod 2) U
    ∀ [Fintype E],
    let D₀ := canonicalReserveSpan G data.X data.reserve
    let μ := fun (j : Fin scales.m) (x : Fin N) =>
      if x ∈ canonicalMainCell data (p j) then (1:ℝ)/(canonicalMainCell data (p j)).card else 0
    let f := fun (_ : Fin scales.m) (x : Fin N) => (traceLinearForm G U x,traceConstant G data.a x)
    let label := vertexLabel G
    let adj := fun (i : Fin H) (x : Fin N) => G.Adj (outside i) x
    let ν := fun ω : Fin scales.m → Fin N => ∏ j, μ j (ω j)
    ∃ F : (Fin scales.m → Fin N) → (Fin scales.m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2),
      (∀ ω c, F ω c=∑ j, c j • f j (ω j)) ∧
    letI : DecidableEq (E × ZMod 2) := Classical.decEq _
    let A := Finset.univ.filter (fun ω : Fin scales.m → (Fin N) =>
      (0 < ∏ j, μ j (ω j)) ∧ (∀ c : Fin scales.m → ZMod 2, c ≠ 0 →
      (∑ j, c j • (f j (ω j)).1) ∉ (D₀:Set E).toFinset+data.S+data.S))
    let Rec := (Fin H → Fin (scales.m+1)) × (Fin scales.m → Fin (H+1)) × (LabelSpace G) × (Fin scales.m → ZMod 2)
    let C₀ := 2*((2:ℝ)+5)
    ∃ rec : (Fin scales.m → (Fin N)) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin scales.m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin scales.m => adj i (y' j))).card) ∧
        (∀ j : Fin scales.m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin scales.m → (Fin N)))
      (L : Rec → List ((Submodule (ZMod 2) (Fin scales.m → ZMod 2) ×
        ((Fin scales.m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))) × Finset (Fin scales.m → (Fin N)))),
      (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ (1:ℝ)*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log (r₀:ℝ))) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*(r₀:ℝ)*Real.log (r₀:ℝ)/((1/2:ℝ)*Real.log N) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-(1/2:ℝ)*Real.log N/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*(r₀:ℝ)*Real.log (r₀:ℝ)) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  sorry


theorem finite_coordinate_density_equiv {C P Ω A : Type*}
    [Fintype C] [Fintype P] [DecidableEq Ω] [DecidableEq A]
    (μ : P → Ω → ℝ) (ν : C → ℝ) (f : C → P → Ω) (ρ : ℝ)
    (hpoint : ∀ ω : P → Ω,
      (1-ρ)*(∏ p, μ p (ω p)) ≤ (∑ c, if f c=ω then ν c else 0) ∧
      (∑ c, if f c=ω then ν c else 0) ≤ (1+ρ)*(∏ p, μ p (ω p)))
    (e : (P → Ω) ≃ A) (a : A) :
    |(∑ c, if e (f c)=a then ν c else 0)-(∏ p, μ p (e.symm a p))| ≤
      ρ*(∏ p, μ p (e.symm a p)) := by
  sorry


theorem finite_expectation_const_sub {C : Type*} [Fintype C]
    (μ : C → ℝ) (hmass : ∑ c, μ c=1) (Y : C → ℝ) (d : ℝ) :
    (∑ c, μ c*(d-Y c))=d-∑ c, μ c*Y c := by
  sorry


theorem finite_sum_defect_mean_bound {C I : Type*} [Fintype C]
    (μ : C → ℝ) (hmass : ∑ c, μ c=1) (Y : I → C → ℝ) (d : I → ℝ)
    (S : Finset I) (B : ℝ) (hmean : ∀ i ∈ S, |(∑ c, μ c*Y i c)-d i| ≤ B) :
    |(∑ c, μ c*(∑ i ∈ S, (d i-Y i c)))| ≤ (S.card:ℝ)*B := by
  sorry


theorem finite_variance_const_sub {C : Type*} [Fintype C]
    (μ : C → ℝ) (hmass : ∑ c, μ c=1) (Y : C → ℝ) (d : ℝ) :
    (∑ c, μ c*((d-Y c)-(∑ x, μ x*(d-Y x)))^2)=
      ∑ c, μ c*(Y c-(∑ x, μ x*Y x))^2 := by
  sorry


theorem finite_graph_degree_mean_error {C I : Type*} [Fintype C] [Fintype I] [DecidableEq I]
    (μ : C → ℝ) (G : C → SimpleGraph I) (ε : ℝ)
    (hedge : ∀ a b, a ≠ b →
      |(∑ c, μ c*(if (G c).Adj a b then 1 else 0))-1/2| ≤ ε) (a : I) :
    |(∑ c, μ c*((G c).degree a:ℝ))-((Fintype.card I:ℝ)-1)/2| ≤
      ((Fintype.card I:ℝ)-1)*ε := by
  sorry


theorem eventually_source_packet_generic_budgets (κ : ℝ) (hκ : κ ≤ 1/100) :
    ∀ᶠ r : ℝ in atTop, ∀ m q z : ℝ,
      m ≤ Real.exp ((51/100:ℝ)*Real.log r) →
      q ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      m*Real.log 2+q*Real.log 2+2*κ*z ≤ z/4 ∧
      10*Real.log r ≤ (1/2:ℝ)*z/4 := by
  sorry

theorem exists_uniform_canonical_packet_replacement (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10000) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales (R:ℝ) (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern (R:ℝ) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget R scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    let I := Fin (scales.ell/2) ⊕ Fin (scales.ell-scales.ell/2)
    ∀ (Exterior : Type) [Fintype Exterior]
      (frame : I ⊕ (Fin scales.m ⊕ Exterior) ≃
        (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)))
      (H : ℕ), H ≤ scales.g*scales.ell → ∀ (outsideOrdinary : Fin H → Exterior),
    let packet := fun j : Fin scales.m => frame (.inr (.inl j))
    let ordinary := fun i : I => frame (.inl i)
    let exterior := fun a : Exterior => frame (.inr (.inr a))
    let Good := fun x : canonicalReferenceConfigurations data =>
      ∃ J : Finset (Fin scales.m),
        (J.card:ℝ) ≤ A*((R:ℝ)*Real.log R/Real.log N+Real.log R)^2 ∧
        (J.card:ℝ) ≤ (scales.m:ℝ)/24 ∧
        ∀ w : I → Fin (scales.m+1),
          (∀ i, (scales.m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*scales.m/3) →
          (∀ i, (∑ j, G.adjMatrix (ZMod 2) (x (packet j)).val (x (ordinary i)).val)=
            ((w i:ℕ):ZMod 2)) →
          ∃ ω : ∀ j : Fin scales.m, canonicalMainCell data (packet j),
            (∀ i j, j ∈ J → G.adjMatrix (ZMod 2) (ω j).val (x (ordinary i)).val=
              G.adjMatrix (ZMod 2) (x (packet j)).val (x (ordinary i)).val) ∧
            (∀ i, (Finset.univ.filter (fun j => G.Adj (ω j).val (x (ordinary i)).val)).card=(w i:ℕ)) ∧
            (∀ a : Fin H,
              (Finset.univ.filter (fun j : Fin scales.m =>
                G.Adj (x (exterior (outsideOrdinary a))).val (ω j).val)).card=
              (Finset.univ.filter (fun j : Fin scales.m =>
                G.Adj (x (exterior (outsideOrdinary a))).val (x (packet j)).val)).card) ∧
            (∀ j : Fin scales.m,
              (Finset.univ.filter (fun a : Fin H =>
                G.Adj (x (exterior (outsideOrdinary a))).val (ω j).val)).card=
              (Finset.univ.filter (fun a : Fin H =>
                G.Adj (x (exterior (outsideOrdinary a))).val (x (packet j)).val)).card) ∧
            (∑ j, vertexLabel G (ω j).val)=(∑ j, vertexLabel G (x (packet j)).val) ∧
            ∀ j : {j : Fin scales.m // j ∉ J},
              |(∑ i : I, if G.Adj (ω j.val).val (x (ordinary i)).val then (1:ℝ) else 0)-
                (∑ i : I,
                  (((w i:ℕ)-(J.filter (fun k =>
                    G.Adj (x (packet k)).val (x (ordinary i)).val)).card:ℕ):ℝ)/
                    Fintype.card {j : Fin scales.m // j ∉ J})| <
                      9*Real.sqrt ((scales.ell:ℝ)*Real.log R)
    (∑ x : canonicalReferenceConfigurations data, if ¬Good x then canonicalReferenceLaw data x else 0) ≤
      2*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R))+
        Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/32) := by
  sorry


theorem eventually_canonical_source_regular_extraction (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10000) :
    ∀ᶠ R : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales (R:ℝ) (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern (R:ℝ) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget R scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
      scales.g*scales.ell ≤ reg G := by
  sorry


theorem uniform_binary_rank_bound :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound binaryRank b c := by
  sorry


theorem fixed_binary_rank_bound :
    ∃ b : ℝ, 0 < b ∧ ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (binaryRank G : ℝ) ≤ C * Real.log N →
          (Real.log N) ^ (1 + b / max 1 C) ≤ (reg G : ℝ) := by
  sorry


theorem critical_binary_rank_bound :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound binaryRank b c ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (binaryRank G : ℝ) ≤ c * Real.log N *
          (Real.log (Real.log N)) ^ (1 / 3 : ℝ) →
        Real.log N * Real.exp ((b / c) *
          (Real.log (Real.log N)) ^ (2 / 3 : ℝ)) ≤ (reg G : ℝ) := by
  sorry


theorem uniform_minimum_binary_rank_bound :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound minimumBinaryRank b c := by
  sorry

theorem minimum_binary_rank_consequences :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ UniformBound minimumBinaryRank b c ∧
      (∀ C : ℝ, 0 < C → ∃ N₀ : ℕ,
        ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
          (minimumBinaryRank G:ℝ) ≤ C*Real.log N →
          (Real.log N)^(1+b/max 1 C) < (reg G:ℝ)) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ G : SimpleGraph (Fin N),
        (minimumBinaryRank G:ℝ) ≤ c*Real.log N*(Real.log (Real.log N))^(1/3:ℝ) →
        Real.log N*Real.exp ((b/c)*(Real.log (Real.log N))^(2/3:ℝ)) < (reg G:ℝ) := by
  sorry

end BinaryAdjacencyRank
