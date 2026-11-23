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

end BinaryAdjacencyRank
