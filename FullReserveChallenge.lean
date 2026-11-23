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

end BinaryAdjacencyRank
