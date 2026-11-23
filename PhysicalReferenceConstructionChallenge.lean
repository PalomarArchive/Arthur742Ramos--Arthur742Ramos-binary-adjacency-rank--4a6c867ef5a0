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

end BinaryAdjacencyRank
