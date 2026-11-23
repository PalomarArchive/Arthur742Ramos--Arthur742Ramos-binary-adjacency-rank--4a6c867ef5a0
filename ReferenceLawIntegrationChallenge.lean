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

end BinaryAdjacencyRank
