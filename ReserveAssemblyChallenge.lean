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

end BinaryAdjacencyRank
