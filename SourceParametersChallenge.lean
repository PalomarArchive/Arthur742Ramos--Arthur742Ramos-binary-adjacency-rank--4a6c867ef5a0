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

end BinaryAdjacencyRank
