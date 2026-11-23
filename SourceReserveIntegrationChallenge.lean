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

end BinaryAdjacencyRank
