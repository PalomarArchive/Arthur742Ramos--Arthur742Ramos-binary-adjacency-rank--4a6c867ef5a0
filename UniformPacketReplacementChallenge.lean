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

end BinaryAdjacencyRank
