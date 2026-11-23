module
public import BinaryAdjacencyRank.PhysicalBinaryLaw
public import BinaryAdjacencyRank.WeightSphereGap
public import BinaryAdjacencyRank.GenericPacket
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The affine binary edge indicator has half-bias equal to half its
character magnitude; the affine constant only changes the unit sign. -/
theorem binary_affine_edge_mean_bias {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hmass : ∑ x, μ x = 1) (f : Ω → ZMod 2) (c : ZMod 2) :
    |(∑ x, μ x*(if f x+c = 1 then (1 : ℝ) else 0))-1/2| =
      (1/2 : ℝ)*|∑ x, μ x*binarySign (f x)| := by
  have hcases (a : ZMod 2) : a = 0 ∨ a = 1 := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · have hlt := ZMod.val_lt a
      have hn := (ZMod.val_ne_zero a).mpr ha
      exact Or.inr ((ZMod.val_eq_one (by norm_num) a).mp (by omega))
  have hbit (a : ZMod 2) : (if a = 1 then (1 : ℝ) else 0) = (1-binarySign a)/2 := by
    rcases hcases a with ha|ha <;> rw [ha] <;> norm_num [binarySign]
  have ht (x : Ω) : μ x*(if f x+c = 1 then (1 : ℝ) else 0) =
      μ x/2-(binarySign c/2)*(μ x*binarySign (f x)) := by
    rw [hbit,binarySign_add]
    ring
  simp_rw [ht]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,hmass]
  rw [show (1/2-(binarySign c/2)*(∑ x, μ x*binarySign (f x)))-1/2 =
    -(binarySign c/2)*(∑ x, μ x*binarySign (f x)) by ring]
  rw [abs_mul,abs_neg,abs_div,binarySign_abs]
  norm_num

/-- A physical row bank's Fourier bound gives its literal neighbor
fraction bound for every affine candidate form, retaining multiplicities. -/
theorem physical_affine_neighbor_fraction {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : Ω → V) (A : Finset Ω) (hA : A.Nonempty) (L : Module.Dual (ZMod 2) V)
    (c : ZMod 2) (δ : ℝ) (hfourier : |binaryFourier f A L| ≤ δ) :
    |(((A.filter (fun x => L (f x)+c = 1)).card : ℝ)/A.card)-1/2| ≤ δ/2 := by
  classical
  let μ : Ω → ℝ := fun x => if x ∈ A then 1/(A.card : ℝ) else 0
  have hevent : (∑ x, μ x*(if L (f x)+c = 1 then (1 : ℝ) else 0)) =
      ((A.filter (fun x => L (f x)+c = 1)).card : ℝ)/A.card := by
    simp only [mul_ite,mul_one,mul_zero]
    exact uniform_bank_event_mass A (fun x => L (f x)+c = 1)
  have hchar : (∑ x, μ x*binarySign (L (f x))) = binaryFourier f A L := by
    dsimp only [μ]
    simp only [ite_mul,zero_mul,one_div_mul_eq_div]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [← Finset.sum_div]
    rfl
  have hh := binary_affine_edge_mean_bias μ (uniform_bank_mass A hA) (fun x => L (f x)) c
  rw [hevent,hchar] at hh
  rw [hh]
  linarith only [hfourier]

/-- The exceptional candidate forms for one physical trace-cell spectrum
have at most 2^dim(D)|S| atoms, each with the given physical mass bound. -/
theorem protected_single_spectrum_exception_bound {Ω V : Type*} [Fintype Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (μ : Ω → ℝ) (L : Ω → V) (D : Submodule (ZMod 2) V) (S : Finset V)
    (p : ℝ) (hp : 0 ≤ p) (hatom : ∀ v, (∑ x, if L x = v then μ x else 0) ≤ p) :
    (∑ x, if L x ∈ (D : Set V).toFinset+S then μ x else 0) ≤
      ((2^Module.finrank (ZMod 2) D*S.card : ℕ) : ℝ)*p := by
  have hh := finite_image_event_mass_bound μ L ((D : Set V).toFinset+S) p hatom
  have hcard : ((D : Set V).toFinset+S).card ≤ 2^Module.finrank (ZMod 2) D*S.card := by
    have hD : (D : Set V).toFinset.card = 2^Module.finrank (ZMod 2) D := by
      rw [Set.toFinset_card]
      change Fintype.card D = 2^Module.finrank (ZMod 2) D
      rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    simpa only [hD] using Finset.card_add_le (s := (D : Set V).toFinset) (t := S)
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hp)
end BinaryAdjacencyRank
