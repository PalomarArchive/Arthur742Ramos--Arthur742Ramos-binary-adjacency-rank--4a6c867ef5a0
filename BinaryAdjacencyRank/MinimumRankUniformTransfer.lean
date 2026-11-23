module

public import BinaryAdjacencyRank.MinimumRankTransferParameters
public import BinaryAdjacencyRank.GraphRestrictions
public import BinaryAdjacencyRank.SparseErrors
public import BinaryAdjacencyRank.RootRankRegime

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The minimum-rank corollary follows with b/4,c/4 from the uniform
adjacency-rank theorem. Its proof includes the finite-set relabeling and
all logarithmic cutoff and strict exponent comparisons. -/
theorem minimum_rank_bound_of_uniform (b c : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (h : UniformBound binaryRank b c) :
    UniformBound minimumBinaryRank (b / 4) (c / 4) := by
  obtain ⟨N₀, hN₀⟩ := h
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (ht.eventually_ge_atTop
    (max 4 (Real.exp (16 * Real.log 2 / b + 1)))).exists_forall_of_atTop
  refine ⟨max (2 * N₀) N₁, ?_⟩
  intro N hN G hcut
  let z := Real.log (N : ℝ)
  let F := rankFactor N (minimumBinaryRank G)
  have hzlarge := hN₁ N ((le_max_right _ _).trans hN)
  have hz : 4 ≤ z := (le_max_left _ _).trans hzlarge
  have hzpos : 0 < z := by linarith only [hz]
  have hNnat : 0 < N := by
    by_contra hn
    have hzero : N = 0 := by omega
    subst N
    norm_num [z] at hz
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNnat
  have hlog : 16 * Real.log 2 / b < Real.log z := by
    have hh := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hzlarge)
    rw [Real.log_exp] at hh
    linarith only [hh]
  have hF : 1 ≤ F := one_le_rankFactor _ _
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hFcube : F ^ 3 ≤ Real.log z := cubic_regime_of_small_root_cutoff F (c / 4) z
    hFpos.le (by positivity) (by linarith only [hc₁]) (by linarith only [hz]) hcut
  have hFz : F ≤ z := by
    have hh : F ≤ F ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
    exact (hh.trans hFcube).trans (by linarith only [Real.log_le_sub_one_of_pos hzpos])
  obtain ⟨s, hsize, hrank⟩ := minimum_binary_rank_reduction G
  have hspos : 0 < s.card := by
    have hNnat : 0 < N := by exact_mod_cast hNpos
    omega
  let e : Fin s.card ≃ {x // x ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let ι : Fin s.card → Fin N := fun i => (e i).val
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hmN : s.card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ s)
  have hmp : (0 : ℝ) < s.card := by exact_mod_cast hspos
  let z' := Real.log (s.card : ℝ)
  have hz'upper : z' ≤ z := Real.log_le_log hmp (by exact_mod_cast hmN)
  have hz'lower : z - Real.log 2 ≤ z' := by
    have hh : (N : ℝ) / 2 ≤ s.card := by
      have hh' : (N : ℝ) ≤ 2 * (s.card : ℝ) := by exact_mod_cast hsize
      linarith only [hh']
    rw [← Real.log_div hNpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hh
  obtain ⟨hz'one, _, _, _⟩ := half_order_log_stability z z' hz hz'lower hz'upper
  have hz'pos : 0 < z' := zero_lt_one.trans hz'one
  have hmin : (minimumBinaryRank G : ℝ) ≤ F * z := by
    have hh : (minimumBinaryRank G : ℝ) / z ≤ F := le_max_right _ _
    exact (div_le_iff₀ hzpos).mp hh
  have hN₀m : N₀ ≤ s.card := by
    have hh := (le_max_left (2 * N₀) N₁).trans hN
    omega
  have hFtransfer : ∀ H : SimpleGraph (Fin s.card), binaryRank H ≤ minimumBinaryRank G + 1 →
      rankFactor s.card (binaryRank H) ≤ 2 * F := by
    intro H hH
    apply max_le (by linarith only [hF])
    apply (div_le_iff₀ hz'pos).mpr
    have hlog2₁ : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hdelta : 1 ≤ 2 * z' - z := by linarith only [hz'lower, hz, hlog2₁]
    have hprod : 1 ≤ F * (2 * z' - z) := by
      have hh := mul_le_mul hF hdelta (by norm_num : (0 : ℝ) ≤ 1) hFpos.le
      simpa only [one_mul] using hh
    have hHR : (binaryRank H : ℝ) ≤ minimumBinaryRank G + 1 := by exact_mod_cast hH
    nlinarith only [hHR, hmin, hprod]
  have happly : ∀ H : SimpleGraph (Fin s.card), binaryRank H ≤ minimumBinaryRank G + 1 →
      reg H ≤ reg G → z ^ (1 + (b / 4) / F) < (reg G : ℝ) := by
    intro H hH hreg
    have hF' : 1 ≤ rankFactor s.card (binaryRank H) := one_le_rankFactor _ _
    obtain ⟨hcut', hpower⟩ := minimum_rank_transfer_parameters z z' b c F
      (rankFactor s.card (binaryRank H)) hz hb hb₁ hc hlog hF hFz hF' (hFtransfer H hH)
      hz'lower hz'upper hcut
    have hout := hN₀ s.card hN₀m H hcut'
    exact (hpower.trans hout).trans_le (by exact_mod_cast hreg)
  rcases hrank with hrank | hrank
  · exact happly (G.comap ι)
      (by rw [binaryRank_comap_eq_rankOn G s e]; exact hrank) (reg_comap_le G ι hι)
  · apply happly (Gᶜ.comap ι)
    · rw [binaryRank_comap_eq_rankOn Gᶜ s e]
      exact hrank
    · exact (reg_comap_le Gᶜ ι hι).trans (reg_compl G).le

end BinaryAdjacencyRank
