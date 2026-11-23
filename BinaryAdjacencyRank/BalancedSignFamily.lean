module

public import BinaryAdjacencyRank.MatchingSignLaw
public import BinaryAdjacencyRank.FiniteNetSampling
public import BinaryAdjacencyRank.FiniteSphereNet
public import BinaryAdjacencyRank.FiniteNetUnionBudget
public import BinaryAdjacencyRank.SampledNetLowerBound

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite quantitative Lemma 6 on an explicitly even coordinate set.
One absolute constant bounds the family size linearly in the dimension,
and the absolute lower constant is 1/768. -/
theorem exists_linear_size_balanced_sign_family :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (J : ℕ) (v : Fin J → (Fin n × ZMod 2) → ℝ),
        0 < J ∧ (J : ℝ) ≤ C * (2 * n : ℕ) ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ y : Fin n × ZMod 2 → ℝ, (∑ i, y i) = 0 →
          (1 / 768 : ℝ) * J * Real.sqrt (∑ i, y i ^ 2) ≤
            ∑ j, |∑ i, v j i * y i| := by
  classical
  let L : ℝ := 16 * (Real.log (3 * Real.exp 1) + 1)
  let ε : ℝ := 1 / (1536 * (Real.sqrt L + 1))
  let B : ℝ := 1 + 2 / ε
  let C₀ : ℝ := 384 * (Real.log B + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hB : 1 ≤ B := by
    dsimp [B]
    have hh : 0 ≤ 2 / ε := by positivity
    linarith only [hh]
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hC : 0 < C₀ := by dsimp [C₀]; linarith only [hlogB]
  refine ⟨C₀ + 1, by linarith only [hC], ?_⟩
  intro n hn
  let I := Fin n × ZMod 2
  let Ω := Equiv.Perm I × (Fin n → ZMod 2)
  let d := 2 * n
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let J := ⌈C₀ * (d : ℝ)⌉₊
  have hJlower : C₀ * (d : ℝ) ≤ (J : ℝ) := Nat.le_ceil _
  have hJ : 0 < J := by
    have hh : 0 < (J : ℝ) := (mul_pos hC (by linarith only [hdR])).trans_le hJlower
    exact_mod_cast hh
  have hJupper : (J : ℝ) ≤ (C₀ + 1) * (d : ℝ) := by
    have hh := Nat.ceil_lt_add_one (mul_nonneg hC.le (by positivity : (0 : ℝ) ≤ d))
    change (J : ℝ) < C₀ * (d : ℝ) + 1 at hh
    nlinarith only [hh, hdR]
  let sumL : EuclideanSpace ℝ I →ₗ[ℝ] ℝ :=
    ∑ i : I, (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap
  have hsumL (x : EuclideanSpace ℝ I) : sumL x = ∑ i, x.ofLp i := by
    simp only [sumL, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_coe]
    rfl
  let E := sumL.ker
  have hdim : Module.finrank ℝ E ≤ d := by
    have hh := Submodule.finrank_le E
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, ZMod.card] at hh
    dsimp [d]
    omega
  obtain ⟨S, hSunit, hScard, hnet⟩ := exists_unit_sphere_net (E := E) ε hε
  have hScard' : (S.card : ℝ) ≤ B ^ d := hScard.trans
    (pow_le_pow_right₀ hB hdim)
  have hbudget : (S.card : ℝ) * (2 * Real.exp (-(J : ℝ) / 192)) < 1 := by
    calc
      _ ≤ B ^ d * (2 * Real.exp (-(J : ℝ) / 192)) :=
        mul_le_mul_of_nonneg_right hScard' (by positivity)
      _ < _ := finite_net_exponential_union_budget B hB d J hd hJlower
  obtain ⟨μ, v, hμ, hmass, hsign, hbalance, hlaw⟩ := exists_matching_sign_law n hn
  let ℓ : Ω → Module.Dual ℝ E := fun ω => ∑ i : I,
    (v ω i) • ((LinearMap.proj i).comp
      ((WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap.comp E.subtype))
  have hℓ (ω : Ω) (x : E) : ℓ ω x = ∑ i : I, v ω i * x.val.ofLp i := by
    simp only [ℓ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, smul_eq_mul]
    rfl
  have hzero (x : E) : (∑ i : I, x.val.ofLp i) = 0 := by
    have hh := x.property
    change sumL x.val = 0 at hh
    rwa [hsumL] at hh
  have hunit (x : E) (hx : ‖x‖ = 1) : (∑ i : I, x.val.ofLp i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    change ‖x‖ ^ 2 = 1
    rw [hx]
    norm_num
  have hsmall : ∀ x ∈ S, (1 / 48 : ℝ) ≤ ∑ ω : Ω, if 1 / 2 ≤ ℓ ω x ^ 2 then μ ω else 0 := by
    intro x hx
    simpa only [hℓ] using (hlaw x.val.ofLp (hunit x (hSunit x hx)) (hzero x)).1
  have hmgf : ∀ x ∈ S, ∀ t : ℝ, (∑ ω : Ω, μ ω * Real.exp (t * ℓ ω x)) ≤ Real.exp (t ^ 2) := by
    intro x hx t
    simpa only [hℓ] using (hlaw x.val.ofLp (hunit x (hSunit x hx)) (hzero x)).2 t
  obtain ⟨ω, hω⟩ := exists_empirical_sample_on_finite_family μ hμ hmass
    (fun x ω => ℓ ω x) S hsmall hmgf J hbudget
  let V : Fin J → I → ℝ := fun j => v (ω j)
  let rows : Fin J → Module.Dual ℝ E := fun j => ℓ (ω j)
  have hglobal : ∀ x : E, (1 / 768 : ℝ) * J * ‖x‖ ≤ ∑ j, |rows j x| :=
    sampled_net_absolute_lower_bound S hnet J hJ rows
      (fun x hx => (hω x hx).1) (fun x hx => (hω x hx).2)
  refine ⟨J, V, hJ, hJupper, (fun j i => hsign (ω j) i), (fun j => hbalance (ω j)), ?_⟩
  intro y hy
  let x : E := ⟨(WithLp.linearEquiv 2 ℝ (I → ℝ)).symm y, by
    apply LinearMap.mem_ker.mpr
    rw [hsumL]
    exact hy⟩
  have hcoord : ∀ i : I, x.val.ofLp i = y i := fun _ => rfl
  have hnorm : ‖x‖ = Real.sqrt (∑ i : I, y i ^ 2) := by
    have hh := EuclideanSpace.real_norm_sq_eq x.val
    change ‖x‖ ^ 2 = ∑ i : I, x.val.ofLp i ^ 2 at hh
    simp_rw [hcoord] at hh
    rw [← hh, Real.sqrt_sq (norm_nonneg x)]
  have hout := hglobal x
  rw [hnorm] at hout
  simpa only [rows, hℓ, hcoord, V] using hout

end BinaryAdjacencyRank
