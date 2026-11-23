module
public import BinaryAdjacencyRank.IncidenceFourierBudget
public import BinaryAdjacencyRank.SourceIncidenceEntropy
public import BinaryAdjacencyRank.RowCharacterQuotient
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual sum-zero incidence domain and intrinsic row frequencies
obey the source character-count bound, including the doubled row dimension. -/
theorem binary_incidence_domain_frequency_card_bound {I R U : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [AddCommGroup U] [Module (ZMod 2) U] [Module.Finite (ZMod 2) U]
    [Fintype (sumZeroRowSpace (I := I) (E := R))] [Fintype (Module.Dual (ZMod 2) U)]
    (m : ℕ) (d : ℝ) (hR : Module.finrank (ZMod 2) R ≤ 2*m)
    (hU : (Module.finrank (ZMod 2) U : ℝ) ≤ d) :
    (Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)*
      Fintype.card (Module.Dual (ZMod 2) U) ≤
        Real.exp ((2*(m : ℝ)*((Fintype.card I : ℝ)-1)+d)*Real.log 2) := by
  classical
  have hell : 1 ≤ Fintype.card I := Fintype.card_pos
  have hsub : ((Fintype.card I-1 : ℕ):ℝ) = (Fintype.card I : ℝ)-1 := by
    rw [Nat.cast_sub hell]; norm_num
  have hR' : (Module.finrank (ZMod 2) R : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hR
  have hcount : (Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)*
      Fintype.card (Module.Dual (ZMod 2) U) =
        Real.exp (((Fintype.card I : ℝ)-1)*(Module.finrank (ZMod 2) R : ℝ)*Real.log 2+
          (Module.finrank (ZMod 2) U : ℝ)*Real.log 2) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := sumZeroRowSpace (I := I) (E := R)),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) U),
      ZMod.card,sumZeroRowSpace_finrank,Subspace.dual_finrank_eq]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.exp_add,show (((Fintype.card I : ℝ)-1)*(Module.finrank (ZMod 2) R : ℝ)*Real.log 2) =
      (((Fintype.card I-1)*Module.finrank (ZMod 2) R : ℕ):ℝ)*Real.log 2 by rw [Nat.cast_mul,hsub],
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [hcount]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hR' (show 0 ≤ (Fintype.card I : ℝ)-1 by
    have hh : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast hell
    linarith only [hh])
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add h₁ hU) hlog
  nlinarith only [h₂]

/-- Source packet/dimension/entropy inequalities instantiate the finite
incidence Fourier bounds on the actual nominal space and frequency type.
The same statement applies to single and paired row variations. -/
theorem source_actual_incidence_fourier_budget {I R U : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [AddCommGroup U] [Module (ZMod 2) U] [Module.Finite (ZMod 2) U]
    [Fintype (sumZeroRowSpace (I := I) (E := R))] [Fintype (Module.Dual (ZMod 2) U)]
    (m : ℕ) (d θ M Z : ℝ) (hθ : 128 ≤ θ) (hM : 0 ≤ M) (hZ : 1/2 ≤ Z)
    (hell : 4 ≤ Fintype.card I) (hR : Module.finrank (ZMod 2) R ≤ 2*m)
    (hU : (Module.finrank (ZMod 2) U : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32)
    (hmoment : M ≤ Real.exp (θ/16)) :
    (Fintype.card I : ℝ)*((2:ℝ)^Module.finrank (ZMod 2) R*Real.exp (-(1/2:ℝ)*θ)) ≤ 1/2 ∧
    2*(M/Z)*Fintype.card I*(2:ℝ)^Module.finrank (ZMod 2) R*Real.exp (-(1/2:ℝ)*θ)+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) U):ℝ)*
          Real.exp (-(1/2:ℝ)*θ)^(Fintype.card I-Fintype.card I/2)/Z) ≤ Real.exp (-(1/8:ℝ)*θ) := by
  have hθ₀ : 0 ≤ θ := by linarith only [hθ]
  have hellR : (4:ℝ) ≤ Fintype.card I := by exact_mod_cast hell
  have hellpos : (0:ℝ)<Fintype.card I := by linarith only [hellR]
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hU
  have hq : (Fintype.card I : ℝ)/2 ≤ ((Fintype.card I-Fintype.card I/2 : ℕ):ℝ) := by
    have hdiv : 2*(Fintype.card I-Fintype.card I/2) ≥ Fintype.card I := by omega
    have hh : (Fintype.card I : ℝ) ≤ 2*((Fintype.card I-Fintype.card I/2 : ℕ):ℝ) := by exact_mod_cast hdiv
    linarith only [hh]
  have hentropy := source_incidence_character_entropy_budget (Fintype.card I) m d θ
    (Fintype.card I-Fintype.card I/2 : ℕ) hellR (Nat.cast_nonneg _) hd hθ₀ hmθ hdθ hq
  have hcards := (binary_incidence_domain_frequency_card_bound (I := I) (R := R) (U := U) m d hR hU).trans
    (Real.exp_le_exp.mpr hentropy)
  have hrow := source_incidence_row_entropy_budget (Fintype.card I) m θ hellpos
    (Nat.cast_nonneg _) hθ₀ hmθ hlogell
  have hpow : (2:ℝ)^Module.finrank (ZMod 2) R ≤ (2:ℝ)^(2*m) := pow_le_pow_right₀ (by norm_num) hR
  have hrow' : (Fintype.card I : ℝ)*(2:ℝ)^Module.finrank (ZMod 2) R ≤ Real.exp ((1/16:ℝ)*θ) := by
    have hh := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ Fintype.card I)
    apply hh.trans
    convert hrow using 1
    · rw [show (2:ℝ)*(m:ℝ) = ((2*m:ℕ):ℝ) by simp only [Nat.cast_mul,Nat.cast_ofNat],
        Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    · congr 1; ring
  exact incidence_fourier_exponential_budget (Fintype.card I) (Module.finrank (ZMod 2) R)
    (Fintype.card I-Fintype.card I/2) (Fintype.card (sumZeroRowSpace (I := I) (E := R)))
    (Fintype.card (Module.Dual (ZMod 2) U)) θ M Z hθ hM hZ hrow'
    (by convert hmoment using 1 <;> congr 1 <;> ring) (by convert hcards using 1 <;> congr 1 <;> ring)
end BinaryAdjacencyRank
