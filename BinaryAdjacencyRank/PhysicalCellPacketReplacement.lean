module
public import BinaryAdjacencyRank.UniformPhysicalPacketReplacement
public import BinaryAdjacencyRank.IntrinsicCellAnalyticData
public import BinaryAdjacencyRank.MomentCompletionBounds
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Uniform terminal packet replacement uses the actual translated physical
row cells. Their common moments, gap and ambient Fourier bounds discharge
the row-law, normalizer and nonempty conditioning hypotheses internally. -/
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
  obtain ⟨A,hA,hreplacement⟩ := exists_uniform_physical_packet_replacement
  refine ⟨A,hA,?_⟩
  filter_upwards [hreplacement] with r hr
  intro m ell q₀
  dsimp only
  intro Ω Y V inst1 inst2 inst3 inst4 inst5 inst6 K e he hmlo hmhi helllo hellr hdimK hones
    D inst7 inst8 cells hcell rawRow center urow htranslate v μ hμ hmass f u a b c z H B θ
    hbound F hF C S T hT hflat hS hsmall hlarge ht hdecay hcz hcost hcut ν hνdef
    ref Mat const hphysical hcommon hregistered E₀ lam p hdyad hmomentcell hcellgap hambient hmix hEθ
    d hθ hell hdimU hmθ hdθ hlogell hθz hentropy
  classical
  let I := Fin (ell/2) ⊕ Fin (ell-ell/2)
  let X := fun i : I => cells i
  letI : ∀ i, Nonempty (X i) := fun i => (hcell i).to_subtype
  let rowLabel : ∀ i, X i → D.dualCoannihilator := fun i x => urow i x.val
  have hcard : Fintype.card I=ell := by
    simp only [I,Fintype.card_sum,Fintype.card_fin]
    omega
  have hhalf : 0 < ell/2 := by rw [hcard] at hell; omega
  letI : NeZero (ell/2) := ⟨by omega⟩
  have hmomentfirst (i : Fin (ell/2)) :
      (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
        |binaryFourier (rowLabel (.inl i)) Finset.univ ξ|^(ell/2)) ≤ Real.exp E₀ :=
    cell_subtype_higher_fourier_moment (urow (.inl i)) (cells (.inl i)) (hcell (.inl i))
      p (ell/2) hdyad (Real.exp E₀) (hmomentcell (.inl i))
  have hgapexp (j : Fin (ell-ell/2)) (ξ : Module.Dual (ZMod 2) D.dualCoannihilator) (hξ : ξ ≠ 0) :
      |binaryFourier (rowLabel (.inr j)) Finset.univ ξ| ≤ Real.exp (-(lam/4)) := by
    rw [binaryFourier_cell_subtype_univ]
    exact (hcellgap (.inr j) ξ hξ).trans (by linarith only [Real.add_one_le_exp (-(lam/4))])
  have hmf' : ∀ i : Fin (ell/2),
      (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
        |(∑ x : X (.inl i), binarySign (ξ (rowLabel (.inl i) x)))/Fintype.card (X (.inl i))|^
          Fintype.card (Fin (ell/2))) ≤ Real.exp E₀ := by
    intro i
    simpa only [Fintype.card_fin,binaryFourier,binarySign,Finset.card_univ] using hmomentfirst i
  have hgap' : ∀ j : Fin (ell-ell/2), ∀ ξ : Module.Dual (ZMod 2) D.dualCoannihilator, ξ ≠ 0 →
      |(∑ x : X (.inr j), binarySign (ξ (rowLabel (.inr j) x)))/Fintype.card (X (.inr j))| ≤
        Real.exp (-(lam/4)) := hgapexp
  have hmix' : Real.exp (E₀-(lam/4)*Fintype.card (Fin (ell-ell/2))) ≤ 1/2 := by
    simpa only [Fintype.card_fin] using hmix
  obtain ⟨x₀,hx₀⟩ := uniform_moment_sum_fibre_nonempty rowLabel E₀ (lam/4) (1/2)
    hmf' hgap' hmix' (by norm_num) v
  have hx₀' : (∑ i, rowLabel i (x₀ i))=v := by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx₀
    exact hx₀
  let Z := (Fintype.card D.dualCoannihilator:ℝ)*
      (Finset.univ.filter (fun x : ∀ i, X i => ∑ i, rowLabel i (x i)=v)).card/Fintype.card (∀ i, X i)
  have hZ : 1/2 ≤ Z := by
    have hh := (uniform_sum_mixing_of_moments rowLabel E₀ (lam/4) hmf' hgap' v).trans hmix'
    rw [binary_dual_card] at hh
    have hh' : |Z-1| ≤ 1/2 := by
      dsimp only [Z]
      convert hh using 1 <;> congr!
    linarith only [(abs_le.mp hh').1]
  have hsmallfreq (i : I) (ξ : Module.Dual (ZMod 2) D.dualCoannihilator)
      (hξ : ξ ∉ S.image D.dualCoannihilator.dualRestrict) :
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ Real.exp (-(1/2:ℝ)*θ) :=
    translated_cell_intrinsic_small_fourier (rawRow i) (cells i) D S (center i) (urow i)
      (htranslate i) _ (hambient i) ξ (by
        intro hh
        apply hξ
        simp only [Finset.mem_image] at hh
        obtain ⟨L,hL,hLξ⟩ := hh
        exact Finset.mem_image.mpr ⟨L,hL,hLξ⟩)
  have hmoment (i : I) : (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ Real.exp E₀ := by
    apply cell_subtype_higher_fourier_moment (urow i) (cells i) (hcell i) p _ _ (Real.exp E₀) (hmomentcell i)
    rw [hcard]
    omega
  exact hr m ell q₀ K e he hmlo hmhi helllo hellr hdimK hones D rowLabel v x₀ hx₀' μ hμ hmass f
    u a b c z H B (Real.exp E₀) Z θ hbound F hF C S T hT hflat hS hsmall hlarge ht hdecay hcz hcost hcut
    ν hνdef ref Mat const hphysical hcommon hregistered (Real.exp_pos _).le rfl hsmallfreq hmoment d hθ hZ hell
    hdimU hmθ hdθ hlogell (Real.exp_le_exp.mpr hEθ) hθz hentropy
end BinaryAdjacencyRank
