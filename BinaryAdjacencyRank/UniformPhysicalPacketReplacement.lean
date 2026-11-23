module
public import BinaryAdjacencyRank.PhysicalPacketWeightTableReplacement
public import BinaryAdjacencyRank.UniformFrozenMatrixEventFamily
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Uniform physical packet replacement on an actual terminal class.
One frozen set serves every positive reference packet and every central
parity-compatible later request, with source square-root column error. -/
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
  classical
  obtain ⟨A,hA,hevent⟩ := exists_uniform_frozen_matrix_event_family
  refine ⟨A,hA,?_⟩
  filter_upwards [hevent] with r hr
  intro m ell q₀
  dsimp only
  intro Ω V inst1 inst2 inst3 inst4 inst5 inst6 K e he hmlo hmhi helllo hellr hdimK hones D inst7 inst8 X inst9 inst10 rowLabel v x₀ hx₀ μ hμ hmass f u a b c z H B M Z θ hbound F hF C S T hT hflat hS hsmall hlarge ht hdecay hcz hcost hcut ν hνdef ref Mat const hphysical hcommon hregistered hM hZdef hsmallfreq hmoment d hθ hZ hell hdimU hmθ hdθ hlogell hMθ hθz hentropy
  let I := Fin (ell/2) ⊕ Fin (ell-ell/2)
  letI : Nonempty I := Fintype.card_pos_iff.mp (show 0 < Fintype.card I from lt_of_lt_of_le (by decide : 0<4) hell)
  obtain ⟨J,hJ,hJsmall,hfamily⟩ := hr m ell hmlo hmhi helllo hellr K hdimK hones
  obtain ⟨P,hP⟩ := hfamily ref
  have hentropy' : (Fintype.card I:ℝ)*Real.log (m+1:ℕ)+
      ((Fintype.card I*J.card:ℕ):ℝ)*Real.log 2 ≤ θ/32 := by
    have hh := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (Fintype.card I): (0:ℝ) ≤ Fintype.card I)
    have hh' := mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    dsimp only [I] at hh' ⊢
    norm_num only [Nat.cast_mul]
    linarith only [hh',hentropy]
  have hprob := physical_terminal_weight_table_replacement m q₀ K e he D rowLabel v x₀ hx₀ μ hμ hmass f
    u a b c z H B M Z θ hbound F hF C S T hT hflat hS hsmall hlarge ht hdecay hcz hcost hcut
    ν hνdef ref Mat const hphysical hcommon hregistered hM hZdef hsmallfreq hmoment d hθ hZ hell
    hdimU hmθ hdθ hlogell hMθ hθz J.card P hentropy'
  refine ⟨J,hJ,hJsmall,?_⟩
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hprob
  apply (Nat.cast_le (α := ℝ)).mpr
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx
  obtain ⟨hx,ω₀,hω₀,w,hw,hp,hno⟩ := hx
  have hωT := (positive_terminal_candidate_support m μ hμ T ν hνdef ω₀ hω₀).1
  let B₀ : {N : I → Fin m → ZMod 2 // (∑ i, N i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j} :=
    ⟨Mat x ω₀,hcommon x hx ω₀ hωT⟩
  obtain ⟨β,hPnon,hPprop⟩ := hP B₀ w hw hp
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨hx,(w,β),hPnon,?_⟩
  rintro ⟨ω,hω,N,hN,hNval⟩
  apply hno
  refine ⟨ω,hω,?_⟩
  have hh := hPprop N hN
  rw [hNval] at hh
  exact hh
end BinaryAdjacencyRank
