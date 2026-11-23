module
public import BinaryAdjacencyRank.PhysicalCellPacketReplacement
public import BinaryAdjacencyRank.TranslatedCellIncidenceConstraints
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Actual terminal packet replacement constructs its affine incidence
constraints and translated constants from registered affine combinations,
fixed protected row traces and the fourth record. No separate nominal
matrix chart or assumed common incidence fibre is required. -/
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
  obtain ⟨A,hA,hreplacement⟩ := exists_uniform_physical_cell_packet_replacement
  refine ⟨A,hA,?_⟩
  filter_upwards [hreplacement] with r hr
  intro m ell q₀
  dsimp only
  intro Ω Y V inst1 inst2 inst3 inst4 inst5 inst6 K e he hmlo hmhi helllo hellr hdimK hones
    D inst7 inst8 cells hcell rawRow center urow htranslate v μ hμ hmass f u a b c z H B θ
    hbound F hF C S T hT hflat hS hsmall hlarge ht hdecay hcz hcost hcut ν hνdef
    affineConst g hCandConst hreg hgD parity hparity x₀ hx₀ ω₀ hω₀
    E₀ lam p hdyad hmomentcell hcellgap hambient hmix hEθ
    d hθ hell hdimU hmθ hdθ hlogell hθz hentropy
  classical
  let I := Fin (ell/2) ⊕ Fin (ell-ell/2)
  let Mat := fun (x : ∀ i, cells i) (ω : Fin m → Ω) i j =>
    f j (ω j) (rawRow (x i).val)+affineConst j (ω j)
  have hreg' : ∀ ω ∈ T, ∀ w ∈ K,
      (∑ j, w j • (f j (ω j),affineConst j (ω j)))=g w := by
    intro ω hω w hw
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst]
      exact (hF ω w).symm.trans (congrArg Prod.fst (hreg ω hω w hw))
    · simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul]
      exact (hCandConst ω w).symm.trans (congrArg Prod.snd (hreg ω hω w hw))
  have hdata := translated_cell_common_incidence_constraints cells rawRow center D urow htranslate T
    (fun ω j => f j (ω j)) (fun ω j => affineConst j (ω j)) K g hreg' hgD v parity hparity
    x₀ hx₀ ω₀ hω₀
  have hregistered : ∀ ω ∈ T, ∀ w ∈ K, (∑ j, w j • f j (ω j)) ∈ D := by
    intro ω hω w hw
    rw [← hF ω w,show F ω w=(g w).1 from congrArg Prod.fst (hreg ω hω w hw)]
    exact hgD w hw
  exact hr m ell q₀ K e he hmlo hmhi helllo hellr hdimK hones D cells hcell
    (fun _ => rawRow) center urow htranslate v μ hμ hmass f u a b c z H B θ hbound F hF C S T hT hflat hS
    hsmall hlarge ht hdecay hcz hcost hcut ν hνdef (Mat x₀ ω₀) Mat
    (fun ω i j => f j (ω j) (center i)+affineConst j (ω j)) hdata.1 hdata.2 hregistered
    E₀ lam p hdyad hmomentcell hcellgap hambient hmix hEθ d hθ hell hdimU hmθ hdθ hlogell hθz hentropy
end BinaryAdjacencyRank
