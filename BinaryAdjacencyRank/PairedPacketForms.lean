module
public import BinaryAdjacencyRank.PairedPacketReindex
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Repeating the physical banks twice retains every original coordinate
probability and maximal-atom bound. -/
theorem doubled_packet_coordinate_laws (m : ℕ) {Ω E : Type*} [Fintype Ω]
    [DecidableEq E] (μ : Fin m → Ω → ℝ) (f : Fin m → Ω → E) (p : ℝ)
    (hμ : ∀ j x, 0 ≤ μ j x) (hmass : ∀ j, (∑ x, μ j x) = 1)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p) :
    (∀ j x, 0 ≤ Fin.addCases (motive := fun _ : Fin (m+m) => Ω → ℝ) μ μ j x) ∧
    (∀ j, (∑ x, Fin.addCases (motive := fun _ : Fin (m+m) => Ω → ℝ) μ μ j x) = 1) ∧
    (∀ j a, (∑ x : Ω, if Fin.addCases (motive := fun _ : Fin (m+m) => Ω → E) f f j x = a then Fin.addCases (motive := fun _ : Fin (m+m) => Ω → ℝ) μ μ j x else 0) ≤ p) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simpa only [Fin.addCases_left,Fin.addCases_right] using hμ _
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simpa only [Fin.addCases_left,Fin.addCases_right] using hmass _
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simpa only [Fin.addCases_left,Fin.addCases_right] using hbound _

/-- The doubled independent-pivot packet has the actual sum of the two
physical coefficient maps and the product coefficient quotient. -/
theorem exists_doubled_packet_maps (m : ℕ) {Ω E Q : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup Q] [Module (ZMod 2) Q]
    (f : Fin m → Ω → E)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (e : ((Fin m → Ω) × (Fin m → Ω)) ≃ (Fin (m+m) → Ω))
    (hl : ∀ x y i, e (x,y) (Fin.castAdd m i) = x i)
    (hr : ∀ x y i, e (x,y) (Fin.natAdd m i) = y i)
    (ec : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] (Fin (m+m) → ZMod 2))
    (hcl : ∀ x y i, ec (x,y) (Fin.castAdd m i) = x i)
    (hcr : ∀ x y i, ec (x,y) (Fin.natAdd m i) = y i) :
    ∃ F₂ : (Fin (m+m) → Ω) → (Fin (m+m) → ZMod 2) →ₗ[ZMod 2] E,
    ∃ π₂ : (Fin (m+m) → ZMod 2) →ₗ[ZMod 2] (Q × Q),
      (∀ ω v, F₂ ω v = ∑ j, v j • Fin.addCases (motive := fun _ : Fin (m+m) => Ω → E) f f j (ω j)) ∧
      (∀ x y v w, F₂ (e (x,y)) (ec (v,w)) = F x v+F y w) ∧
      (∀ v w, π₂ (ec (v,w)) = (π v,π w)) := by
  obtain ⟨F₂,hF₂⟩ := exists_packet_combination_maps (m+m) (fun j => Fin.addCases (motive := fun _ : Fin (m+m) => Ω → E) f f j)
  let π₂ := (π.prodMap π).comp ec.symm.toLinearMap
  refine ⟨F₂,π₂,hF₂,?_,?_⟩
  · intro x y v w
    rw [hF₂,Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right,hl,hr,hcl,hcr]
    rw [← hF,← hF]
  · intro v w
    change (π.prodMap π) (ec.symm (ec (v,w))) = (π v,π w)
    rw [ec.symm_apply_apply]
    rfl

/-- The doubled-packet exceptional quotient span is exactly the span
computed from the two original packets; reindexing adds no dimensions. -/
theorem paired_exceptional_span_reindex {V U Q E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup Q] [Module (ZMod 2) Q] [AddCommGroup E] [Module (ZMod 2) E]
    (ec : (V × V) ≃ₗ[ZMod 2] U) (π : V →ₗ[ZMod 2] Q)
    (π₂ : U →ₗ[ZMod 2] Q × Q) (L M : V →ₗ[ZMod 2] E) (N : U →ₗ[ZMod 2] E)
    (hπ : ∀ v w, π₂ (ec (v,w)) = (π v,π w))
    (hN : ∀ v w, N (ec (v,w)) = L v+M w) (S : Set E) :
    Submodule.span (ZMod 2) (π₂ '' {u : U | N u ∈ S}) =
      Submodule.span (ZMod 2) ((π.prodMap π) '' {vw : V × V | L vw.1+M vw.2 ∈ S}) := by
  congr 1
  ext b
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨⟨v,w⟩,rfl⟩ := ec.surjective u
    exact ⟨(v,w),by
      change N (ec (v,w)) ∈ S at hu
      change L v+M w ∈ S
      rwa [hN] at hu,(hπ v w).symm⟩
  · rintro ⟨⟨v,w⟩,hvw,rfl⟩
    exact ⟨ec (v,w),by
      change N (ec (v,w)) ∈ S
      rw [hN]
      exact hvw,hπ v w⟩
end BinaryAdjacencyRank
