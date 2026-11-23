module
public import BinaryAdjacencyRank.PhysicalReserveDegrees
public import BinaryAdjacencyRank.RegularChoiceExtraction
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- An installed physical reserve corrects the actual revealed main graph.
Ordinary vertices already at the even target retain their degrees, and the
reserve realizes the remaining bounded controller defect by handshaking. -/
theorem regular_order_of_physical_reserve_correction {P Q R : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [Fintype R]
    {N : ℕ} (G : SimpleGraph (Fin N)) (H : SimpleGraph (P ⊕ Q))
    (x : P → Fin N) (v : Q → Fin N) (hx : Function.Injective x) (hv : Function.Injective v)
    (hdisjoint : ∀ p q, x p ≠ v q)
    (hbase : ∀ p p', ¬H.Adj (Sum.inl p) (Sum.inl p'))
    (hmain : ∀ p q, G.Adj (x p) (v q) ↔ H.Adj (Sum.inl p) (Sum.inr q))
    (hreserve : ∀ q r, G.Adj (v q) (v r) ↔ H.Adj (Sum.inr q) (Sum.inr r))
    (s₀ : R → Q) (hs₀ : Function.Injective s₀)
    (controllers : Finset P) (d : ℕ) (hd : Even d) (M : ℝ)
    (hR₀ : ∀ r, (H.comap (Sum.map id s₀)).degree (Sum.inr r)=d)
    (hfixed : ∀ p, p ∉ controllers →
      (G.comap (Sum.elim x (fun r => v (s₀ r)))).degree (Sum.inl p)=d)
    (herror : ∀ p ∈ controllers,
      |(((d:ℤ)-(G.comap (Sum.elim x (fun r => v (s₀ r)))).degree (Sum.inl p):ℤ):ℝ)| ≤ M)
    (hcorrector : ∀ u : controllers → ℤ, Even (∑ p, u p) →
      (∀ p, |(u p:ℝ)| ≤ M) → ∃ s : R → Q, Function.Injective s ∧
        (∀ r, (H.comap (Sum.map id s)).degree (Sum.inr r)=d) ∧
        (∀ p, p ∉ controllers → (H.comap (Sum.map id s)).degree (Sum.inl p)=
          (H.comap (Sum.map id s₀)).degree (Sum.inl p)) ∧
        ∀ p : controllers, ((H.comap (Sum.map id s)).degree (Sum.inl p.val):ℤ)=
          ((H.comap (Sum.map id s₀)).degree (Sum.inl p.val):ℤ)+u p) :
    Fintype.card P+Fintype.card R ≤ reg G := by
  classical
  let f₀ := Sum.elim x (fun r => v (s₀ r))
  have hdegrees := physical_reserve_degree_decomposition G H x v hbase hmain hreserve (C := R)
  let u : controllers → ℤ := fun p => (d:ℤ)-(G.comap f₀).degree (Sum.inl p.val)
  let C : Finset (P ⊕ R) := controllers.image Sum.inl
  have hfixed₀ (a : P ⊕ R) (ha : a ∉ C) : (G.comap f₀).degree a=d := by
    cases a with
    | inl p =>
      apply hfixed p
      intro hp
      exact ha (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    | inr r => exact ((hdegrees s₀).1 r).trans (hR₀ r)
  have heven : Even (∑ p : controllers, u p) := by
    have hh := even_controller_defect_sum (G.comap f₀) C d hd hfixed₀
    have heq : (∑ a ∈ C, ((d:ℤ)-(G.comap f₀).degree a))=∑ p : controllers, u p := by
      dsimp only [C]
      rw [Finset.sum_image]
      · exact (Finset.sum_coe_sort controllers (fun p => (d:ℤ)-(G.comap f₀).degree (Sum.inl p))).symm
      · intro p _ q _ h
        exact Sum.inl.inj h
    rw [heq] at hh
    exact hh
  obtain ⟨s,hs,hR,hord,hctrl⟩ := hcorrector u heven
    (fun p => by simpa only [u,f₀] using herror p.val p.property)
  let f := Sum.elim x (fun r => v (s r))
  have hf : Function.Injective f := by
    intro a b h
    cases a with
    | inl p =>
      cases b with
      | inl q => exact congrArg Sum.inl (hx h)
      | inr r => exact False.elim (hdisjoint p (s r) h)
    | inr r =>
      cases b with
      | inl p => exact False.elim (hdisjoint p (s r) h.symm)
      | inr t => exact congrArg Sum.inr (hs (hv h))
  have hdegree (a : P ⊕ R) : (G.comap f).degree a=d := by
    cases a with
    | inr r => exact ((hdegrees s).1 r).trans (hR r)
    | inl p =>
      by_cases hp : p ∈ controllers
      · have hh := hctrl ⟨p,hp⟩
        have hnew := (hdegrees s).2 p
        have hold := (hdegrees s₀).2 p
        have hnewZ := congrArg (fun n : ℕ => (n:ℤ)) hnew
        have holdZ := congrArg (fun n : ℕ => (n:ℤ)) hold
        simp only [Nat.cast_add] at hnewZ holdZ
        dsimp only [u,f₀] at hh
        have hz : ((G.comap f).degree (Sum.inl p):ℤ)=d := by
          change ((G.comap (Sum.elim x (fun r => v (s r)))).degree (Sum.inl p):ℤ)=d
          omega
        exact_mod_cast hz
      · have hh := hord p hp
        have hnew := (hdegrees s).2 p
        have hold := (hdegrees s₀).2 p
        have hfix := hfixed p hp
        dsimp only [f]
        omega
  simpa only [Fintype.card_sum] using regular_comap_order_le_reg G f hf d hdegree
end BinaryAdjacencyRank
