module

public import BinaryAdjacencyRank.UniformTraceBudgets
public import BinaryAdjacencyRank.UniformReserveBudget
public import BinaryAdjacencyRank.CanonicalReserveEmbedding
public import BinaryAdjacencyRank.BankFourierTransfer

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Uniform physical reserve installation. All finite mass and forbidden-row
budgets are proved from the small spectrum, bank approximation, polynomial
bank count and sublinear total trace dimension. -/
theorem eventually_uniform_canonical_reserve (a₀ : ℕ) (c₀ C₁ : ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1 / 10) (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
    ∀ (N : ℕ) (G : SimpleGraph (Fin N)), (reg G : ℝ) ≤ z ^ 2 →
    ∀ (X : Finset (Fin N)) (a : LabelSpace G)
      (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    let θ := c₀ / F * z * Real.exp (-C₁ * F ^ 2)
    ∀ (S : Finset (Module.Dual (ZMod 2) U)), 0 ∈ S →
      (S.card : ℝ) ≤ Real.exp (z / 10) →
      (∀ L ∉ S, |binaryFourier u X L| ≤ Real.exp (-θ)) →
    ∀ (P : ℝ), 0 < P → P ≤ z ^ a₀ →
    ∀ (banks : ℕ → Finset (Fin N)) (n : ℕ) (H : SimpleGraph (Fin n)),
      (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) →
      (∀ k < n, banks k ⊆ X) → (∀ k < n, (banks k).Nonempty) →
      (∀ k < n, Real.exp ((9 / 10 : ℝ) * z) ≤ 2 * P * (banks k).card) →
      (∀ k < n, ∀ L,
        |binaryFourier u (banks k) L - binaryFourier u X L| ≤ Real.exp (-z / 10)) →
    ∃ v : Fin n → Fin N, Function.Injective v ∧ (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => traceLinearForm G U (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => traceLinearForm G U (v i)))) S ∧
      (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j) := by
  filter_upwards [eventually_uniform_trace_budgets c₀ C₁ hc₀ hc₀₁ hC₁,
    eventually_uniform_reserve_budget a₀] with z htrace hreserve
  intro F hF hcubic N G hreg X a ha
  dsimp only
  intro S hS hScard hsmall P hP hPpoly banks n H hn hsub hbank hsize happrox
  let U := (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction
  let u := recenteredLabels (vertexLabel G) X a ha
  let θ := c₀ / F * z * Real.exp (-C₁ * F ^ 2)
  have hsmallB : ∀ k < n, ∀ L ∉ S,
      |binaryFourier u (banks k) L| ≤ Real.exp (-θ) + Real.exp (-z / 10) := by
    intro k hk L hL
    calc
      _ = |(binaryFourier u (banks k) L - binaryFourier u X L) + binaryFourier u X L| := by
        congr 1; ring
      _ ≤ |binaryFourier u (banks k) L - binaryFourier u X L| + |binaryFourier u X L| := abs_add_le _ _
      _ ≤ _ := by linarith only [happrox k hk L, hsmall L hL]
  have hθ : 16 ≤ θ := (htrace F hF hcubic n hn).1
  have hεhalf : Real.exp (-θ / 2) ≤ 1 / 2 := by
    have he : 2 ≤ Real.exp (θ / 2) := by linarith only [Real.add_one_le_exp (θ / 2), hθ]
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he
    simpa only [one_div, ← Real.exp_neg, neg_div] using hh
  apply exists_canonical_reserve_embedding G X a ha banks S hS n H (fun _ => Real.exp (-θ / 2)) hsub hbank
  · intro k hk D hdim hD α
    letI : Finite D := Module.finite_of_finite (ZMod 2)
    letI : Fintype D := Fintype.ofFinite D
    have hkdim : (k : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) := by
      have hh : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      exact hh.trans hn
    obtain ⟨_, _, _, heθ, hd, _, _⟩ := htrace F hF hcubic k hkdim
    have hcard : (Fintype.card D : ℝ) = (2 : ℝ) ^ k := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card, hdim]
      push_cast
      rfl
    have hmass := traceCell_mass_error u (banks k) (hbank k hk) D S hD hS α
      (Real.exp (-θ) + Real.exp (-z / 10)) (by positivity) (hsmallB k hk)
    rw [hcard] at hmass
    exact hmass.trans (trace_mass_error_absorption θ ((2 : ℝ) ^ k) (Real.exp (-z / 10))
      hθ (by positivity) hd (Real.exp_pos _).le heθ)
  · intro k hk
    have hkdim : (k : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) := by
      have hh : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      exact hh.trans hn
    have hh := hreserve (reg G) S.card P (banks k).card (Real.exp (-θ / 2)) k
      (by positivity) hreg (by positivity) hScard hP hPpoly (hsize k hk) hkdim hεhalf
    push_cast
    exact hh

end BinaryAdjacencyRank
