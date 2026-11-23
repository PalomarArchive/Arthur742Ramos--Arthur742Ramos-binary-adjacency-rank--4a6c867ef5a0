module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The new controller degree is controlled by its sliced own-group load,
preserved exterior ordinary degree, arbitrary other-controller edges and
calibrated reserve load. Every error term is retained explicitly. -/
theorem controller_degree_error_bound (h t ell s β p target own exterior other reserve : ℝ)
    (Eown Eexterior Ereserve : ℝ)
    (hown : |own-ell/2| ≤ Eown) (hext : |exterior-(h-ell)/2| ≤ Eexterior)
    (hother₀ : 0 ≤ other) (hother₁ : other ≤ t-1)
    (hreserve : |reserve-(s/2+β+p)| ≤ Ereserve)
    (htarget : |target-((h+t-1)/2+s/2+β+p)| ≤ 1) :
    |target-(own+exterior+other+reserve)| ≤ Eown+Eexterior+(t-1)/2+Ereserve+1 := by
  let center := (h+t-1)/2+s/2+β+p
  have hother : |other-(t-1)/2| ≤ (t-1)/2 :=
    abs_le.mpr ⟨by linarith only [hother₀],by linarith only [hother₁]⟩
  have heq : own+exterior+other+reserve-center =
      ((own-ell/2)+(exterior-(h-ell)/2))+(other-(t-1)/2)+(reserve-(s/2+β+p)) := by dsimp only [center]; ring
  have hsum : |own+exterior+other+reserve-center| ≤ Eown+Eexterior+(t-1)/2+Ereserve := by
    rw [heq]
    have h₁ := abs_add_le (own-ell/2) (exterior-(h-ell)/2)
    have h₂ := abs_add_le ((own-ell/2)+(exterior-(h-ell)/2)) (other-(t-1)/2)
    have h₃ := abs_add_le (((own-ell/2)+(exterior-(h-ell)/2))+(other-(t-1)/2)) (reserve-(s/2+β+p))
    linarith only [h₁,h₂,h₃,hown,hext,hother,hreserve]
  have hh := abs_sub_le target center (own+exterior+other+reserve)
  rw [abs_sub_comm center] at hh
  linarith only [hh,hsum,htarget]

/-- The cyclic ordinary reserve allocation and the calibrated nominal
center leave an absolute three-unit ordinary mean error, in addition to
the explicit main-position mean error. -/
theorem calibrated_ordinary_degree_mean_bound (mainMean nominalMain reserveMean reserveLoad target E : ℝ)
    (hmain : |mainMean-nominalMain| ≤ E) (hreserve : |reserveLoad-reserveMean| ≤ 1)
    (hcalibration : |nominalMain+reserveMean-target| ≤ 2) :
    |mainMean+reserveLoad-target| ≤ E+3 := by
  have heq : mainMean+reserveLoad-target = (mainMean-nominalMain)+(reserveLoad-reserveMean)+
      (nominalMain+reserveMean-target) := by ring
  rw [heq]
  have h₁ := abs_add_le (mainMean-nominalMain) (reserveLoad-reserveMean)
  have h₂ := abs_add_le ((mainMean-nominalMain)+(reserveLoad-reserveMean)) (nominalMain+reserveMean-target)
  linarith only [h₁,h₂,hmain,hreserve,hcalibration]
end BinaryAdjacencyRank
