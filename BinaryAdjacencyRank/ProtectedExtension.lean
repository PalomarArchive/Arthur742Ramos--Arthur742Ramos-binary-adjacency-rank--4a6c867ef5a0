module

public import BinaryAdjacencyRank.ProtectedSubspaces

public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- A row outside D+S+S extends a protected subspace by one independent
binary direction. The avoidance condition is stated pointwise on D. -/
theorem protected_sup_span_singleton {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) (S : Finset A) (hD : IsProtected D S) (hS : 0 ∈ S)
    (x : A) (havoid : ∀ d ∈ D, x + d ∉ S + S) :
    x ∉ D ∧ IsProtected (D ⊔ (ZMod 2) ∙ x) S := by
  have hzero : (0 : A) ∈ S + S := Finset.mem_add.mpr ⟨0, hS, 0, hS, zero_add 0⟩
  have hx : x ∉ D := by
    intro hxD
    exact havoid x hxD (by simpa only [ZModModule.add_self] using hzero)
  refine ⟨hx, ?_⟩
  apply Set.ext
  intro y
  constructor
  · rintro ⟨hy, hyS⟩
    obtain ⟨d, hd, z, hz, hdz⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    have hbits : c = 0 ∨ c = 1 := by
      have hh : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
      exact hh c
    rcases hbits with rfl | rfl
    · have hz₀ : z = 0 := by simpa only [zero_smul] using hc.symm
      have hdy : d = y := by simpa only [hz₀, add_zero] using hdz
      have hdS : d ∈ S + S := hdy.symm ▸ hyS
      exact Set.mem_singleton_iff.mpr (hdy.symm.trans (protected_eq_zero D S hD d hd hdS))
    · have hzx : z = x := by simpa only [one_smul] using hc.symm
      have hxy : x + d = y := by simpa only [hzx, add_comm] using hdz
      exact False.elim (havoid d hd (hxy.symm ▸ hyS))
  · intro hy
    have hy₀ := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨Submodule.zero_mem _, hzero⟩

/-- The number of excluded forms at an installation stage is at most
|D| |S|², with exact counting normalization. -/
theorem protected_bad_set_card {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) [Fintype D] (S : Finset A) :
    ((((Finset.univ : Finset D).image Subtype.val) + S + S).card) ≤
      Fintype.card D * S.card ^ 2 := by
  let T := (Finset.univ : Finset D).image (Subtype.val : D → A)
  have hT : T.card = Fintype.card D := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  calc
    _ ≤ (T + S).card * S.card := Finset.card_add_le
    _ ≤ (T.card * S.card) * S.card := Nat.mul_le_mul_right _ Finset.card_add_le
    _ = _ := by rw [hT]; ring

/-- An elementary counting lemma for physical multiplicities: too many
positions for a bounded collection of bounded fibers forces a new label. -/
theorem exists_label_outside_bad_set {V A : Type*} (f : V → A) (X : Finset V)
    (B : Finset A) (M : ℕ) (hfiber : ∀ a, (X.filter (fun v => f v = a)).card ≤ M)
    (hlarge : M * B.card < X.card) : ∃ v ∈ X, f v ∉ B := by
  by_contra h
  have hall (v : V) (hv : v ∈ X) : f v ∈ B := by
    by_contra hnot
    exact h ⟨v, hv, hnot⟩
  have hfilter : X.filter (fun v => f v ∈ B) = X := Finset.filter_eq_self.mpr hall
  have hcount := Finset.sum_card_fiberwise_eq_card_filter X B f
  rw [hfilter] at hcount
  have hupper : X.card ≤ M * B.card := by
    calc
      _ = ∑ a ∈ B, (X.filter (fun v => f v = a)).card := hcount.symm
      _ ≤ ∑ _ ∈ B, M := Finset.sum_le_sum (fun a _ => hfiber a)
      _ = _ := by simp [mul_comm]
  omega

/-- One physical row can be installed while preserving protection and
increasing dimension, provided the current bank/cell exceeds the explicit
multiplicity bound on the excluded forms. -/
theorem exists_protected_row_extension {V A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [FiniteDimensional (ZMod 2) A] (f : V → A) (X : Finset V)
    (D : Submodule (ZMod 2) A) [Fintype D] (S : Finset A)
    (hD : IsProtected D S) (hS : 0 ∈ S) (M : ℕ)
    (hfiber : ∀ a, (X.filter (fun v => f v = a)).card ≤ M)
    (hlarge : M * (Fintype.card D * S.card ^ 2) < X.card) :
    ∃ v ∈ X, f v ∉ D ∧ IsProtected (D ⊔ (ZMod 2) ∙ (f v)) S ∧
      Module.finrank (ZMod 2) (D ⊔ (ZMod 2) ∙ (f v) : Submodule (ZMod 2) A) = Module.finrank (ZMod 2) D + 1 := by
  let T := (Finset.univ : Finset D).image (Subtype.val : D → A)
  let B := T + S + S
  have hB : B.card ≤ Fintype.card D * S.card ^ 2 := protected_bad_set_card D S
  obtain ⟨v, hv, hnot⟩ := exists_label_outside_bad_set f X B M hfiber
    ((Nat.mul_le_mul_left M hB).trans_lt hlarge)
  have havoid (d : A) (hd : d ∈ D) : f v + d ∉ S + S := by
    intro hsum
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hsum
    have hdT : d ∈ T := Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_univ _, rfl⟩
    apply hnot
    refine Finset.mem_add.mpr ⟨d + a, Finset.mem_add.mpr ⟨d, hdT, a, ha, rfl⟩, b, hb, ?_⟩
    calc
      _ = d + (a + b) := by abel
      _ = d + (f v + d) := by rw [hab]
      _ = f v := by rw [add_left_comm d (f v) d, ZModModule.add_self, add_zero]
  obtain ⟨hindep, hprot⟩ := protected_sup_span_singleton D S hD hS (f v) havoid
  exact ⟨v, hv, hindep, hprot, Submodule.finrank_sup_span_singleton hindep⟩

end BinaryAdjacencyRank
