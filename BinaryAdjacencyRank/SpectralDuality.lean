module

public import BinaryAdjacencyRank.BinaryCharacters
public import BinaryAdjacencyRank.FiniteCover

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Collision count is at most the size of the domain times its largest
physical trace cell. The trace map is not assumed injective. -/
theorem exists_large_collision_cell {V T : Type*} (Y : Finset V) (hY : Y.Nonempty)
    (trace : V → T) :
    ∃ y₀ ∈ Y,
      ((Y ×ˢ Y).filter (fun yz => trace yz.1 = trace yz.2)).card ≤
        Y.card * (Y.filter (fun y => trace y = trace y₀)).card := by
  obtain ⟨y₀, hy₀, hmax⟩ := Y.exists_max_image (fun y => (Y.filter (fun z => trace z = trace y)).card) hY
  refine ⟨y₀, hy₀, ?_⟩
  have hcount : ((Y ×ˢ Y).filter (fun yz => trace yz.1 = trace yz.2)).card =
      ∑ y ∈ Y, (Y.filter (fun z => trace z = trace y)).card := by
    calc
      _ = ∑ yz ∈ Y ×ˢ Y, if trace yz.1 = trace yz.2 then (1 : ℕ) else 0 := by
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = ∑ y ∈ Y, ∑ z ∈ Y, if trace y = trace z then (1 : ℕ) else 0 :=
        Finset.sum_product' Y Y (fun y z => if trace y = trace z then (1 : ℕ) else 0)
      _ = _ := by simp only [Finset.sum_boole, Nat.cast_id, eq_comm]
  calc
    _ = ∑ y ∈ Y, (Y.filter (fun z => trace z = trace y)).card := hcount
    _ ≤ ∑ _ ∈ Y, (Y.filter (fun y => trace y = trace y₀)).card := Finset.sum_le_sum hmax
    _ = _ := by simp

/-- A family of large Fourier coefficients forces a large trace cell. This is
the Parseval/collision step in small-span approximate duality. -/
theorem spectral_large_trace_cell {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hY : Y.Nonempty) (ε : ℝ) (hε : 0 ≤ ε)
    (hspec : ∀ x ∈ A, ε * (Y.card : ℝ) ≤ |∑ y ∈ Y, binarySign (B x y)|) :
    ∃ y₀ ∈ Y, ε ^ 2 * A.card * Y.card / (Fintype.card E : ℝ) ≤
      ((Y.filter (fun y => B.flip y = B.flip y₀)).card : ℝ) := by
  obtain ⟨y₀, hy₀, hcollision⟩ := exists_large_collision_cell Y hY B.flip
  refine ⟨y₀, hy₀, ?_⟩
  have hsum : (A.card : ℝ) * (ε * Y.card) ^ 2 ≤
      ∑ x : E, (∑ y ∈ Y, binarySign (B x y)) ^ 2 := by
    calc
      _ = ∑ _ ∈ A, (ε * Y.card) ^ 2 := by simp
      _ ≤ ∑ x ∈ A, (∑ y ∈ Y, binarySign (B x y)) ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        have hh := pow_le_pow_left₀ (mul_nonneg hε (Nat.cast_nonneg _)) (hspec x hx) 2
        simpa only [sq_abs] using hh
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun x _ _ => sq_nonneg _)
  rw [binary_pairing_parseval_collisions] at hsum
  have hcollR : (((Y ×ˢ Y).filter (fun yz => B.flip yz.1 = B.flip yz.2)).card : ℝ) ≤
      (Y.card : ℝ) * (Y.filter (fun y => B.flip y = B.flip y₀)).card := by
    have hnat : ((Y ×ˢ Y).filter (fun yz => B.flip yz.1 = B.flip yz.2)).card ≤
        Y.card * (Y.filter (fun y => B.flip y = B.flip y₀)).card := by
      convert hcollision using 1 <;> congr 2 <;> ext p <;> simp only [Finset.mem_filter]
    exact_mod_cast hnat
  have hN : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hcardY : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hmul := mul_le_mul_of_nonneg_left hcollR hN.le
  have hcancel : ε ^ 2 * (A.card : ℝ) * Y.card ≤
      (Fintype.card E : ℝ) * (Y.filter (fun y => B.flip y = B.flip y₀)).card := by
    nlinarith
  exact (div_le_iff₀ hN).mpr (by nlinarith)

/-- One binary level class contains at least half of a finite set. -/
theorem exists_large_binary_class {V : Type*} (A : Finset V) (f : V → ZMod 2) :
    ∃ A' : Finset V, A' ⊆ A ∧ A.card ≤ 2 * A'.card ∧
      ∃ c : ZMod 2, ∀ x ∈ A', f x = c := by
  let A₀ := A.filter (fun x => f x = 0)
  let A₁ := A.filter (fun x => f x ≠ 0)
  have hcard : A₀.card + A₁.card = A.card := A.card_filter_add_card_filter_not _
  by_cases h : A₁.card ≤ A₀.card
  · exact ⟨A₀, Finset.filter_subset _ _, by omega, 0,
      fun x hx => (Finset.mem_filter.mp hx).2⟩
  · refine ⟨A₁, Finset.filter_subset _ _, by omega, 1, fun x hx => ?_⟩
    have hbits : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (hbits (f x)).resolve_left (Finset.mem_filter.mp hx).2

/-- A spectral set yields a perfectly dual rectangle. The denominator here is
the ambient group cardinality; the next lemma restricts the ambient space to
the span of A, as required in small-span approximate duality. -/
theorem spectral_duality_rectangle {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (ε : ℝ) (hε : 0 ≤ ε)
    (hspec : ∀ x ∈ A, ε * (Y.card : ℝ) ≤ |∑ y ∈ Y, binarySign (B x y)|) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧ A.card ≤ 2 * A'.card ∧
      ε ^ 2 * A.card * Y.card / (Fintype.card E : ℝ) ≤ (Y'.card : ℝ) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  obtain ⟨y₀, hy₀, hlarge⟩ := spectral_large_trace_cell B A Y hY ε hε hspec
  obtain ⟨A', hsub, hhalf, c, hc⟩ := exists_large_binary_class A (fun x => B x y₀)
  let Y' := Y.filter (fun y => B.flip y = B.flip y₀)
  have hA' : A'.Nonempty := by
    apply Finset.card_pos.mp
    have := hA.card_pos
    omega
  have hY' : Y'.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, rfl⟩⟩
  refine ⟨A', Y', hsub, Finset.filter_subset _ _, hA', hY', hhalf, ?_, c, ?_⟩
  · exact hlarge
  · intro x hx y hy
    have heq := (Finset.mem_filter.mp hy).2
    have hh := congrArg (fun L : E →ₗ[ZMod 2] ZMod 2 => L x) heq
    exact hh.trans (hc x hx)

/-- Small-span approximate duality, the spectral-set form of [2, Lemma 2.3].
The denominator is exactly the cardinality of the linear span of A, rather
than the whole ambient binary space. -/
theorem small_span_spectral_duality {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (ε : ℝ) (hε : 0 ≤ ε)
    (hspec : ∀ x ∈ A, ε * (Y.card : ℝ) ≤ |∑ y ∈ Y, binarySign (B x y)|) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧ A.card ≤ 2 * A'.card ∧
      ε ^ 2 * A.card * Y.card / (Nat.card (Submodule.span (ZMod 2) (A : Set E)) : ℝ) ≤
        (Y'.card : ℝ) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  let W := Submodule.span (ZMod 2) (A : Set E)
  let ι : {x // x ∈ A} ↪ W :=
    ⟨fun x => ⟨x.val, Submodule.subset_span x.prop⟩,
      fun x y h => Subtype.ext (congrArg (fun w : W => w.val) h)⟩
  let A_W := A.attach.map ι
  let B_W : W →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2 := B.comp W.subtype
  have hcard : A_W.card = A.card := by simp [A_W]
  have hmem (x : W) : x ∈ A_W ↔ x.val ∈ A := by
    constructor
    · intro hx
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hx
      have hh : z.val = x.val := congrArg Subtype.val hz
      exact hh ▸ z.prop
    · intro hx
      exact Finset.mem_map.mpr ⟨⟨x.val, hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hAW : A_W.Nonempty := Finset.card_pos.mp (by simpa only [hcard] using hA.card_pos)
  have hspecW : ∀ x ∈ A_W, ε * (Y.card : ℝ) ≤ |∑ y ∈ Y, binarySign (B_W x y)| := by
    intro x hx
    exact hspec x.val ((hmem x).mp hx)
  obtain ⟨A', Y', hsubA, hsubY, hA', hY', hhalf, hlarge, c, hc⟩ :=
    spectral_duality_rectangle B_W A_W Y hAW hY ε hε hspecW
  let A₀ := A'.map (Function.Embedding.subtype (fun x : E => x ∈ W))
  have hsubA₀ : A₀ ⊆ A := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact (hmem z).mp (hsubA hz)
  have hcard₀ : A₀.card = A'.card := by simp [A₀]
  refine ⟨A₀, Y', hsubA₀, hsubY, ?_, hY', ?_, ?_, c, ?_⟩
  · exact Finset.card_pos.mp (by simpa only [hcard₀] using hA'.card_pos)
  · simpa only [hcard, hcard₀] using hhalf
  · simpa only [hcard, Nat.card_eq_fintype_card] using hlarge
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact hc z hz y hy

end BinaryAdjacencyRank
