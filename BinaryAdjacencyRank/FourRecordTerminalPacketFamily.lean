module
public import BinaryAdjacencyRank.RecordedTerminalPacketFamily
public import BinaryAdjacencyRank.PacketRecordRegularScale
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- All four literal packet records have one simultaneous physical
terminal family, retaining exterior loads, column degrees, label sums and
parity. The complete record/refinement discard has mass at most 2r^-10. -/
theorem exists_four_record_terminal_packet_family (m H r : ℕ) {Ω E V : Type*}
    [Fintype Ω] [DecidableEq Ω] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (C u z : ℝ) (hC : 0 ≤ C) (hr : 2 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hH : H ≤ 2*r) (hm : m ≤ r)
    (hdim : (Module.finrank (ZMod 2) V:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ))
    (hscale : 10*Real.log (r:ℝ) ≤ u*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u*z))
    (adj : Fin H → Ω → Prop) (label : Ω → V)
    (parity : (Fin m → Ω) → Fin m → ZMod 2)
    (A : Finset (Fin m → Ω)) (hAmass : (∑ ω ∈ A, ∏ j, μ j (ω j)) ≤ 1) :
    let Rec := (Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)
    let C₀ := 2*(C+5)
    ∃ rec : (Fin m → Ω) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin m => adj i (y' j))).card) ∧
        (∀ j : Fin m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
      (∑ c : Rec, ∑ ω ∈ R c, ∏ j, μ j (ω j)) ≤ 2*Real.exp (-10*Real.log r) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*r*Real.log r/(u*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-u*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  classical
  dsimp only
  let Rec := (Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)
  letI : Nonempty Rec := ⟨(fun _ => 0,fun _ => 0,0,fun _ => 0)⟩
  obtain ⟨rec,hrec⟩ := exists_packet_record_map H m adj label parity
  have hcount : (Fintype.card Rec:ℝ) ≤ Real.exp ((2*(C+5))*(r:ℝ)*Real.log (r:ℝ)) := by
    change ((Fintype.card ((Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)):ℕ):ℝ) ≤ _
    rw [packet_record_type_card H m (E := V)]
    exact packet_record_regular_scale_bound H m (Module.finrank (ZMod 2) V) r C hr hC hH hm hdim
  obtain ⟨R,L,hdiscard,hdata⟩ := exists_recorded_terminal_packet_family m μ hμ hmass f F hF
    (2*(C+5)) u z (r:ℝ) (by positivity) (by exact_mod_cast (show 1 ≤ r by omega)) hu hz
    hscale hbound A rec hAmass hcount
  exact ⟨rec,hrec,R,L,hdiscard,hdata⟩
end BinaryAdjacencyRank
