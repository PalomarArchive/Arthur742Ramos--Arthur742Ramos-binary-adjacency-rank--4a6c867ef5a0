module
public import BinaryAdjacencyRank.ReferenceGenericTerminalFamily
public import BinaryAdjacencyRank.FiniteTupleTargets
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The actual per-record terminal lists form one finite disjoint class
index, retaining their registered data by list position. Different records
are separated by their literal record values. -/
theorem recorded_terminal_lists_finite_partition {R A Ω : Type*} [Fintype R]
    (rec : Ω → R) (L : R → List A) (set : A → Finset Ω)
    (hrecord : ∀ r a, a ∈ L r → ∀ ω ∈ set a, rec ω=r)
    (hpair : ∀ r, (L r).Pairwise (fun a b => Disjoint (set a) (set b))) :
    let S := fun i : (Σ r, Fin (L r).length) => set ((L i.1).get i.2)
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      ∀ ω, (∃ i, ω ∈ S i) ↔ ∃ r a, a ∈ L r ∧ ω ∈ set a := by
  dsimp only
  constructor
  · rintro ⟨r,i⟩ ⟨s,j⟩ hneq
    by_cases hrs : r=s
    · subst s
      have hij : i ≠ j := by intro h; subst j; exact hneq rfl
      rcases lt_or_gt_of_ne hij with hij|hji
      · exact (hpair r).rel_get_of_lt hij
      · exact ((hpair r).rel_get_of_lt hji).symm
    · apply Finset.disjoint_left.mpr
      intro ω hi hj
      have hr := hrecord r ((L r).get i) ((L r).get_mem i) ω hi
      have hs := hrecord s ((L s).get j) ((L s).get_mem j) ω hj
      exact hrs (hr.symm.trans hs)
  · intro ω
    constructor
    · rintro ⟨⟨r,i⟩,hi⟩
      exact ⟨r,(L r).get i,(L r).get_mem i,hi⟩
    · rintro ⟨r,a,ha,hω⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
      exact ⟨⟨r,i⟩,by simpa only [hi] using hω⟩

/-- The discarded mass of the original generic/record construction is
also the discarded mass bound outside its finite terminal-class index. -/
theorem recorded_terminal_finite_partition_discard {R A Ω : Type*} [Fintype R] [Fintype Ω]
    (rec : Ω → R) (L : R → List A) (set : A → Finset Ω)
    (hrecord : ∀ r a, a ∈ L r → ∀ ω ∈ set a, rec ω=r)
    (hpair : ∀ r, (L r).Pairwise (fun a b => Disjoint (set a) (set b)))
    (generic : Finset Ω) (remainder : R → Finset Ω)
    (hcover : ∀ ω ∈ generic, ω ∈ remainder (rec ω) ∨ ∃ a ∈ L (rec ω), ω ∈ set a)
    (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (δ : ℝ)
    (hdiscard : (∑ ω, if ω ∉ generic ∨ ω ∈ remainder (rec ω) then ν ω else 0) ≤ δ) :
    let S := fun i : (Σ r, Fin (L r).length) => set ((L i.1).get i.2)
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∑ ω, if ¬∃ i, ω ∈ S i then ν ω else 0) ≤ δ := by
  classical
  obtain ⟨hdisj,hunion⟩ := recorded_terminal_lists_finite_partition rec L set hrecord hpair
  refine ⟨hdisj,?_⟩
  apply le_trans ?_ hdiscard
  apply finite_weighted_event_mass_mono ν hν
  intro ω hω
  by_cases hg : ω ∈ generic
  · obtain hr|⟨a,ha,hωa⟩ := hcover ω hg
    · exact Or.inr hr
    · exact False.elim (hω ((hunion ω).mpr ⟨rec ω,a,ha,hωa⟩))
  · exact Or.inl hg
end BinaryAdjacencyRank
