module
public import BinaryAdjacencyRank.CanonicalTerminalPacketReplacement
public import BinaryAdjacencyRank.CanonicalTerminalProtectedStructure
public import BinaryAdjacencyRank.CanonicalReferenceRoleSplit
public import BinaryAdjacencyRank.CanonicalReferenceRawSum
public import BinaryAdjacencyRank.CanonicalExteriorDiscard
public import BinaryAdjacencyRank.ReferencePacketClassIntegration
public import BinaryAdjacencyRank.RecordedTerminalFinitePartition
public import BinaryAdjacencyRank.AdditionalTraceProductConditioning
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The manuscript's packet replacement assertion for one arbitrary
physical role block under the actual normalized canonical reference law.
The frozen set serves all later central parity-compatible requests, and
both exterior degree records and the original packet label sum persist. -/
theorem exists_uniform_canonical_packet_replacement (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10000) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales (R:ℝ) (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern (R:ℝ) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget R scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    let I := Fin (scales.ell/2) ⊕ Fin (scales.ell-scales.ell/2)
    ∀ (Exterior : Type) [Fintype Exterior]
      (frame : I ⊕ (Fin scales.m ⊕ Exterior) ≃
        (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)))
      (H : ℕ), H ≤ scales.g*scales.ell → ∀ (outsideOrdinary : Fin H → Exterior),
    let packet := fun j : Fin scales.m => frame (.inr (.inl j))
    let ordinary := fun i : I => frame (.inl i)
    let exterior := fun a : Exterior => frame (.inr (.inr a))
    let Good := fun x : canonicalReferenceConfigurations data =>
      ∃ J : Finset (Fin scales.m),
        (J.card:ℝ) ≤ A*((R:ℝ)*Real.log R/Real.log N+Real.log R)^2 ∧
        (J.card:ℝ) ≤ (scales.m:ℝ)/24 ∧
        ∀ w : I → Fin (scales.m+1),
          (∀ i, (scales.m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*scales.m/3) →
          (∀ i, (∑ j, G.adjMatrix (ZMod 2) (x (packet j)).val (x (ordinary i)).val)=
            ((w i:ℕ):ZMod 2)) →
          ∃ ω : ∀ j : Fin scales.m, canonicalMainCell data (packet j),
            (∀ i j, j ∈ J → G.adjMatrix (ZMod 2) (ω j).val (x (ordinary i)).val=
              G.adjMatrix (ZMod 2) (x (packet j)).val (x (ordinary i)).val) ∧
            (∀ i, (Finset.univ.filter (fun j => G.Adj (ω j).val (x (ordinary i)).val)).card=(w i:ℕ)) ∧
            (∀ a : Fin H,
              (Finset.univ.filter (fun j : Fin scales.m =>
                G.Adj (x (exterior (outsideOrdinary a))).val (ω j).val)).card=
              (Finset.univ.filter (fun j : Fin scales.m =>
                G.Adj (x (exterior (outsideOrdinary a))).val (x (packet j)).val)).card) ∧
            (∀ j : Fin scales.m,
              (Finset.univ.filter (fun a : Fin H =>
                G.Adj (x (exterior (outsideOrdinary a))).val (ω j).val)).card=
              (Finset.univ.filter (fun a : Fin H =>
                G.Adj (x (exterior (outsideOrdinary a))).val (x (packet j)).val)).card) ∧
            (∑ j, vertexLabel G (ω j).val)=(∑ j, vertexLabel G (x (packet j)).val) ∧
            ∀ j : {j : Fin scales.m // j ∉ J},
              |(∑ i : I, if G.Adj (ω j.val).val (x (ordinary i)).val then (1:ℝ) else 0)-
                (∑ i : I,
                  (((w i:ℕ)-(J.filter (fun k =>
                    G.Adj (x (packet k)).val (x (ordinary i)).val)).card:ℕ):ℝ)/
                    Fintype.card {j : Fin scales.m // j ∉ J})| <
                      9*Real.sqrt ((scales.ell:ℝ)*Real.log R)
    (∑ x : canonicalReferenceConfigurations data, if ¬Good x then canonicalReferenceLaw data x else 0) ≤
      2*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R))+
        Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/32) := by
  obtain ⟨A₀,hA₀,hcore⟩ := exists_uniform_canonical_terminal_packet_replacement
    c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ
  refine ⟨A₀*136^2,by positivity,?_⟩
  have hnat : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcore,eventually_canonical_supported_terminal_family c₀ C₁ b κ
      hc₀ hc₀small hC₁ hb hbτ (by linarith only [hκ]),
    hnat.eventually (eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ),
    hnat.eventually (eventually_canonical_exterior_packet_discard c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ)]
    with R hcore hfamily href hdiscardActual
  intro N instN G F scales pattern data hrank hregGraph
  intro I Exterior instExterior frame H hH outsideOrdinary packet ordinary exterior Good
  classical
  let U := canonicalBankDirection G data.X
  let E := Module.Dual (ZMod 2) U
  letI : Finite E := Module.finite_of_finite (ZMod 2)
  letI : Fintype E := Fintype.ofFinite _
  let D₀ := canonicalReserveSpan G data.X data.reserve
  let raw := canonicalBankRaw G data.X data.a data.ha
  let reserveSum : U := ∑ q : pattern.R, raw (data.reserve (pattern.baseline q))
  let μ := fun (j : Fin scales.m) (y : Fin N) =>
    if y ∈ canonicalMainCell data (packet j) then (1:ℝ)/(canonicalMainCell data (packet j)).card else 0
  let parity := fun (ξ : Exterior → Fin N) (ω : Fin scales.m → Fin N) (j : Fin scales.m) =>
    traceLinearForm G U (ω j)
        (-(∑ k, raw (ω k))-(∑ a, raw (ξ a))-reserveSum)+
      (scales.ell:ZMod 2)*traceConstant G data.a (ω j)
  have hfamilyAll (ξ : Exterior → Fin N) := hfamily N G F scales pattern data hrank hregGraph
    packet H hH (fun a => ξ (outsideOrdinary a)) (parity ξ)
  choose Fmap hFmap rec hrec Rest L hdiscard hleaf using hfamilyAll
  let Rec := (Fin H → Fin (scales.m+1)) × (Fin scales.m → Fin (H+1)) ×
    LabelSpace G × (Fin scales.m → ZMod 2)
  let Generic := Finset.univ.filter (fun ω : Fin scales.m → Fin N =>
    (0 < ∏ j, μ j (ω j)) ∧ (∀ w : Fin scales.m → ZMod 2, w ≠ 0 →
      (∑ j, w j • traceLinearForm G U (ω j)) ∉ (D₀:Set E).toFinset+data.S+data.S))
  let LocalIndex := fun ξ : Exterior → Fin N => Σ c : Rec, Fin (L ξ c).length
  let Class := Σ ξ : Exterior → Fin N, LocalIndex ξ
  let leaf := fun k : Class => (L k.1 k.2.1).get k.2.2
  have hμ (j) (y) : 0 ≤ μ j y := by
    dsimp only [μ]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · rfl
  have hprod (ω : Fin scales.m → Fin N) : 0 ≤ ∏ j, μ j (ω j) :=
    Finset.prod_nonneg (fun j _ => hμ j (ω j))
  have hrecord (ξ : Exterior → Fin N) (c : Rec) (t) (ht : t ∈ L ξ c) (ω) (hω : ω ∈ t.2) :
      rec ξ ω=c := (Finset.mem_filter.mp (((hleaf ξ c).2.1 t ht).1 hω)).2
  have hpair (ξ : Exterior → Fin N) (c : Rec) := (hleaf ξ c).2.2.1
  have hcover (ξ : Exterior → Fin N) (ω) (hω : ω ∈ Generic) :
      ω ∈ Rest ξ (rec ξ ω) ∨ ∃ t ∈ L ξ (rec ξ ω), ω ∈ t.2 := by
    apply (hleaf ξ (rec ξ ω)).2.2.2.2 ω
    apply Finset.mem_filter.mpr
    refine ⟨?_,rfl⟩
    simp only [Generic,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_add,Set.mem_toFinset] at hω ⊢
    convert hω using 1 <;> congr!
  have hdiscardProduct (ξ : Exterior → Fin N) :
      (∑ ω : Fin scales.m → Fin N, if ω ∉ Generic ∨ ω ∈ Rest ξ (rec ξ ω)
        then ∏ j, μ j (ω j) else 0) ≤
          Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R) := by
    have hd := hdiscard ξ
    simp only [Generic,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_add,Set.mem_toFinset,one_mul] at hd ⊢
    convert hd using 1 <;> congr!
  have hlocal (ξ : Exterior → Fin N) := recorded_terminal_finite_partition_discard
    (rec ξ) (L ξ) Prod.snd (hrecord ξ) (hpair ξ) Generic (Rest ξ) (hcover ξ)
    (fun ω => ∏ j, μ j (ω j)) hprod _ (by
      apply le_of_eq_of_le ?_ (hdiscardProduct ξ)
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> first | rfl | tauto)
  let expose : (Fin scales.m ⊕ Exterior) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) :=
    ⟨fun a => frame (.inr a),frame.injective.comp Sum.inr_injective⟩
  let Ω := ∀ a : Fin scales.m ⊕ Exterior, canonicalMainCell data (expose a)
  let Rows := ∀ i : I, canonicalMainCell data (ordinary i)
  let packetTuple := fun ω : Ω => fun j : Fin scales.m => (ω (.inl j)).val
  let exteriorTuple := fun ω : Ω => fun a : Exterior => (ω (.inr a)).val
  let S := fun k : Class => Finset.univ.filter (fun ω : Ω =>
    exteriorTuple ω=k.1 ∧ packetTuple ω ∈ (leaf k).2)
  have hS : Pairwise (fun k l : Class => Disjoint (S k) (S l)) := by
    intro k l hkl
    apply Finset.disjoint_left.mpr
    intro ω hωk hωl
    obtain ⟨_,hkξ,hkT⟩ := Finset.mem_filter.mp hωk
    obtain ⟨_,hlξ,hlT⟩ := Finset.mem_filter.mp hωl
    have hξ : k.1=l.1 := hkξ.symm.trans hlξ
    rcases k with ⟨ξ,k⟩
    rcases l with ⟨η,l⟩
    dsimp only at hξ
    subst η
    have hne : k ≠ l := by intro hh; subst l; exact hkl rfl
    exact (Finset.disjoint_left.mp ((hlocal ξ).1 hne)) hkT hlT
  let flip : ((Fin scales.m ⊕ Exterior) ⊕ I) ≃
      (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) :=
    (Equiv.sumComm (Fin scales.m ⊕ Exterior) I).trans frame
  obtain ⟨split₀,hleft,hright,_⟩ := canonical_reference_role_split G pattern data flip
  let split : canonicalReferenceConfigurations data ≃ Ω × Rows := split₀
  have hsleft (x : canonicalReferenceConfigurations data) (a : Fin scales.m ⊕ Exterior) :
      (split x).1 a=x (expose a) := hleft x a
  have hsright (x : canonicalReferenceConfigurations data) (i : I) :
      (split x).2 i=x (ordinary i) := hright x i
  let ν := fun y : Ω × Rows => canonicalReferenceLaw data (split.symm y)
  let f := fun ω : Ω => ∑ a, raw (ω a).val
  let g := fun x : Rows => ∑ i, raw (x i).val
  let v : U := -reserveSum
  let Z : ℝ := (canonicalReferenceValid data).card
  have hrawSplit (y : Ω × Rows) :
      (∑ p, raw (split.symm y p).val)=f y.1+g y.2 := by
    rw [← flip.sum_comp (fun p => raw (split.symm y p).val),Fintype.sum_sum_type]
    have hl (a) : split.symm y (expose a)=y.1 a := by
      simpa only [split.apply_symm_apply] using (hsleft (split.symm y) a).symm
    have hr (i) : split.symm y (ordinary i)=y.2 i := by
      simpa only [split.apply_symm_apply] using (hsright (split.symm y) i).symm
    change (∑ a, raw (split.symm y (expose a)).val)+
      (∑ i, raw (split.symm y (ordinary i)).val)=_
    simp_rw [hl,hr]
    rfl
  have hvalid (y : Ω × Rows) : split.symm y ∈ canonicalReferenceValid data ↔ f y.1+g y.2=v := by
    rw [canonical_reference_valid_iff_raw_sum_zero G pattern data]
    change (∑ p, raw (split.symm y p).val)+reserveSum=0 ↔ _
    rw [hrawSplit,add_eq_zero_iff_eq_neg]
  have hνdef (y : Ω × Rows) : ν y=if f y.1+g y.2=v then (1:ℝ)/Z else 0 := by
    dsimp only [ν,canonicalReferenceLaw,Z]
    simp only [hvalid]
  have hZ : 0 < Z := by
    have hh := (href N G F scales pattern data hrank).1.card_pos
    change (0:ℝ) < ((canonicalReferenceValid data).card:ℝ)
    exact_mod_cast hh
  have hmass : ∑ y : Ω × Rows, ν y=1 := by
    have hh := split.sum_comp (fun y => canonicalReferenceLaw data (split.symm y))
    simp only [split.symm_apply_apply] at hh
    exact hh.symm.trans (href N G F scales pattern data hrank).2.1
  have hExposure : scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-
      Fintype.card (Fin scales.m ⊕ Exterior) := by
    have hh := Fintype.card_congr frame
    simp only [I,Fintype.card_sum,Fintype.card_fin] at hh ⊢
    omega
  have hUnion (ω : Ω) : (∃ k : Class, ω ∈ S k) ↔
      ∃ i : LocalIndex (exteriorTuple ω), packetTuple ω ∈
        ((L (exteriorTuple ω) i.1).get i.2).2 := by
    constructor
    · rintro ⟨⟨ξ,c,i⟩,hω⟩
      obtain ⟨_,hξ,hT⟩ := Finset.mem_filter.mp hω
      dsimp only at hξ
      subst ξ
      exact ⟨⟨c,i⟩,hT⟩
    · rintro ⟨⟨c,i⟩,hi⟩
      exact ⟨⟨exteriorTuple ω,c,i⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hi⟩⟩
  let badPacket := fun (ω : Fin scales.m → Fin N) (ξ : Exterior → Fin N) =>
    ¬∃ i : LocalIndex ξ, ω ∈ ((L ξ i.1).get i.2).2
  have hBadProduct (ξ : Exterior → Fin N) :
      (∑ ω : Fin scales.m → Fin N, if badPacket ω ξ then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R) := by
    apply le_of_eq_of_le ?_ (hlocal ξ).2
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> first | rfl | tauto
  have hout := hdiscardActual N G F scales pattern data hrank expose hExposure badPacket
    (Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R)) (by
      intro ξ
      convert hBadProduct ξ using 1 <;> congr!)
  have hpacket (x : canonicalReferenceConfigurations data) : packetTuple (split x).1=
      fun j => (x (expose (.inl j))).val := by
    funext j
    exact congrArg Subtype.val (hsleft x (.inl j))
  have hexterior (x : canonicalReferenceConfigurations data) : exteriorTuple (split x).1=
      fun a => (x (expose (.inr a))).val := by
    funext a
    exact congrArg Subtype.val (hsleft x (.inr a))
  have houtside : (∑ y : Ω × Rows, if ¬∃ k, y.1 ∈ S k then ν y else 0) ≤
      2*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R)) := by
    have hh := split.sum_comp (fun y : Ω × Rows => if ¬∃ k, y.1 ∈ S k then ν y else 0)
    have hs : (∑ y : Ω × Rows, if ¬∃ k, y.1 ∈ S k then ν y else 0)=
        ∑ x : canonicalReferenceConfigurations data, if ¬∃ k, (split x).1 ∈ S k
          then canonicalReferenceLaw data x else 0 := by
      convert hh.symm using 1 <;> congr! <;> simp only [ν,split.symm_apply_apply]
    rw [hs]
    apply le_of_eq_of_le ?_ hout
    apply Finset.sum_congr rfl
    intro x _
    have hevent : (¬∃ k, (split x).1 ∈ S k) ↔
        badPacket (fun j => (x (expose (.inl j))).val) (fun a => (x (expose (.inr a))).val) := by
      rw [hUnion,hpacket,hexterior]
    split_ifs <;> first | rfl | tauto
  let T := fun k : Class => (leaf k).2
  let code := fun k : Class => (leaf k).1.1
  let registered := fun k : Class => (leaf k).1.2
  have hleafData (k : Class) := (hleaf k.1 k.2.1).2.1 (leaf k) ((L k.1 k.2.1).get_mem k.2.2)
  have hclassRec (k : Class) (ω) (hω : ω ∈ T k) : rec k.1 ω=k.2.1 :=
    hrecord k.1 k.2.1 (leaf k) ((L k.1 k.2.1).get_mem k.2.2) ω hω
  have hclassGeneric (k : Class) (ω) (hω : ω ∈ T k) : ω ∈ Generic := by
    have hh := (Finset.mem_filter.mp ((hleafData k).1 hω)).1
    simp only [Generic,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_add,Set.mem_toFinset] at hh ⊢
    convert hh using 1 <;> congr!
  have hclassPositive (k : Class) (ω) (hω : ω ∈ T k) : 0 < ∏ j, μ j (ω j) :=
    (Finset.mem_filter.mp (hclassGeneric k ω hω)).2.1
  have hclassPhysical (k : Class) (ω) (hω : ω ∈ T k) (j : Fin scales.m) :
      ω j ∈ canonicalMainCell data (packet j) := by
    by_contra hj
    have hz : (∏ i, μ i (ω i))=0 := Finset.prod_eq_zero (Finset.mem_univ j) (by
      dsimp only [μ]
      rw [if_neg hj])
    exact (ne_of_gt (hclassPositive k ω hω)) hz
  have hclassDepth (k : Class) : (Module.finrank (ZMod 2) (code k):ℝ) ≤
      136*((R:ℝ)*Real.log R/Real.log N) := by
    have hh := (hleafData k).2.2.1
    convert hh using 1 <;> field_simp <;> ring
  have hclassMass (k : Class) : Real.exp (-102*(R:ℝ)*Real.log R) ≤
      ∑ ω ∈ T k, ∏ j, μ j (ω j) := by
    have hh := (hleafData k).2.2.2.2
    convert hh using 1 <;> congr 1 <;> ring
  have hclassMassPositive (k : Class) : 0 < ∑ ω ∈ T k, ∏ j, μ j (ω j) :=
    (Real.exp_pos _).trans_le (hclassMass k)
  have hclassNonempty (k : Class) : (T k).Nonempty := by
    by_contra hh
    have hp := hclassMassPositive k
    rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hp
    exact (lt_irrefl 0) hp
  choose basePacket hbasePacket using hclassNonempty
  have hclassLabelSum (k : Class) (ω) (hω : ω ∈ T k) :
      (∑ j, vertexLabel G (ω j))=(∑ j, vertexLabel G (basePacket k j)) :=
    (hrec k.1 ω (basePacket k) ((hclassRec k ω hω).trans
      (hclassRec k (basePacket k) (hbasePacket k)).symm)).2.2.1
  have hRawPacket (ω : Fin scales.m → Fin N)
      (hω : ∀ j, ω j ∈ canonicalMainCell data (packet j)) :
      U.subtype (∑ j, raw (ω j))=(∑ j, vertexLabel G (ω j))-(scales.m:ℕ) • data.a := by
    have hpoint (j) : (raw (ω j) : LabelSpace G)=vertexLabel G (ω j)-data.a := by
      have hx : ω j ∈ data.X := data.bank_subset (.inl (packet j))
        ((mem_traceCell _ _ _ _ _).mp (hω j)).1
      simp only [raw,canonicalBankRaw,recenteredLabels,dif_pos hx]
    rw [map_sum]
    change (∑ j, (raw (ω j) : LabelSpace G))=_
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  have hclassRawSum (k : Class) (ω) (hω : ω ∈ T k) :
      (∑ j, raw (ω j))=∑ j, raw (basePacket k j) := by
    apply U.subtype_injective
    rw [hRawPacket ω (hclassPhysical k ω hω),
      hRawPacket (basePacket k) (hclassPhysical k (basePacket k) (hbasePacket k)),
      hclassLabelSum k ω hω]
  let W := fun k : Class => (∑ j, raw (basePacket k j))+(∑ a, raw (k.1 a))
  have hSumRecord (k : Class) (ω : Ω) (hω : ω ∈ S k) : f ω=W k := by
    obtain ⟨_,hξ,hT⟩ := Finset.mem_filter.mp hω
    dsimp only [f]
    rw [Fintype.sum_sum_type]
    change (∑ j, raw (packetTuple ω j))+(∑ a, raw (exteriorTuple ω a))=W k
    rw [hξ,hclassRawSum k (packetTuple ω) hT]
  have hclassParity (k : Class) (ω) (hω : ω ∈ T k) (j : Fin scales.m) :
      traceLinearForm G U (ω j) (v-W k)+(scales.ell:ZMod 2)*traceConstant G data.a (ω j)=
        parity k.1 (basePacket k) j := by
    have hh := congrFun ((hrec k.1 ω (basePacket k) ((hclassRec k ω hω).trans
      (hclassRec k (basePacket k) (hbasePacket k)).symm)).2.2.2) j
    change traceLinearForm G U (ω j)
      (-(∑ i, raw (ω i))-(∑ a, raw (k.1 a))-reserveSum)+
      (scales.ell:ZMod 2)*traceConstant G data.a (ω j)=_ at hh
    rw [hclassRawSum k ω hω] at hh
    have he : v-W k=-(∑ i, raw (basePacket k i))-(∑ a, raw (k.1 a))-reserveSum := by
      dsimp only [v,W]
      abel
    rwa [← he] at hh
  have hclassFlat (k : Class) (w : Fin scales.m → ZMod 2) (hw : w ∉ code k) (a : E × ZMod 2) :
      (∑ ω ∈ (T k).filter (fun ω => Fmap k.1 ω w=a), ∏ j, μ j (ω j)) ≤
        Real.exp (-Real.log N/16)*(∑ ω ∈ T k, ∏ j, μ j (ω j)) := by
    have hh := (hleafData k).2.2.2.1 w hw a
    have he : Real.exp (-(1/2:ℝ)*Real.log N/8)=Real.exp (-Real.log N/16) := by
      congr 1
      ring
    rw [he] at hh
    rw [Finset.sum_filter] at hh ⊢
    apply le_of_eq_of_le ?_ hh
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> first | rfl | tauto
  have hclassRegistered (k : Class) (ω) (hω : ω ∈ T k) (w) (hw : w ∈ code k) :
      Fmap k.1 ω w=registered k w := (hleafData k).2.1 ω hω w hw
  have hclassGenericForms (k : Class) (ω) (hω : ω ∈ T k) :
      ∀ w : Fin scales.m → ZMod 2, w ≠ 0 → (∑ j, w j • traceLinearForm G U (ω j)) ∉
        (D₀:Set E).toFinset+data.S+data.S :=
    (Finset.mem_filter.mp (hclassGeneric k ω hω)).2.2
  have hStructure (k : Class) := canonical_terminal_sum_record_protected_structure G pattern data
    hc₀ (zero_lt_one.trans_le scales.F_ge_one) (zero_lt_one.trans_le scales.z_ge_one)
    packet (T k) (∑ j, vertexLabel G (basePacket k j)) (Fmap k.1) (code k) (registered k)
    (hFmap k.1) (hclassMassPositive k) (hclassRegistered k) (by
      intro w hw a
      have hh := hclassFlat k w hw a
      rw [Finset.sum_filter] at hh ⊢
      apply le_of_eq_of_le ?_ hh
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> first | rfl | tauto) (hclassLabelSum k) (by
      intro ω hω w hw
      have hh := hclassGenericForms k ω hω w hw
      simp only [Finset.mem_add,Set.mem_toFinset] at hh ⊢
      exact hh)
  let Htrace := fun k : Class => (code k).map
    ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp (registered k))
  let D := fun k : Class => D₀ ⊔ Htrace k
  have hOnes (k : Class) : (fun _ : Fin scales.m => (1:ZMod 2)) ∈ code k := (hStructure k).1
  have hProtected (k : Class) : IsProtected (D k) data.S := (hStructure k).2.2.1
  have hDimension (k : Class) : Module.finrank (ZMod 2) (D k)=
      Fintype.card pattern.Q+Module.finrank (ZMod 2) (code k) := (hStructure k).2.2.2.2.2.1
  have hRegisteredD (k : Class) (w) (hw : w ∈ code k) : (registered k w).1 ∈ D k :=
    (hStructure k).2.2.2.2.2.2 w hw
  letI (k : Class) : Finite (Module.Dual (ZMod 2) (Htrace k)) := Module.finite_of_finite (ZMod 2)
  letI (k : Class) : Fintype (Module.Dual (ZMod 2) (Htrace k)) := Fintype.ofFinite _
  let Γ := fun k : Class => I → Module.Dual (ZMod 2) (Htrace k)
  let tag := fun (k : Class) (x : Rows) (i : I) => restrictedEvaluation (Htrace k) (raw (x i).val)
  let RowTag := fun (k : Class) (γ : Γ k) => {x : Rows // tag k x=γ}
  let leafLaw := fun (k : Class) (ω : Fin scales.m → Fin N) =>
    if ω ∈ T k then (∏ j, μ j (ω j))/(∑ η ∈ T k, ∏ j, μ j (η j)) else 0
  let mat := fun (x : Rows) (ω : Fin scales.m → Fin N) (i : I) (j : Fin scales.m) =>
    traceLinearForm G U (ω j) (raw (x i).val)+traceConstant G data.a (ω j)
  let RowFailure := fun (k : Class) (J : Finset (Fin scales.m)) (x : Rows) =>
    ∃ ω₀, 0 < leafLaw k ω₀ ∧ ∃ w : I → Fin (scales.m+1),
      (∀ i, (scales.m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*scales.m/3) ∧
      (∀ i, (∑ j, mat x ω₀ i j)=((w i:ℕ):ZMod 2)) ∧
      ¬∃ ω, 0 < leafLaw k ω ∧
        (∀ i j, j ∈ J → mat x ω i j=mat x ω₀ i j) ∧
        (∀ i, (Finset.univ.filter (fun j => mat x ω i j=1)).card=(w i:ℕ)) ∧
        ∀ j : {j : Fin scales.m // j ∉ J},
          |(∑ i, if mat x ω i j.val=1 then (1:ℝ) else 0)-
            (∑ i, (((w i:ℕ)-(J.filter (fun a => mat x ω₀ i a=1)).card:ℕ):ℝ)/
              Fintype.card {j : Fin scales.m // j ∉ J})| <
                9*Real.sqrt ((scales.ell:ℝ)*Real.log R)
  have hJRows (k : Class) (γ : Γ k) : ∃ J : Finset (Fin scales.m),
      (J.card:ℝ) ≤ A₀*((Module.finrank (ZMod 2) (code k):ℝ)+Real.log R)^2 ∧
      (J.card:ℝ) ≤ (scales.m:ℝ)/24 ∧
      ((Finset.univ.filter (fun z : RowTag k γ => g z.val=v-W k ∧ RowFailure k J z.val)).card:ℝ) ≤
        Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/32)*
          (Finset.univ.filter (fun z : RowTag k γ => g z.val=v-W k)).card := by
    by_cases hex : ∃ z : RowTag k γ, g z.val=v-W k
    · obtain ⟨z₀,hz₀⟩ := hex
      let α₀ := fun i : I => data.α (ordinary i)
      let αD := fun i : I => restrictedEvaluation (D k) (raw (z₀.val i).val)
      let cells := fun i : I => traceCell raw (data.B (.inl (ordinary i))) (D k) (αD i)
      have hD₀row (i : I) : (z₀.val i).val ∈
          traceCell raw (data.B (.inl (ordinary i))) D₀ (α₀ i) := (z₀.val i).property
      have hHrow (i : I) : (z₀.val i).val ∈
          traceCell raw (data.B (.inl (ordinary i))) (Htrace k) (γ i) := by
        apply (mem_traceCell _ _ _ _ _).mpr
        refine ⟨((mem_traceCell _ _ _ _ _).mp (hD₀row i)).1,?_⟩
        intro L
        exact congrArg (fun ψ : Module.Dual (ZMod 2) (Htrace k) => ψ L) (congrFun z₀.property i)
      obtain ⟨eProduct,heProduct⟩ := exists_additional_trace_product_equiv raw
        (fun i : I => data.B (.inl (ordinary i))) D₀ (Htrace k) α₀ γ
        (fun i => (z₀.val i).val) hD₀row hHrow
      let eTag : RowTag k γ ≃ {x : Rows // ∀ i, restrictedEvaluation (Htrace k) (raw (x i).val)=γ i} :=
        Equiv.subtypeEquivRight (fun _ => funext_iff)
      let eRows : RowTag k γ ≃ (∀ i, cells i) := eTag.trans eProduct
      have heRows (z : RowTag k γ) (i : I) : (eRows z i).val=(z.val i).val := heProduct (eTag z) i
      have hx₀ : (∑ i, raw (eRows z₀ i).val)=v-W k := by
        simp_rw [heRows]
        exact hz₀
      have hreplace := hcore N G F scales pattern data hrank hregGraph
        packet ordinary (code k) (Fmap k.1) (registered k) (T k)
        (hFmap k.1) (hclassDepth k) (hOnes k) (hclassMass k) (by
          intro w hw a
          have hh := hclassFlat k w hw a
          rw [Finset.sum_filter] at hh ⊢
          apply le_of_eq_of_le ?_ hh
          apply Finset.sum_congr rfl
          intro ω _
          split_ifs <;> first | rfl | tauto) (hclassRegistered k)
        (D k) (by have hh := (hDimension k).le; exact_mod_cast hh) (hProtected k) (hRegisteredD k)
        αD (v-W k) (parity k.1 (basePacket k)) (hclassParity k) (eRows z₀) hx₀
      obtain ⟨J,hJ,hJsmall,hprob⟩ := hreplace
      have hden : (0:ℝ) < (Finset.univ.filter (fun x : ∀ i, cells i =>
          (∑ i, raw (x i).val)=v-W k)).card := by
        exact_mod_cast (Finset.card_pos.mpr (show (Finset.univ.filter (fun x : ∀ i, cells i =>
          (∑ i, raw (x i).val)=v-W k)).Nonempty from
          ⟨eRows z₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx₀⟩⟩))
      have hcount := (div_le_iff₀ hden).mp hprob
      refine ⟨J,hJ,hJsmall,?_⟩
      convert hcount using 1
      · apply congrArg (fun n : ℕ => (n:ℝ))
        apply Finset.card_bij (fun z _ => eRows z)
        · intro z hz
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
          simp_rw [heRows]
          convert hz using 1 <;> congr!
        · intro z hz y hy h
          exact eRows.injective h
        · intro y hy
          refine ⟨eRows.symm y,?_,eRows.apply_symm_apply y⟩
          have hv (i : I) : ((eRows.symm y).val i).val=(y i).val := by
            simpa only [eRows.apply_symm_apply] using (heRows (eRows.symm y) i).symm
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
          dsimp only [g,RowFailure,mat,leafLaw]
          simp_rw [hv]
          convert hy using 1 <;> congr!
      · congr 1
        apply congrArg (fun n : ℕ => (n:ℝ))
        apply Finset.card_bij (fun z _ => eRows z)
        · intro z hz
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
          simp_rw [heRows]
          exact hz
        · intro z hz y hy h
          exact eRows.injective h
        · intro y hy
          refine ⟨eRows.symm y,?_,eRows.apply_symm_apply y⟩
          have hv (i : I) : ((eRows.symm y).val i).val=(y i).val := by
            simpa only [eRows.apply_symm_apply] using (heRows (eRows.symm y) i).symm
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
          dsimp only [g]
          simp_rw [hv]
          exact hy
    · refine ⟨∅,?_,?_,?_⟩
      · simp only [Finset.card_empty,Nat.cast_zero]
        exact mul_nonneg hA₀.le (sq_nonneg _)
      · simp only [Finset.card_empty,Nat.cast_zero]
        positivity
      · have hno (z : RowTag k γ) : ¬g z.val=v-W k := fun hz => hex ⟨z,hz⟩
        simp only [hno,false_and,Finset.filter_false,Finset.card_empty,Nat.cast_zero,mul_zero,le_refl]
  choose frozen hFrozenDimension hFrozenSize hRows using hJRows
  have hFrozenBound (k : Class) (γ : Γ k) : (frozen k γ).card ≤
      (A₀*136^2)*((R:ℝ)*Real.log R/Real.log N+Real.log R)^2 := by
    apply (hFrozenDimension k γ).trans
    have hsum : (Module.finrank (ZMod 2) (code k):ℝ)+Real.log R ≤
        136*((R:ℝ)*Real.log R/Real.log N+Real.log R) := by
      linarith only [hclassDepth k,scales.log_r_ge_one]
    have hsquare := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans scales.log_r_ge_one)) hsum 2
    calc
      A₀*((Module.finrank (ZMod 2) (code k):ℝ)+Real.log R)^2 ≤
          A₀*(136*((R:ℝ)*Real.log R/Real.log N+Real.log R))^2 :=
        mul_le_mul_of_nonneg_left hsquare hA₀.le
      _ = _ := by ring
  have hmatGraph (x : Rows) (ω : Fin scales.m → Fin N) (i : I) (j : Fin scales.m) :
      G.adjMatrix (ZMod 2) (ω j) (x i).val=mat x ω i j :=
    adjacency_eq_trace_record G data.X data.a data.ha (ω j) (x i).val
      (data.bank_subset (.inl (ordinary i)) ((mem_traceCell _ _ _ _ _).mp (x i).property).1)
  have hmatAdj (x : Rows) (ω : Fin scales.m → Fin N) (i : I) (j : Fin scales.m) :
      mat x ω i j=1 ↔ G.Adj (ω j) (x i).val := by
    rw [← hmatGraph]
    by_cases hh : G.Adj (ω j) (x i).val <;> simp [SimpleGraph.adjMatrix_apply,hh]
  have hLeafPositive (k : Class) (ω : Fin scales.m → Fin N) (hω : ω ∈ T k) : 0 < leafLaw k ω := by
    dsimp only [leafLaw]
    split_ifs
    exact div_pos (hclassPositive k ω hω) (hclassMassPositive k)
  have hLeafSupport (k : Class) (ω : Fin scales.m → Fin N) (hω : 0 < leafLaw k ω) : ω ∈ T k := by
    dsimp only [leafLaw] at hω
    split_ifs at hω with hm
    · exact hm
    · exact False.elim ((lt_irrefl (0:ℝ)) hω)
  have hbad (k : Class) (γ : Γ k) (z : RowTag k γ) (ω : Ω)
      (hω : ω ∈ S k) (_hρ : (0:ℝ) < 1) (_hvalid : g z.val=v-W k)
      (hBad : ¬Good (split.symm (ω,z.val))) : RowFailure k (frozen k γ) z.val := by
    obtain ⟨_,hξ,hT⟩ := Finset.mem_filter.mp hω
    let x := split.symm (ω,z.val)
    have hxRow (i : I) : (x (ordinary i)).val=(z.val i).val := by
      simpa only [split.apply_symm_apply] using
        congrArg Subtype.val ((hsright (split.symm (ω,z.val)) i).symm)
    have hxPacket (j : Fin scales.m) : (x (packet j)).val=packetTuple ω j := by
      have hh := congrArg Subtype.val ((hsleft (split.symm (ω,z.val)) (.inl j)).symm)
      simp only [split.apply_symm_apply] at hh
      change (x (packet j)).val=packetTuple ω j at hh
      exact hh
    have hxExterior (a : Exterior) : (x (exterior a)).val=k.1 a := by
      have hh := congrArg Subtype.val ((hsleft (split.symm (ω,z.val)) (.inr a)).symm)
      simp only [split.apply_symm_apply] at hh
      exact hh.trans (congrFun hξ a)
    by_contra hn
    apply hBad
    refine ⟨frozen k γ,hFrozenBound k γ,hFrozenSize k γ,?_⟩
    intro w hcentral hparityOld
    have hp (i : I) : (∑ j, mat z.val (packetTuple ω) i j)=((w i:ℕ):ZMod 2) := by
      calc
        _ = ∑ j, G.adjMatrix (ZMod 2) (packetTuple ω j) (z.val i).val :=
          Finset.sum_congr rfl (fun j _ => (hmatGraph z.val (packetTuple ω) i j).symm)
        _ = _ := by
          have hi := hparityOld i
          change (∑ j, G.adjMatrix (ZMod 2) (x (packet j)).val (x (ordinary i)).val)=_ at hi
          simpa only [hxPacket,hxRow] using hi
    dsimp only [RowFailure] at hn
    push_neg at hn
    obtain ⟨ωnew,hPos,hFrozen,hWeights,hFree⟩ :=
      hn (packetTuple ω) (hLeafPositive k (packetTuple ω) hT) w hcentral hp
    have hNewT := hLeafSupport k ωnew hPos
    let ωtyped := fun j : Fin scales.m =>
      (⟨ωnew j,hclassPhysical k ωnew hNewT j⟩ : canonicalMainCell data (packet j))
    have hrecords := hrec k.1 ωnew (packetTuple ω)
      ((hclassRec k ωnew hNewT).trans (hclassRec k (packetTuple ω) hT).symm)
    refine ⟨ωtyped,?_,?_,?_,?_,?_,?_⟩
    · intro i j hj
      change G.adjMatrix (ZMod 2) (ωnew j) (x (ordinary i)).val=
        G.adjMatrix (ZMod 2) (x (packet j)).val (x (ordinary i)).val
      rw [hxRow,hxPacket,hmatGraph z.val ωnew i j,hmatGraph z.val (packetTuple ω) i j]
      exact hFrozen i j hj
    · intro i
      change (Finset.univ.filter (fun j => G.Adj (ωnew j) (x (ordinary i)).val)).card=(w i:ℕ)
      rw [← hWeights i]
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hxRow]
      exact (hmatAdj z.val ωnew i j).symm
    · intro a
      change (Finset.univ.filter (fun j => G.Adj (x (exterior (outsideOrdinary a))).val (ωnew j))).card=
        (Finset.univ.filter (fun j => G.Adj (x (exterior (outsideOrdinary a))).val (x (packet j)).val)).card
      simp_rw [hxExterior,hxPacket]
      convert hrecords.1 a using 1 <;> congr!
    · intro j
      change (Finset.univ.filter (fun a => G.Adj (x (exterior (outsideOrdinary a))).val (ωnew j))).card=
        (Finset.univ.filter (fun a => G.Adj (x (exterior (outsideOrdinary a))).val (x (packet j)).val)).card
      simp_rw [hxExterior,hxPacket]
      convert hrecords.2.1 j using 1 <;> congr!
    · change (∑ j, vertexLabel G (ωnew j))=(∑ j, vertexLabel G (x (packet j)).val)
      simpa only [hxPacket] using hrecords.2.2.1
    · intro j
      have hNewAdj (i : I) : G.Adj (ωnew j.val) (z.val i).val ↔ mat z.val ωnew i j.val=1 :=
        (hmatAdj z.val ωnew i j.val).symm
      have hOldFilter (i : I) : (frozen k γ).filter (fun a =>
          G.Adj (x (packet a)).val (x (ordinary i)).val)=
          (frozen k γ).filter (fun a => mat z.val (packetTuple ω) i a=1) := by
        ext a
        simp only [Finset.mem_filter,hxPacket,hxRow]
        exact and_congr Iff.rfl (hmatAdj z.val (packetTuple ω) i a).symm
      change |(∑ i : I, if G.Adj (ωnew j.val) (x (ordinary i)).val then (1:ℝ) else 0)-
        (∑ i : I, (((w i:ℕ)-((frozen k γ).filter (fun a =>
          G.Adj (x (packet a)).val (x (ordinary i)).val)).card:ℕ):ℝ)/
            Fintype.card {a : Fin scales.m // a ∉ frozen k γ})| < _
      have hIndicator (i : I) :
          (if G.Adj (ωnew j.val) (x (ordinary i)).val then (1:ℝ) else 0)=
          (if mat z.val ωnew i j.val=1 then (1:ℝ) else 0) := by
        rw [hxRow]
        have hh := hNewAdj i
        split_ifs <;> first | rfl | tauto
      simp_rw [hOldFilter,hIndicator]
      exact hFree j
  have hbound := reference_packet_refined_class_failure_bound
    (Γ := Γ) (Row := fun k γ => RowTag k γ)
    (fun _ : Ω => (1:ℝ)) (by intro ω; norm_num) Z hZ f g v ν (by
      intro y
      apply Eq.trans (hνdef y)
      split_ifs <;> first | rfl | tauto) hmass S hS W hSumRecord tag
    (fun k γ => Equiv.refl (RowTag k γ))
    (fun k γ z => g z.val=v-W k) (fun k γ z => RowFailure k (frozen k γ) z.val)
    (fun y : Ω × Rows => ¬Good (split.symm y)) (by intro k γ z; rfl)
    (by
      intro k γ z ω hω hρ hv hb
      exact hbad k γ z ω hω hρ hv hb)
    (2*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R)))
    (Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/32)) (Real.exp_pos _).le
    (by
      apply le_of_eq_of_le ?_ houtside
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> first | rfl | tauto) (by
      intro k γ
      convert hRows k γ using 1 <;> congr!)
  apply le_of_eq_of_le ?_ hbound
  apply Finset.sum_bij (fun x _ => split x)
  · intro x _
    exact Finset.mem_univ _
  · intro x hx y hy h
    exact split.injective h
  · intro y hy
    exact ⟨split.symm y,Finset.mem_univ _,split.apply_symm_apply y⟩
  · intro x _
    simp only [ν,split.symm_apply_apply]
end BinaryAdjacencyRank
