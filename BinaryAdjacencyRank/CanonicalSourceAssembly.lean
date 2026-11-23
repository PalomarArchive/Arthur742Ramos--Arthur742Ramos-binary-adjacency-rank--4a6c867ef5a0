module
public import BinaryAdjacencyRank.CanonicalPacketReplacement
public import BinaryAdjacencyRank.CanonicalReferenceGoodSelection
public import BinaryAdjacencyRank.CanonicalReferenceParity
public import BinaryAdjacencyRank.CanonicalRegularExtraction
public import BinaryAdjacencyRank.ReplacementPacketColumnBound
public import BinaryAdjacencyRank.PhysicalControllerDegreeBounds
public import BinaryAdjacencyRank.PacketWeightBinaryParity
public import BinaryAdjacencyRank.SourceActualControllerError
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The actual canonical source construction contains an induced regular
graph at least as large as its ordinary-position count. -/
theorem eventually_canonical_source_regular_extraction (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10000) :
    ∀ᶠ R : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales (R:ℝ) (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern (R:ℝ) (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget R scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
      scales.g*scales.ell ≤ reg G := by
  obtain ⟨A,hA,hpacketBound⟩ := exists_uniform_canonical_packet_replacement
    c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ
  have hnat : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hpacketBound,hnat.eventually
    (eventually_canonical_reference_good_selection c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ
      (by linarith only [hκ])),
    hnat.eventually (eventually_source_packet_degree_error_budget 29 (1/6) (by norm_num) (by norm_num)),
    hnat.eventually eventually_source_actual_controller_error]
    with R hpacketAt hselect hcentral hcontroller
  intro N instN G F scales pattern data hrank hreg
  classical
  let Main := Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)
  let I := Fin (scales.ell/2) ⊕ Fin (scales.ell-scales.ell/2)
  have hcardI : Fintype.card I=scales.ell := by
    simp only [I,Fintype.card_sum,Fintype.card_fin]
    omega
  let ei : I ≃ Fin scales.ell := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hcardI)
  let ec : Fin scales.g × Fin scales.m ≃ Fin (scales.g*scales.m) := finProdFinEquiv
  let eo : Fin scales.g × I ≃ Fin (scales.g*scales.ell) :=
    (Equiv.prodCongr (Equiv.refl _) ei).trans finProdFinEquiv
  let group : Fin (scales.g*scales.ell) → Fin scales.g := fun o => (eo.symm o).1
  let cgroup : Fin (scales.g*scales.m) → Fin scales.g := fun c => (ec.symm c).1
  let row : Fin scales.g → I → Main := fun j i => .inr (eo (j,i))
  let pkt : Fin scales.g → Fin scales.m → Main := fun j k => .inl (ec (j,k))
  have hrow (j) : Function.Injective (row j) := by
    intro i i' he
    exact congrArg Prod.snd (eo.injective (Sum.inr.inj he))
  have hpkt (j) : Function.Injective (pkt j) := by
    intro k k' he
    exact congrArg Prod.snd (ec.injective (Sum.inl.inj he))
  let block : Fin scales.g → (I ⊕ Fin scales.m) ↪ Main := fun j => {
    toFun := Sum.elim (row j) (pkt j)
    inj' := by
      intro a b he
      cases a with
      | inl i =>
        cases b with
        | inl i' => exact congrArg Sum.inl (hrow j he)
        | inr k => exact False.elim (Sum.inr_ne_inl he)
      | inr k =>
        cases b with
        | inl i => exact False.elim (Sum.inl_ne_inr he)
        | inr k' => exact congrArg Sum.inr (hpkt j he) }
  let E (j : Fin scales.g) := {p : Main // p ∉ Set.range (block j)}
  letI (j : Fin scales.g) : Fintype (E j) := Fintype.ofFinite _
  have hframes (j : Fin scales.g) := exists_finite_block_frame (block j)
  choose frame hframeRow hframePacket hframeExterior using hframes
  let S : Fin scales.g → Finset (Fin (scales.g*scales.ell)) :=
    fun j => Finset.univ.image (fun i : I => eo (j,i))
  have hS (j : Fin scales.g) : (S j).card=scales.ell := by
    rw [Finset.card_image_of_injective]
    · simpa only [Finset.card_univ] using hcardI
    · intro i i' he
      exact congrArg Prod.snd (eo.injective he)
  have hSgroup (j : Fin scales.g) (o : Fin (scales.g*scales.ell)) : o ∈ S j ↔ group o=j := by
    constructor
    · intro ho
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ho
      simp only [group,eo.symm_apply_apply]
    · intro ho
      refine Finset.mem_image.mpr ⟨(eo.symm o).2,Finset.mem_univ _,?_⟩
      have hp : (j,(eo.symm o).2)=eo.symm o := Prod.ext ho.symm rfl
      rw [hp,eo.apply_symm_apply]
  let H (j : Fin scales.g) := Fintype.card {o : Fin (scales.g*scales.ell) // o ∉ S j}
  let outEq (j : Fin scales.g) : Fin (H j) ≃ {o : Fin (scales.g*scales.ell) // o ∉ S j} :=
    (Fintype.equivFin _).symm
  have houtside (j : Fin scales.g) (o : Fin (scales.g*scales.ell)) (ho : o ∉ S j) :
      (.inr o:Main) ∉ Set.range (block j) := by
    rintro ⟨i,hi⟩
    cases i with
    | inl i =>
      change Sum.inr (eo (j,i))=Sum.inr o at hi
      have hh : o ∈ S j := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Sum.inr.inj hi⟩
      exact ho hh
    | inr k => exact Sum.inl_ne_inr hi
  let outside (j : Fin scales.g) (a : Fin (H j)) : E j :=
    ⟨.inr (outEq j a).val,houtside j _ (outEq j a).property⟩
  have hH (j) : H j ≤ scales.g*scales.ell := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun o : Fin (scales.g*scales.ell) => o ∉ S j)
  let P : Fin scales.g → canonicalReferenceConfigurations data → Prop := fun z x =>
      ∃ J : Finset (Fin scales.m),
        (J.card:ℝ) ≤ A*((R:ℝ)*Real.log R/Real.log N+Real.log R)^2 ∧
        (J.card:ℝ) ≤ (scales.m:ℝ)/24 ∧
        ∀ w : I → Fin (scales.m+1),
          (∀ i, (scales.m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*scales.m/3) →
          (∀ i, (∑ j, G.adjMatrix (ZMod 2) (x (frame z (.inr (.inl j)))).val (x (frame z (.inl i))).val)=
            ((w i:ℕ):ZMod 2)) →
          ∃ ω : ∀ j : Fin scales.m, canonicalMainCell data (frame z (.inr (.inl j))),
            (∀ i j, j ∈ J → G.adjMatrix (ZMod 2) (ω j).val (x (frame z (.inl i))).val=
              G.adjMatrix (ZMod 2) (x (frame z (.inr (.inl j)))).val (x (frame z (.inl i))).val) ∧
            (∀ i, (Finset.univ.filter (fun j => G.Adj (ω j).val (x (frame z (.inl i))).val)).card=(w i:ℕ)) ∧
            (∀ a : Fin (H z),
              (Finset.univ.filter (fun j : Fin scales.m =>
                G.Adj (x (frame z (.inr (.inr (outside z a))))).val (ω j).val)).card=
              (Finset.univ.filter (fun j : Fin scales.m =>
                G.Adj (x (frame z (.inr (.inr (outside z a))))).val (x (frame z (.inr (.inl j)))).val)).card) ∧
            (∀ j : Fin scales.m,
              (Finset.univ.filter (fun a : Fin (H z) =>
                G.Adj (x (frame z (.inr (.inr (outside z a))))).val (ω j).val)).card=
              (Finset.univ.filter (fun a : Fin (H z) =>
                G.Adj (x (frame z (.inr (.inr (outside z a))))).val (x (frame z (.inr (.inl j)))).val)).card) ∧
            (∑ j, vertexLabel G (ω j).val)=(∑ j, vertexLabel G (x (frame z (.inr (.inl j)))).val) ∧
            ∀ j : {j : Fin scales.m // j ∉ J},
              |(∑ i : I, if G.Adj (ω j.val).val (x (frame z (.inl i))).val then (1:ℝ) else 0)-
                (∑ i : I,
                  (((w i:ℕ)-(J.filter (fun k =>
                    G.Adj (x (frame z (.inr (.inl k)))).val (x (frame z (.inl i))).val)).card:ℕ):ℝ)/
                    Fintype.card {j : Fin scales.m // j ∉ J})| <
                      9*Real.sqrt ((scales.ell:ℝ)*Real.log R)
  have hP (j : Fin scales.g) :
      (∑ x : canonicalReferenceConfigurations data, if ¬P j x then canonicalReferenceLaw data x else 0) ≤
        2*(Real.exp (-Real.log N/4)+2*Real.exp (-10*Real.log R))+
          Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/32) := by
    have hh := hpacketAt N G F scales pattern data hrank hreg (E j) (frame j) (H j) (hH j) (outside j)
    convert hh using 1 <;> congr!
  let packetSet (j : Fin scales.g) : Finset Main := Finset.univ.image (pkt j)
  let ownSet (j : Fin scales.g) : Finset Main := (S j).image Sum.inr
  let extSet (j : Fin scales.g) : Finset Main := (S j)ᶜ.image Sum.inr
  have hpacketCard (j) : (packetSet j).card=scales.m := by
    simp only [packetSet,Finset.card_image_of_injective _ (hpkt j),Finset.card_univ,Fintype.card_fin]
  have hownCard (j) : (ownSet j).card=scales.ell := by
    simpa only [ownSet,Finset.card_image_of_injective _ Sum.inr_injective] using hS j
  have hextCard (j) : (extSet j).card=scales.g*scales.ell-scales.ell := by
    simp only [extSet,Finset.card_image_of_injective _ Sum.inr_injective,Finset.card_compl,
      Fintype.card_fin,hS]
  have hOrdLarge : 2*scales.ell+1 ≤ scales.g*scales.ell := by
    have hh := scales.ordinary_large
    have he := scales.group_upper
    have hp : (0:ℝ) < scales.ell := by exact_mod_cast scales.ell_pos
    have hlt : (2:ℝ)*scales.ell < ((scales.g*scales.ell:ℕ):ℝ) := by linarith only [hh,he,hp]
    have hn : 2*scales.ell < scales.g*scales.ell := by exact_mod_cast hlt
    omega
  have hpStar (o : Fin (scales.g*scales.ell)) :
      (.inr o:Main) ∉ packetSet (group o) ∧
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-(1+(packetSet (group o)).card) ∧
      (packetSet (group o)).card=scales.m := by
    refine ⟨?_,?_,hpacketCard _⟩
    · rintro ho
      obtain ⟨k,hk,hk'⟩ := Finset.mem_image.mp ho
      exact Sum.inl_ne_inr hk'
    · rw [hpacketCard]
      have hm := scales.m_le_t
      omega
  have hoStar (c : Fin (scales.g*scales.m)) :
      (.inl c:Main) ∉ ownSet (cgroup c) ∧
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-(1+(ownSet (cgroup c)).card) ∧
      (ownSet (cgroup c)).card=scales.ell := by
    refine ⟨?_,?_,hownCard _⟩
    · rintro ho
      obtain ⟨o,ho,ho'⟩ := Finset.mem_image.mp ho
      exact Sum.inr_ne_inl ho'
    · rw [hownCard]
      omega
  have heStar (c : Fin (scales.g*scales.m)) :
      (.inl c:Main) ∉ extSet (cgroup c) ∧
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-(1+(extSet (cgroup c)).card) ∧
      ((extSet (cgroup c)).card:ℝ) ≤ 3*(R:ℝ) := by
    refine ⟨?_,?_,?_⟩
    · rintro ho
      obtain ⟨o,ho,ho'⟩ := Finset.mem_image.mp ho
      exact Sum.inr_ne_inl ho'
    · rw [hextCard]
      have ht : 0 < scales.g*scales.m := Nat.mul_pos scales.g_pos scales.m_pos
      omega
    · have hc : (extSet (cgroup c)).card ≤ scales.g*scales.ell := by rw [hextCard]; omega
      have hc' : ((extSet (cgroup c)).card:ℝ) ≤ ((scales.g*scales.ell:ℕ):ℝ) := by exact_mod_cast hc
      linarith only [hc',scales.ordinary_upper,scales.r_pos]
  obtain ⟨x,hxpos,hxP,hxOrd,hxPacket,hxOwn,hxExt,hxGroup⟩ :=
    hselect N G F scales pattern data hrank hreg
      (fun o => packetSet (group o)) (fun c => ownSet (cgroup c)) (fun c => extSet (cgroup c))
      hpStar hoStar heStar S (fun j => (hS j).le) P (by
        intro j
        convert hP j using 1 <;> congr!)
  let full := fun x : canonicalReferenceConfigurations data =>
    G.comap (Sum.elim (fun p => (x p).val) (fun a : pattern.R => data.reserve (pattern.baseline a)))
  let degree (o : Fin (scales.g*scales.ell)) := (full x).degree (.inl (.inr o))
  let oldWeight (j : Fin scales.g) (i : I) :=
    (Finset.univ.filter (fun k : Fin scales.m => G.Adj (x (pkt j k)).val (x (row j i)).val)).card
  have hOldSum (j : Fin scales.g) (i : I) :
      (∑ k : Fin scales.m, if G.Adj (x (pkt j k)).val (x (row j i)).val then (1:ℝ) else 0)=
        (oldWeight j i:ℝ) := by
    exact Finset.sum_boole (R := ℝ) _ _
  have hOldMean (j : Fin scales.g) (i : I) :
      |(oldWeight j i:ℝ)-(scales.m:ℝ)/2| ≤ 9*Real.sqrt ((scales.m:ℝ)*Real.log R) := by
    have hh := hxPacket (eo (j,i))
    have hg : group (eo (j,i))=j := by simp only [group,eo.symm_apply_apply]
    dsimp only at hh
    rw [hg,hpacketCard] at hh
    dsimp only [packetSet] at hh
    rw [Finset.sum_image] at hh
    · have hs : (∑ k : Fin scales.m, if G.Adj (x (.inr (eo (j,i)))).val (x (pkt j k)).val then (1:ℝ) else 0)=
          (oldWeight j i:ℝ) := by
        simp_rw [G.adj_comm]
        exact hOldSum j i
      rw [hs] at hh
      exact hh
    · intro k _ k' _ he
      exact hpkt j he
  have hmR : (scales.m:ℝ) ≤ (R:ℝ) := by
    apply scales.packet_upper.trans
    calc
      _ ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr (by linarith only [scales.log_r_ge_one])
      _ = (R:ℝ) := Real.exp_log scales.r_pos
  have hrootM : Real.sqrt ((scales.m:ℝ)*Real.log R) ≤ Real.sqrt ((R:ℝ)*Real.log R) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmR (zero_le_one.trans scales.log_r_ge_one))
  have hcentralBudget : 9*Real.sqrt ((scales.m:ℝ)*Real.log R)+20*Real.sqrt ((R:ℝ)*Real.log R) ≤
      (scales.m:ℝ)/6 := by
    have hh := hcentral scales.m scales.m_round
    nlinarith only [hh,hrootM]
  have hEven := canonical_positive_reference_even_degrees G pattern data x hxpos
  have hRequests (j : Fin scales.g) (i : I) :
      degree (eo (j,i)) ≤ oldWeight j i+pattern.target ∧
      (scales.m:ℝ)/3 ≤ (oldWeight j i+pattern.target-degree (eo (j,i)):ℕ) ∧
      ((oldWeight j i+pattern.target-degree (eo (j,i)):ℕ):ℝ) ≤ 2*scales.m/3 ∧
      (oldWeight j i+pattern.target-degree (eo (j,i)))%2=oldWeight j i%2 := by
    apply requested_packet_weight_central_parity scales.m (oldWeight j i) pattern.target (degree (eo (j,i)))
      (9*Real.sqrt ((scales.m:ℝ)*Real.log R)) (20*Real.sqrt ((R:ℝ)*Real.log R))
      (hOldMean j i) _ hcentralBudget pattern.target_even (hEven (.inl (.inr (eo (j,i)))))
    rw [abs_sub_comm]
    exact hxOrd (eo (j,i))
  let request (j : Fin scales.g) (i : I) : Fin (scales.m+1) :=
    ⟨oldWeight j i+pattern.target-degree (eo (j,i)),by
      apply Nat.lt_succ_iff.mpr
      have hh := (hRequests j i).2.2.1
      have hn : ((oldWeight j i+pattern.target-degree (eo (j,i)):ℕ):ℝ) ≤ scales.m := by
        linarith only [hh,(Nat.cast_nonneg scales.m : (0:ℝ) ≤ scales.m)]
      exact_mod_cast hn⟩
  have hXrow (j : Fin scales.g) (i : I) :
      (x (frame j (.inl i))).val=(x (row j i)).val := by rw [hframeRow]; rfl
  have hXpacket (j : Fin scales.g) (k : Fin scales.m) :
      (x (frame j (.inr (.inl k)))).val=(x (pkt j k)).val := by rw [hframePacket]; rfl
  have hXexterior (j : Fin scales.g) (a : Fin (H j)) :
      (x (frame j (.inr (.inr (outside j a))))).val=(x (.inr (outEq j a).val)).val := by
    rw [hframeExterior]
  have hChosen (j : Fin scales.g) : ∃ J : Finset (Fin scales.m),
      (J.card:ℝ) ≤ (scales.m:ℝ)/24 ∧
      ∃ y : ∀ k : Fin scales.m, canonicalMainCell data (frame j (.inr (.inl k))),
        (∀ i k, k ∈ J → G.adjMatrix (ZMod 2) (y k).val (x (row j i)).val=
          G.adjMatrix (ZMod 2) (x (pkt j k)).val (x (row j i)).val) ∧
        (∀ i, (Finset.univ.filter (fun k => G.Adj (y k).val (x (row j i)).val)).card=(request j i:ℕ)) ∧
        (∀ a : Fin (H j),
          (Finset.univ.filter (fun k : Fin scales.m => G.Adj (x (.inr (outEq j a).val)).val (y k).val)).card=
          (Finset.univ.filter (fun k : Fin scales.m => G.Adj (x (.inr (outEq j a).val)).val (x (pkt j k)).val)).card) ∧
        (∀ k : Fin scales.m,
          (Finset.univ.filter (fun a : Fin (H j) => G.Adj (x (.inr (outEq j a).val)).val (y k).val)).card=
          (Finset.univ.filter (fun a : Fin (H j) => G.Adj (x (.inr (outEq j a).val)).val (x (pkt j k)).val)).card) ∧
        ∀ k : {k : Fin scales.m // k ∉ J},
          |(∑ i : I, if G.Adj (y k.val).val (x (row j i)).val then (1:ℝ) else 0)-
            (∑ i : I, (((request j i:ℕ)-(J.filter (fun a =>
              G.Adj (x (pkt j a)).val (x (row j i)).val)).card:ℕ):ℝ)/
                Fintype.card {a : Fin scales.m // a ∉ J})| <
            9*Real.sqrt ((scales.ell:ℝ)*Real.log R) := by
    obtain ⟨J,hJdim,hJ,hcan⟩ := hxP j
    have hw (i) : (scales.m:ℝ)/3 ≤ (request j i:ℕ) ∧ ((request j i:ℕ):ℝ) ≤ 2*scales.m/3 :=
      ⟨(hRequests j i).2.1,(hRequests j i).2.2.1⟩
    have hparity (i) :
        (∑ k, G.adjMatrix (ZMod 2) (x (frame j (.inr (.inl k)))).val (x (frame j (.inl i))).val)=
          ((request j i:ℕ):ZMod 2) := by
      simp_rw [hXrow,hXpacket,SimpleGraph.adjMatrix_apply]
      rw [Finset.sum_boole]
      exact (requested_packet_weight_binary_parity (oldWeight j i) pattern.target (degree (eo (j,i)))
        (hRequests j i).1 pattern.target_even (hEven (.inl (.inr (eo (j,i)))))).symm
    obtain ⟨y,hFrozen,hWeight,hRow,hCol,hLabel,hFree⟩ := hcan (request j) hw hparity
    refine ⟨J,hJ,y,?_,?_,?_,?_,?_⟩
    · intro i k hk
      have hh := hFrozen i k hk
      simpa only [hXrow,hXpacket] using hh
    · intro i
      have hh := hWeight i
      simp_rw [hXrow] at hh
      convert hh using 1 <;> congr!
    · intro a
      have hh := hRow a
      simp_rw [hXexterior,hXpacket] at hh
      convert hh using 1 <;> congr!
    · intro k
      have hh := hCol k
      simp_rw [hXexterior,hXpacket] at hh
      convert hh using 1 <;> congr!
    · intro k
      have hh := hFree k
      simp_rw [hXrow,hXpacket] at hh
      convert hh using 1 <;> congr!
  choose frozen hFrozenSize y hFrozen hWeight hExteriorRows hExteriorCols hFree using hChosen
  let newCfg : canonicalReferenceConfigurations data := fun p => match p with
    | .inl c => ⟨(y (cgroup c) (ec.symm c).2).val,by
        have hc : pkt (cgroup c) (ec.symm c).2=(.inl c:Main) := by
          change Sum.inl (ec (ec.symm c))=Sum.inl c
          rw [ec.apply_symm_apply]
        have hi : frame (cgroup c) (.inr (.inl (ec.symm c).2))=(.inl c:Main) :=
          (hframePacket (cgroup c) (ec.symm c).2).trans hc
        exact (congrArg (fun B : Finset (Fin N) => (y (cgroup c) (ec.symm c).2).val ∈ B)
          (congrArg (canonicalMainCell data) hi)).mp (y (cgroup c) (ec.symm c).2).property⟩
    | .inr o => x (.inr o)
  have hNewController (j : Fin scales.g) (k : Fin scales.m) :
      (newCfg (pkt j k)).val=(y j k).val := by
    exact congrArg (fun p : Fin scales.g × Fin scales.m => (y p.1 p.2).val) (ec.symm_apply_apply (j,k))
  have hNewOrdinary (o : Fin (scales.g*scales.ell)) : (newCfg (.inr o)).val=(x (.inr o)).val := rfl
  let y₀ (j : Fin scales.g) (k : Fin scales.m) := (x (pkt j k)).val
  let y₁ (j : Fin scales.g) (k : Fin scales.m) := (y j k).val
  let ordinary (o : Fin (scales.g*scales.ell)) := (x (.inr o)).val
  let reserve (a : pattern.R) := data.reserve (pattern.baseline a)
  let allEquiv : ((Fin scales.g × Fin scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.R ≃
      Main ⊕ pattern.R := Equiv.sumCongr (Equiv.sumCongr ec (Equiv.refl _)) (Equiv.refl _)
  have hMap₀ : Sum.elim (Sum.elim (fun c : Fin scales.g × Fin scales.m => y₀ c.1 c.2) ordinary) reserve=
      (Sum.elim (fun p : Main => (x p).val) reserve) ∘ allEquiv := by
    funext a
    rcases a with (c | o) | a <;> rfl
  have hMap₁ : Sum.elim (Sum.elim (fun c : Fin scales.g × Fin scales.m => y₁ c.1 c.2) ordinary) reserve=
      (Sum.elim (fun p : Main => (newCfg p).val) reserve) ∘ allEquiv := by
    funext a
    rcases a with (⟨j,k⟩ | o) | a
    · exact (hNewController j k).symm
    · rfl
    · rfl
  have hDegree₀ (o : Fin (scales.g*scales.ell)) :
      (G.comap (Sum.elim (Sum.elim (fun c : Fin scales.g × Fin scales.m => y₀ c.1 c.2) ordinary) reserve)).degree
        (.inl (.inr o))=degree o := by
    rw [hMap₀]
    exact physical_degree_reindex G _ allEquiv (.inl (.inr o))
  have hDegree₁ (o : Fin (scales.g*scales.ell)) :
      (G.comap (Sum.elim (Sum.elim (fun c : Fin scales.g × Fin scales.m => y₁ c.1 c.2) ordinary) reserve)).degree
        (.inl (.inr o))=(full newCfg).degree (.inl (.inr o)) := by
    rw [hMap₁]
    exact physical_degree_reindex G _ allEquiv (.inl (.inr o))
  have hOldNat (j : Fin scales.g) (i : I) :
      (∑ k, if G.Adj (ordinary (eo (j,i))) (y₀ j k) then (1:ℕ) else 0)=oldWeight j i := by
    simp_rw [G.adj_comm]
    exact Finset.sum_boole _ _
  have hNewNat (j : Fin scales.g) (i : I) :
      (∑ k, if G.Adj (ordinary (eo (j,i))) (y₁ j k) then (1:ℕ) else 0)=(request j i:ℕ) := by
    simp_rw [G.adj_comm]
    rw [Finset.sum_boole]
    exact hWeight j i
  have hOutsideRows (o : Fin (scales.g*scales.ell)) (j : Fin scales.g) (hj : j ≠ group o) :
      (∑ k, if G.Adj (ordinary o) (y₁ j k) then (1:ℕ) else 0)=
        ∑ k, if G.Adj (ordinary o) (y₀ j k) then (1:ℕ) else 0 := by
    have ho : o ∉ S j := by rw [hSgroup]; exact Ne.symm hj
    let a := (outEq j).symm ⟨o,ho⟩
    have ha : (outEq j a).val=o := congrArg Subtype.val ((outEq j).apply_symm_apply ⟨o,ho⟩)
    have hh := hExteriorRows j a
    rw [ha] at hh
    simp only [Finset.sum_boole]
    convert hh using 1 <;> congr!
  have hOrdinaryCorrect : ∀ o : Fin (scales.g*scales.ell), (full newCfg).degree (.inl (.inr o))=pattern.target := by
    have hh := physical_simultaneous_packet_ordinary_degrees G y₀ y₁ ordinary reserve group pattern.target (by
      intro o
      rw [hDegree₀]
      have hi := eo.apply_symm_apply o
      have hs := hOldNat (eo.symm o).1 (eo.symm o).2
      have hr := (hRequests (eo.symm o).1 (eo.symm o).2).1
      rw [hi] at hs hr
      rw [hs]
      exact hr) (by
      intro o
      rw [hDegree₀]
      have hi := eo.apply_symm_apply o
      have hs := hOldNat (eo.symm o).1 (eo.symm o).2
      have hn := hNewNat (eo.symm o).1 (eo.symm o).2
      rw [hi] at hs hn
      rw [hs,hn]
      change oldWeight (eo.symm o).1 (eo.symm o).2+pattern.target-degree (eo (eo.symm o))=_
      rw [hi]) hOutsideRows
    intro o
    rw [← hDegree₁]
    exact hh o
  let oldEntry (j : Fin scales.g) (i : I) (k : Fin scales.m) : ℝ :=
    if G.Adj (x (pkt j k)).val (x (row j i)).val then 1 else 0
  let newEntry (j : Fin scales.g) (i : I) (k : Fin scales.m) : ℝ :=
    if G.Adj (y j k).val (x (row j i)).val then 1 else 0
  let width (j : Fin scales.g) : ℝ := ((frozen j)ᶜ).card
  have hwidthNat (j : Fin scales.g) : ((frozen j)ᶜ).card=scales.m-(frozen j).card := by
    simp only [Finset.card_compl,Fintype.card_fin]
  have hwidth (j : Fin scales.g) : (scales.m:ℝ)/2 ≤ width j ∧ 0 < width j := by
    have hj : (frozen j).card ≤ scales.m := by simpa only [Fintype.card_fin] using Finset.card_le_univ (frozen j)
    have he : width j=(scales.m:ℝ)-(frozen j).card := by
      dsimp only [width]
      rw [hwidthNat,Nat.cast_sub hj]
    have hm : (0:ℝ) < scales.m := by exact_mod_cast scales.m_pos
    rw [he]
    constructor <;> linarith only [hFrozenSize j,hm]
  have hFreeCard (j : Fin scales.g) : Fintype.card {k : Fin scales.m // k ∉ frozen j}=((frozen j)ᶜ).card := by
    simpa only [Finset.mem_compl] using Fintype.card_coe ((frozen j)ᶜ)
  have hFrozenAdj (j : Fin scales.g) (i : I) (k : Fin scales.m) (hk : k ∈ frozen j) :
      G.Adj (y j k).val (x (row j i)).val ↔ G.Adj (x (pkt j k)).val (x (row j i)).val := by
    have hh := hFrozen j i k hk
    by_cases hn : G.Adj (y j k).val (x (row j i)).val <;>
      by_cases ho : G.Adj (x (pkt j k)).val (x (row j i)).val <;>
      simp [SimpleGraph.adjMatrix_apply,hn,ho] at hh ⊢
  have hFrozenCount (j : Fin scales.g) (i : I) :
      ((frozen j).filter (fun k => G.Adj (x (pkt j k)).val (x (row j i)).val)).card ≤ (request j i:ℕ) := by
    have he : (frozen j).filter (fun k => G.Adj (x (pkt j k)).val (x (row j i)).val)=
        (frozen j).filter (fun k => G.Adj (y j k).val (x (row j i)).val) := by
      apply Finset.ext
      intro k
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hk,ha⟩
      · exact ⟨hk,(hFrozenAdj j i k hk).mpr ha⟩
      · exact ⟨hk,(hFrozenAdj j i k hk).mp ha⟩
    rw [he,← hWeight j i]
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hOldColumns (j : Fin scales.g) (k : Fin scales.m) :
      |(∑ i, oldEntry j i k)-(Fintype.card I:ℝ)/2| ≤
        9*Real.sqrt ((scales.ell:ℝ)*Real.log R) := by
    have hh := hxOwn (ec (j,k))
    have hg : cgroup (ec (j,k))=j := by simp only [cgroup,ec.symm_apply_apply]
    dsimp only at hh
    rw [hg,hownCard] at hh
    dsimp only [ownSet] at hh
    rw [Finset.sum_image] at hh
    · dsimp only [S] at hh
      rw [Finset.sum_image] at hh
      · rw [hcardI]
        exact hh
      · intro i _ i' _ he
        exact congrArg Prod.snd (eo.injective he)
    · intro o _ o' _ he
      exact Sum.inr.inj he
  let change (j : Fin scales.g) : ℝ := ∑ i, (((request j i:ℕ):ℝ)-(oldWeight j i:ℝ))
  have hChange (j : Fin scales.g) : |change j| ≤ 40*(R:ℝ)*Real.sqrt (Real.log R) := by
    have he : change j=∑ o ∈ S j, ((pattern.target:ℝ)-degree o) := by
      dsimp only [change,S]
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro i _
        change (((oldWeight j i+pattern.target-degree (eo (j,i)):ℕ):ℝ)-(oldWeight j i:ℝ))=_
        rw [Nat.cast_sub (hRequests j i).1,Nat.cast_add]
        ring
      · intro i _ i' _ he
        exact congrArg Prod.snd (eo.injective he)
    rw [he]
    exact hxGroup j
  have hOwnColumns (j : Fin scales.g) (k : Fin scales.m) :
      |(∑ i, newEntry j i k)-(scales.ell:ℝ)/2| ≤
        18*Real.sqrt ((scales.ell:ℝ)*Real.log R)+|change j|/width j := by
    have hh := replacement_packet_column_bound (oldEntry j) (newEntry j)
      (fun i => ((request j i:ℕ):ℝ)) (frozen j)
      (9*Real.sqrt ((scales.ell:ℝ)*Real.log R))
      (9*Real.sqrt ((scales.ell:ℝ)*Real.log R)) (hwidth j).2 (by positivity)
      (hOldColumns j) (by
        intro i k hk
        dsimp only [newEntry,oldEntry]
        have he := hFrozenAdj j i k hk
        split_ifs <;> first | rfl | tauto) (by
        intro k hk
        have hf := (hFree j ⟨k,hk⟩).le
        rw [hFreeCard] at hf
        have hc (i : I) :
            (((request j i:ℕ)-((frozen j).filter (fun a =>
              G.Adj (x (pkt j a)).val (x (row j i)).val)).card:ℕ):ℝ)=
              ((request j i:ℕ):ℝ)-∑ a ∈ frozen j, oldEntry j i a := by
          rw [Nat.cast_sub (hFrozenCount j i)]
          congr 1
          exact (Finset.sum_boole (R := ℝ) _ _).symm
        simp_rw [hc] at hf
        rw [← Finset.sum_div] at hf
        exact hf) k
    simp only [hcardI] at hh
    have he : (∑ i : I, (((request j i:ℕ):ℝ)-∑ a : Fin scales.m, oldEntry j i a))=change j := by
      dsimp only [change]
      apply Finset.sum_congr rfl
      intro i _
      change ((request j i:ℕ):ℝ)-(∑ a, if G.Adj (x (pkt j a)).val (x (row j i)).val then (1:ℝ) else 0)=_
      rw [hOldSum]
    rw [he] at hh
    convert hh using 1 <;> ring
  have hCastSum {T : Type} [Fintype T] (S : Finset T) (p : T → Prop) :
      (((∑ a ∈ S, if p a then (1:ℕ) else 0):ℕ):ℝ)=∑ a ∈ S, if p a then (1:ℝ) else 0 := by
    rw [Finset.sum_boole,Finset.sum_boole]
    simp only [Nat.cast_id]
  have hEnum (j : Fin scales.g) (f : Fin (scales.g*scales.ell) → ℕ) :
      (∑ a : Fin (H j), f (outEq j a).val)=∑ o ∈ (S j)ᶜ, f o := by
    calc
      _ = ∑ o : {o : Fin (scales.g*scales.ell) // o ∉ S j}, f o.val := (outEq j).sum_comp _
      _ = _ := by
        convert Finset.sum_coe_sort ((S j)ᶜ) f using 1 <;> congr! <;> simp only [Finset.mem_compl]
  have hOwnLoad (j : Fin scales.g) (k : Fin scales.m) :
      |(((∑ o ∈ S j, if G.Adj (y j k).val (ordinary o) then (1:ℕ) else 0):ℕ):ℝ)-(scales.ell:ℝ)/2| ≤
        18*Real.sqrt ((scales.ell:ℝ)*Real.log R)+|change j|/width j := by
    rw [hCastSum]
    dsimp only [S]
    rw [Finset.sum_image]
    · exact hOwnColumns j k
    · intro i _ i' _ he
      exact congrArg Prod.snd (eo.injective he)
  have hExteriorLoad (j : Fin scales.g) (k : Fin scales.m) :
      |(((∑ o ∈ (S j)ᶜ, if G.Adj (y j k).val (ordinary o) then (1:ℕ) else 0):ℕ):ℝ)-
        (((scales.g*scales.ell:ℕ):ℝ)-scales.ell)/2| ≤ 20*Real.sqrt ((R:ℝ)*Real.log R) := by
    have he : (∑ o ∈ (S j)ᶜ, if G.Adj (y j k).val (ordinary o) then (1:ℕ) else 0)=
        ∑ o ∈ (S j)ᶜ, if G.Adj (x (pkt j k)).val (ordinary o) then (1:ℕ) else 0 := by
      have hn := hEnum j (fun o => if G.Adj (ordinary o) (y j k).val then (1:ℕ) else 0)
      have ho := hEnum j (fun o => if G.Adj (ordinary o) (x (pkt j k)).val then (1:ℕ) else 0)
      have hh := hExteriorCols j k
      have hc : (∑ a : Fin (H j), if G.Adj (ordinary (outEq j a).val) (y j k).val then (1:ℕ) else 0)=
          ∑ a : Fin (H j), if G.Adj (ordinary (outEq j a).val) (x (pkt j k)).val then (1:ℕ) else 0 := by
        simp only [Finset.sum_boole]
        exact hh
      rw [hn,ho] at hc
      have h₁ (o) : (if G.Adj (y j k).val (ordinary o) then (1:ℕ) else 0)=
          (if G.Adj (ordinary o) (y j k).val then (1:ℕ) else 0) := by rw [G.adj_comm]
      have h₂ (o) : (if G.Adj (x (pkt j k)).val (ordinary o) then (1:ℕ) else 0)=
          (if G.Adj (ordinary o) (x (pkt j k)).val then (1:ℕ) else 0) := by rw [G.adj_comm]
      simp_rw [h₁,h₂]
      exact hc
    rw [he,hCastSum]
    have hh := hxExt (ec (j,k))
    have hg : cgroup (ec (j,k))=j := by simp only [cgroup,ec.symm_apply_apply]
    dsimp only at hh
    rw [hg,hextCard,Nat.cast_sub (by omega : scales.ell ≤ scales.g*scales.ell)] at hh
    dsimp only [extSet] at hh
    rw [Finset.sum_image] at hh
    · exact hh.trans (by nlinarith only [Real.sqrt_nonneg ((R:ℝ)*Real.log R)])
    · intro o _ o' _ he
      exact Sum.inr.inj he
  let t : ℝ := (scales.g*scales.m:ℕ)
  let M : ℝ := sourceCorrectionBudget R scales.g scales.m
  have ht : 0 < t := by
    dsimp only [t]
    exact_mod_cast Nat.mul_pos scales.g_pos scales.m_pos
  have htR : t ≤ (R:ℝ) := by
    apply scales.controller_upper.trans
    calc
      _ ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr (by linarith only [scales.log_r_ge_one])
      _ = (R:ℝ) := Real.exp_log scales.r_pos
  have hlogt : Real.log t ≤ Real.log R := Real.log_le_log ht htR
  have hReserveLoad (p : Main) :
      (∑ a : pattern.R, if G.Adj (newCfg p).val (reserve a) then (1:ℕ) else 0)=
        (pattern.H.comap (Sum.map id pattern.baseline)).degree (.inl p) := by
    have hd := (canonical_physical_reserve_degree_decomposition G pattern data newCfg pattern.baseline).2 p
    have hfull := (full newCfg).degree_eq_sum_if_adj (R := ℕ) (.inl p)
    have hmain := (G.comap (fun p => (newCfg p).val)).degree_eq_sum_if_adj (R := ℕ) p
    simp only [full,Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.elim_inl,Sum.elim_inr] at hfull hmain
    dsimp only [reserve]
    omega
  have hControllerCorrect (c : Fin (scales.g*scales.m)) :
      |(pattern.target:ℝ)-(full newCfg).degree (.inl (.inl c))| ≤ M := by
    let j := (ec.symm c).1
    let k := (ec.symm c).2
    have hc : ec (j,k)=c := ec.apply_symm_apply c
    have hy : (newCfg (.inl c)).val=(y j k).val := by
      have hh := hNewController j k
      change (newCfg (.inl (ec (j,k)))).val=(y j k).val at hh
      rwa [hc] at hh
    have hown := hOwnLoad j k
    have hext := hExteriorLoad j k
    have hres : |(((∑ a : pattern.R, if G.Adj (newCfg (.inl c)).val (reserve a) then (1:ℕ) else 0):ℕ):ℝ)-
        (0/2+pattern.controller_mean+0)| ≤ 4*Real.log R+128*M/t+1 := by
      rw [hReserveLoad]
      have hh := pattern.controller_calibration c
      dsimp only [M,t]
      simp only [zero_div,zero_add,add_zero]
      nlinarith only [hh,hlogt]
    have htarget : |(pattern.target:ℝ)-
        (((Fintype.card (Fin (scales.g*scales.ell)):ℝ)+
          Fintype.card (Fin (scales.g*scales.m))-1)/2+0/2+pattern.controller_mean+0)| ≤ 1 := by
      simpa only [Fintype.card_fin,zero_div,add_zero] using pattern.target_calibration
    have hbound := physical_controller_degree_error_bound G
      (fun c : Fin (scales.g*scales.m) => (newCfg (.inl c)).val) ordinary reserve (S j) c
      0 pattern.controller_mean 0
      (18*Real.sqrt ((scales.ell:ℝ)*Real.log R)+|change j|/width j)
      (20*Real.sqrt ((R:ℝ)*Real.log R)) (4*Real.log R+128*M/t+1) pattern.target
      (by simpa only [hS,hy] using hown)
      (by simpa only [hS,Fintype.card_fin,hy] using hext) hres htarget
    have hident : Sum.elim (Sum.elim (fun c : Fin (scales.g*scales.m) => (newCfg (.inl c)).val) ordinary) reserve=
        Sum.elim (fun p : Main => (newCfg p).val) reserve := by
      funext a
      rcases a with (c | o) | a <;> rfl
    rw [hident] at hbound
    simp only [Fintype.card_fin] at hbound
    apply hbound.trans
    have hM : t*(Real.log R)^2 ≤ M := Nat.le_ceil _
    have hmt : (scales.m:ℝ) ≤ t := by
      dsimp only [t]
      exact_mod_cast scales.m_le_t
    have hM₀ : 0 ≤ M := Nat.cast_nonneg _
    have hellR : (scales.ell:ℝ) ≤ (R:ℝ) := by linarith only [scales.group_upper,scales.r_pos]
    have hh := hcontroller scales.m t M (width j) (change j) scales.ell scales.m_round hmt hM
      (hwidth j).1 (hwidth j).2 ht hM₀ (Nat.cast_nonneg _) hellR (hChange j)
    convert hh using 1 <;> ring
  have hregular := canonical_regular_order_of_correction G pattern data newCfg hOrdinaryCorrect hControllerCorrect
  omega
end BinaryAdjacencyRank
