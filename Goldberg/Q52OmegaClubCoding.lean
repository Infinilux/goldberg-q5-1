import Goldberg.Q52OmegaJonsson
import Goldberg.Q52ClubMaster
import Goldberg.Q52FixedStratum
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! A literal countable-subset coloring when the colors are a
surjective image of the reals. The construction follows the
continuity-bit argument of Chan (2026), Prop. 4.5,
https://williamchan-math.github.io/papers/coding_anticoding_bounded_subset_cardinal.pdf
and works directly
over the internal omega-club basis without choosing a ladder system. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section Coding
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate OccBlock / occBlock_m[𝒞] (ω m n k) in M using I :=
  ⟪m ∈ ω ∧ n ∈ ω ∧ ∃ b, ordMul(b,ω,m) ∧ ordAdd(k,b,n)⟫

set_predicate OccCoordinate / occCoordinate_m[𝒞] (ω P k p) in M using I :=
  ⟪p ∈ P ∧ ∃ m n, kpair0_sat_l(p,m,n) ∧ OccBlock(ω,m,n,k)⟫

set_predicate OccCodeBit / occCodeBit_m[𝒞] (ω x i) in M using I :=
  ⟪∃ j zero k τ r a, (∀ u, u ∈ j ↔ u ∈ i ∨ u = i) ∧
    (∀ u ∈ zero, ⊥) ∧ OccBlock(ω,j,zero,k) ∧
    Or_subset_rank_d(x,τ,r) ∧ rd_entry0_sat_l(a,k,r) ∧
    ∀ u ∈ a, ∃ v ∈ x, u ∈ v ∧ v ∈ a⟫
end Coding

theorem occ_block_exists {ω m n τ : M.Domain} (hw : M.IsOmega ω)
    (mω : M.mem m ω) (nω : M.mem n ω) (hmul : M.IsOrdinalMultiplication J τ ω ω) :
    ∃ k, M.mem k τ ∧ OccBlock J ω m n k := by
  have ow := hw.isOrdinal (ZF.modelsKP z)
  obtain ⟨b,hb,_⟩ := ZF.ordinalMultiplication_existsUnique z J ω (ow.mem mω)
  obtain ⟨k,hk,_⟩ := ZF.ordinalAddition_existsUnique z J b (ow.mem nω)
  exact ⟨k,(ZF.ordinalMultiplication_mem_iff z J ow ow hmul).mpr ⟨m,mω,b,hb,n,nω,hk⟩,
    mω,nω,b,hb,hk⟩

theorem occ_block_unique {ω m n k k' : M.Domain} (hw : M.IsOmega ω)
    (h : OccBlock J ω m n k) (h' : OccBlock J ω m n k') : k = k' := by
  have ow := hw.isOrdinal (ZF.modelsKP z)
  obtain ⟨mω,nω,b,hb,hk⟩ := h
  obtain ⟨_,_,b',hb',hk'⟩ := h'
  obtain ⟨_,_,same⟩ := ZF.ordinalMultiplication_existsUnique z J ω (ow.mem mω)
  have e := (same b hb).trans (same b' hb').symm
  subst b'
  obtain ⟨_,_,same⟩ := ZF.ordinalAddition_existsUnique z J b (ow.mem nω)
  exact (same k hk).trans (same k' hk').symm

theorem occ_block_coords_unique {ω m n k m' n' : M.Domain}
    (hw : M.IsOmega ω) (h : OccBlock J ω m n k) (h' : OccBlock J ω m' n' k) :
    m = m' ∧ n = n' := by
  have ow := hw.isOrdinal (ZF.modelsKP z)
  obtain ⟨mω,nω,b,hb,hk⟩ := h
  obtain ⟨m'ω,n'ω,b',hb',hk'⟩ := h'
  exact ZF.ordinalMultiplication_block_coordinates_unique z J ow ⟨m,mω⟩
    (ow.mem mω) (ow.mem m'ω) hb hb' nω n'ω hk hk'

theorem occ_block_compare {ω m n k m' n' k' : M.Domain}
    (hw : M.IsOmega ω) (h : OccBlock J ω m n k) (h' : OccBlock J ω m' n' k') :
    M.mem k k' ↔ M.mem m m' ∨ (m = m' ∧ M.mem n n') := by
  have ow := hw.isOrdinal (ZF.modelsKP z)
  obtain ⟨mω,nω,b,hb,hk⟩ := h
  obtain ⟨m'ω,n'ω,b',hb',hk'⟩ := h'
  exact ZF.ordinalMultiplication_block_values_mem_iff z J ow ⟨m,mω⟩
    (ow.mem mω) (ow.mem m'ω) hb hb' nω n'ω hk hk'

theorem occ_block_total_coords {ω τ k : M.Domain} (hw : M.IsOmega ω)
    (hmul : M.IsOrdinalMultiplication J τ ω ω) (kτ : M.mem k τ) :
    ∃ m n, OccBlock J ω m n k := by
  have ow := hw.isOrdinal (ZF.modelsKP z)
  obtain ⟨m,mω,b,hb,n,nω,hk⟩ := (ZF.ordinalMultiplication_mem_iff z J ow ow hmul).mp kτ
  exact ⟨m,n,mω,nω,b,hb,hk⟩

theorem occ_countable_square {ω τ : M.Domain} (hw : M.IsOmega ω)
    (hmul : M.IsOrdinalMultiplication J τ ω ω) :
    M.Equinumerous J τ ω := by
  let kp := ZF.modelsKP z
  have ow := hw.isOrdinal kp
  obtain ⟨zero,hzero,zω⟩ := hw.1.1
  obtainₛ P,hP := ⟪ω × ω⟫ using J
  obtainₛ f,ff,fr := ⟪k ∈ τ ↦ p ∈ P | OccCoordinate(ω,P,k,p)⟫ using J
  case total =>
    intro k kτ
    obtain ⟨m,n,h⟩ := occ_block_total_coords z hw hmul kτ
    obtain ⟨p,pr⟩ := (kp_pair_l kp).total m n
    exact ⟨p,(hP p).mpr ⟨m,h.1,n,h.2.1,pr⟩,m,n,pr,h⟩
  case unique =>
    intro k _ p q hp hq
    obtain ⟨_,m,n,pr,h⟩ := hp
    obtain ⟨_,m',n',qr,h'⟩ := hq
    obtain ⟨rfl,rfl⟩ := occ_block_coords_unique z hw h h'
    exact kpair_unique_l M z.1 pr qr
  case bound =>
    intro k p _ hp
    exact hp.1
  have fi : M.IsSetInjectionFromTo J f τ P := ⟨ff,fun k l p kp lp => by
    obtain ⟨_,_,m,n,pr,h⟩ := (fr k p).mp kp
    obtain ⟨_,_,m',n',qr,h'⟩ := (fr l p).mp lp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr qr
    exact occ_block_unique z hw h h'⟩
  obtain ⟨id,hid⟩ := ZF.exists_inclusionInjection z J (show M.MemberSubset ω ω from fun _ h => h)
  have ic : M.IsInfiniteCardinal J ω ω := ⟨ZF.omega_cardinal_l J z hw,id,hid⟩
  obtain ⟨i,ii⟩ := ZF.infinite_product_l J z hw ic ⟨id,hid⟩ ⟨id,hid⟩ hP
  have small := ZF.exists_compositionInjection z J fi ii
  obtain ⟨b,hb,_⟩ := ZF.ordinalMultiplication_existsUnique z J ω (ow.mem zω)
  have be := z.1.eq_of_same_members b zero (fun x => ⟨fun h => ((ZF.ordinalMultiplication_zero_iff z J ow hzero).mp hb x h).elim,
    fun h => (hzero x h).elim⟩)
  have τo := ZF.ordinalMultiplication_isOrdinal z J ow ow hmul
  have ωτ : M.MemberSubset ω τ := by
    intro n nω
    have add : M.IsOrdinalAddition J n b n := by
      obtain ⟨v,hv,_⟩ := ZF.ordinalAddition_existsUnique z J b (ow.mem nω)
      have e := ZF.ordinalAddition_empty_left z J (fun a h => hzero a (be ▸ h)) n (ow.mem nω) v hv
      exact e ▸ hv
    exact (ZF.ordinalMultiplication_mem_iff z J ow ow hmul).mpr ⟨zero,zω,b,hb,n,nω,add⟩
  have big := ZF.exists_inclusionInjection z J ωτ
  exact ZF.equinumerous_of_cardinalLessOrEqual z J small big

theorem occ_square_below {ω τ δ : M.Domain} (hw : M.IsOmega ω)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (hmul : M.IsOrdinalMultiplication J τ ω ω) : M.mem τ δ := by
  let kp := ZF.modelsKP z
  have ow := hw.isOrdinal kp
  have ot := ZF.ordinalMultiplication_isOrdinal z J ow ow hmul
  obtain ⟨g,gi⟩ := occ_countable_square z hw hmul
  have no := ZF.cardinal_not_le_member_l J z reg.1 wd
  rcases KP.ordinal_trichotomy_l kp ot reg.1.1 with eq | lt | gt
  · exact (no ⟨g,eq ▸ gi.1⟩).elim
  · exact lt
  · obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J (ot.transitive δ gt)
    exact (no (ZF.exists_compositionInjection z J hi gi.1)).elim

def OccEnum (δ C f : M.Domain) : Prop :=
  M.IsSetBijectionFromTo J f δ C ∧
    ∀ i j a b, M.mem i j → M.PairMember J i a f → M.PairMember J j b f → M.mem a b

theorem occ_unbounded_enum {δ C : M.Domain}
    (reg : M.IsRegularCardinal J δ)
    (sub : M.MemberSubset C δ)
    (un : ∀ b, M.mem b δ → ∃ c, M.mem c C ∧ M.mem b c) :
    ∃ f, OccEnum z δ C f := by
  have od := reg.1.1
  obtain ⟨a,r,rank⟩ := or_subset_rank_l J z od sub
  obtain ⟨f,fb,read⟩ := ZF.exists_inverseBijectionWithPairs z J rank.2.1
  have aSub := (or_subset_rank_below_l J z od sub rank).2
  have eq : a = δ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rank.1 od with eq | lt | gt
    · exact eq
    · obtain ⟨b,bδ,bnd⟩ := ZF.ord_range_bound_l J z reg lt
        (ZF.exists_inclusionInjection z J (fun _ h => h)) (fb.1.1.mono_target_l J sub)
      obtain ⟨x,xC,bx⟩ := un b bδ
      obtain ⟨i,ia,ix⟩ := fb.2 x xC
      exact (KP.mem_irrefl_d (ZF.modelsKP z) b ((od.mem bδ).transitive x (bnd.output_mem_of_pairMember ix) b bx)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) δ (aSub δ gt)).elim
  subst a
  refine ⟨f,fb,fun i j a b ij ia jb => ?_⟩
  obtain ⟨v,vC,vb,vi⟩ := (rank.2.2 b j ((read j b).mp jb) i).mp ij
  have e := rank.2.1.1.2 v a i vi ((read i a).mp ia)
  exact e ▸ vb

theorem occ_enum_block_cofinal {ω δ C τ f m j zero k a : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (Cclub : OmegaClub J ω δ C) (enum : OccEnum z δ C f)
    (hmul : M.IsOrdinalMultiplication J τ ω ω)
    (mω : M.mem m ω) (jω : M.mem j ω) (succ : M.SuccessorOf j m)
    (zω : M.mem zero ω) (ze : ∀ x, ¬ M.mem x zero)
    (boundary : OccBlock J ω j zero k) (ka : M.PairMember J k a f) :
    ∀ u, M.mem u a → ∃ n v q, OccBlock J ω m n q ∧ M.PairMember J q v f ∧ M.mem u v := by
  let kp := ZF.modelsKP z
  have ow := hw.isOrdinal kp
  have od := reg.1.1
  have τδ := occ_square_below z hw wd reg hmul
  have ff := enum.1.1.1
  obtainₛ h,hf,hr := ⟪n ∈ ω ↦ v ∈ δ | ∃ q, OccBlock(ω,m,n,q) ∧ rd_entry0_sat_l(q,v,f)⟫ using J
  case total =>
    intro n nω
    obtain ⟨q,qτ,qmn⟩ := occ_block_exists z hw mω nω hmul
    obtain ⟨v,_,qv⟩ := ff.2.2 q (od.transitive τ τδ q qτ)
    exact ⟨v,q,qmn,qv⟩
  case unique =>
    intro n _ v w hv hw'
    obtain ⟨q,qmn,qv⟩ := hv
    obtain ⟨q',q'mn,q'w⟩ := hw'
    obtain rfl := occ_block_unique z hw qmn q'mn
    exact ff.1.2 q v w qv q'w
  case bound =>
    intro n v _ hv
    exact Cclub.1 v (ff.output_mem_of_pairMember hv.choose_spec.2)
  have strict : MasterStrictMap z h ω δ := ⟨hf,fun i j u v ij iu jv => by
    obtain ⟨_,p,ip,pu⟩ := (hr i u).mp iu
    obtain ⟨_,q,jq,qv⟩ := (hr j v).mp jv
    exact enum.2 p q u v ((occ_block_compare z hw ip jq).mpr (.inr ⟨rfl,ij⟩)) pu qv⟩
  have lw : M.IsLimitOrdinal ω := ⟨ow,⟨zero,zω⟩,fun n nω => by
    obtain ⟨i,si,iw⟩ := hw.1.2 n nω
    exact ⟨i,iw,si.predecessor_mem⟩⟩
  have oreg : M.IsRegularCardinal J ω := (ZF.cf_omega_countable_l J z hw).mpr
    ⟨ω,⟨lw,fun _ h => h,fun n => ⟨fun nω => lw.2.2 n nω,
      fun ⟨i,iw,ni⟩ => ow.transitive i iw n ni⟩⟩,
      ZF.exists_inclusionInjection z J (show M.MemberSubset ω ω from fun _ h => h)⟩
  obtain ⟨θ,θδ,cfθ,_,cut,below⟩ := master_range_sup z oreg reg wd strict
  have aδ := Cclub.1 a (ff.output_mem_of_pairMember ka)
  have θa : M.MemberSubset θ a := by
    intro u uθ
    obtain ⟨n,v,nω,nv,uv⟩ := (cut u).mp uθ
    obtain ⟨_,q,qmn,qv⟩ := (hr n v).mp nv
    have qk : M.mem q k := (occ_block_compare z hw qmn boundary).mpr (.inl succ.predecessor_mem)
    exact (od.mem aδ).transitive v (enum.2 q k v a qk qv ka) u uv
  have θC : M.mem θ C := by
    refine Cclub.2.2 θ θδ cfθ.hasCofinalSequence (fun u uθ => ?_)
    obtain ⟨n,v,nω,nv,uv⟩ := (cut u).mp uθ
    obtain ⟨_,q,qmn,qv⟩ := (hr n v).mp nv
    exact ⟨v,below n v nv,uv,ff.output_mem_of_pairMember qv⟩
  obtain ⟨i,iδ,iθ⟩ := enum.1.2 θ θC
  have qlt (n : M.Domain) (nω : M.mem n ω) (q : M.Domain) (qmn : OccBlock J ω m n q) :
      M.mem q i := by
    have qo := occ_block_exists z hw mω nω hmul
    obtain ⟨q',q'τ,h⟩ := qo
    obtain rfl := occ_block_unique z hw qmn h
    have qδ := od.transitive τ τδ q q'τ
    obtain ⟨v,_,qv⟩ := ff.2.2 q qδ
    have nv := (hr n v).mpr ⟨nω,q,qmn,qv⟩
    have vθ := below n v nv
    rcases od.compare_eq_l z.1 qδ iδ with eq | lt | gt
    · have e := ff.1.2 i v θ (eq ▸ qv) iθ
      exact (KP.mem_irrefl_d kp θ (e ▸ vθ)).elim
    · exact lt
    · have bad := enum.2 i q θ v gt iθ qv
      exact (KP.mem_irrefl_d kp θ ((od.mem θδ).transitive v vθ θ bad)).elim
  have noGap : a = θ := by
    rcases od.compare_eq_l z.1 θδ aδ with eq | lt | gt
    · exact eq.symm
    · have kδ := ff.input_mem_of_pairMember ka
      have ik : M.mem i k := by
        rcases od.compare_eq_l z.1 iδ kδ with e | ik | ki
        · exact (KP.mem_irrefl_d kp θ ((ff.1.2 k θ a (e ▸ iθ) ka).symm ▸ lt)).elim
        · exact ik
        · have bad := enum.2 k i a θ ki ka iθ
          exact (KP.mem_irrefl_d kp a ((od.mem aδ).transitive θ lt a bad)).elim
      have kτ : M.mem k τ := by
        obtain ⟨k',k'τ,h⟩ := occ_block_exists z hw jω zω hmul
        exact (occ_block_unique z hw boundary h).symm ▸ k'τ
      obtain ⟨m',n',h⟩ := occ_block_total_coords z hw hmul ((ZF.ordinalMultiplication_isOrdinal z J ow ow hmul).transitive k kτ i ik)
      rcases (occ_block_compare z hw h boundary).mp ik with m'j | ⟨_,n'z⟩
      · rcases (succ m').mp m'j with m'm | same
        · obtain ⟨q,_,qmn⟩ := occ_block_exists z hw mω zω hmul
          have iq := (occ_block_compare z hw h qmn).mpr (.inl m'm)
          exact (KP.mem_irrefl_d kp i ((od.mem iδ).transitive q (qlt zero zω q qmn) i iq)).elim
        · have e := z.1.eq_of_same_members m' m same
          have h' : OccBlock J ω m n' i := e ▸ h
          obtain ⟨n'',ss,n'ω'⟩ := hw.1.2 n' h'.2.1
          have n'n'' := ss.predecessor_mem
          obtain ⟨q,_,qmn⟩ := occ_block_exists z hw mω n'ω' hmul
          have iq := (occ_block_compare z hw h' qmn).mpr (.inr ⟨rfl,n'n''⟩)
          exact (KP.mem_irrefl_d kp i ((od.mem iδ).transitive q (qlt n'' n'ω' q qmn) i iq)).elim
      · exact (ze n' n'z).elim
    · exact (KP.mem_irrefl_d kp a (θa a gt)).elim
  intro u ua
  obtain ⟨n,v,_,nv,uv⟩ := (cut u).mp (noGap ▸ ua)
  obtain ⟨_,q,qmn,qv⟩ := (hr n v).mp nv
  exact ⟨n,v,q,qmn,qv,uv⟩

section ShiftCode
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate OccSucc / occSucc_m (j i) in M :=
  ⟪∀ u, u ∈ j ↔ u ∈ i ∨ u = i⟫
set_predicate OccSkip / occSkip_m (ω B m) in M :=
  ⟪∃ i ∈ ω, OccSucc(m,i) ∧ i ∉ B⟫
set_predicate OccShift / occShift_m[𝒞] (ω B k l) in M using I :=
  ⟪∃ m n s, OccBlock(ω,m,n,k) ∧ OccBlock(ω,m,s,l) ∧
    ((OccSkip(ω,B,m) ∧ OccSucc(s,n)) ∨ (¬ OccSkip(ω,B,m) ∧ s = n))⟫
end ShiftCode

theorem occ_succ_iff {i j : M.Domain} : OccSucc (M := M) j i ↔ M.SuccessorOf j i := Iff.rfl

include z in
theorem occ_succ_order {ω n n' s s' : M.Domain}
    (hw : M.IsOmega ω) (nω : M.mem n ω) (n'ω : M.mem n' ω)
    (sn : M.SuccessorOf s n) (sn' : M.SuccessorOf s' n') (nn' : M.mem n n') :
    M.mem s s' := by
  let kp := ZF.modelsKP z
  have ow := hw.isOrdinal kp
  have os := KP.successor_isOrdinal kp (ow.mem nω) sn
  have os' := KP.successor_isOrdinal kp (ow.mem n'ω) sn'
  have sub : M.MemberSubset s n' := by
    intro i is
    rcases (sn i).mp is with iN | same
    · exact (ow.mem n'ω).transitive n nn' i iN
    · exact (z.1.eq_of_same_members i n same).symm ▸ nn'
  rcases KP.ordinal_trichotomy_l kp os (ow.mem n'ω) with eq | lt | gt
  · exact eq.symm ▸ sn'.predecessor_mem
  · exact os'.transitive n' sn'.predecessor_mem s lt
  · exact (KP.mem_irrefl_d kp n' (sub n' gt)).elim

include z in
theorem occ_successor_pred_unique {ω i j k : M.Domain} (hw : M.IsOmega ω)
    (iw : M.mem i ω) (jw : M.mem j ω)
    (si : M.SuccessorOf k i) (sj : M.SuccessorOf k j) : i = j := by
  have ow := hw.isOrdinal (ZF.modelsKP z)
  rcases ow.compare_eq_l z.1 iw jw with eq | lt | gt
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) k (occ_succ_order z hw iw jw si sj lt)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) k (occ_succ_order z hw jw iw sj si gt)).elim

include z in
theorem occ_skip_bit {ω B m j : M.Domain} (hw : M.IsOmega ω) (mw : M.mem m ω)
    (succ : M.SuccessorOf j m) :
    OccSkip (M := M) ω B j ↔ ¬ M.mem m B := by
  constructor
  · rintro ⟨i,iw,si,no⟩
    have e := occ_successor_pred_unique z hw iw mw ((occ_succ_iff).mp si) succ
    exact e ▸ no
  · intro no
    exact ⟨m,mw,(occ_succ_iff).mpr succ,no⟩

theorem occ_shift_exists {ω τ B : M.Domain} (hw : M.IsOmega ω)
    (hmul : M.IsOrdinalMultiplication J τ ω ω) :
    ∃ f, MasterStrictMap z f τ τ ∧
      ∀ k l, M.PairMember J k l f ↔ M.mem k τ ∧ OccShift J ω B k l := by
  let kp := ZF.modelsKP z
  have ow := hw.isOrdinal kp
  have sameShift (m n s t : M.Domain)
      (hs : (OccSkip (M := M) ω B m ∧ OccSucc (M := M) s n) ∨
        (¬ OccSkip (M := M) ω B m ∧ M.SameMembers s n))
      (ht : (OccSkip (M := M) ω B m ∧ OccSucc (M := M) t n) ∨
        (¬ OccSkip (M := M) ω B m ∧ M.SameMembers t n)) : s = t := by
    rcases hs with ⟨h,hs⟩ | ⟨h,hs⟩
    · rcases ht with ⟨_,ht⟩ | ⟨hn,_⟩
      · exact Structure.SuccessorOf.eq z.1 ((occ_succ_iff).mp hs) ((occ_succ_iff).mp ht)
      · exact (hn h).elim
    · rcases ht with ⟨hn,_⟩ | ⟨_,ht⟩
      · exact (h hn).elim
      · exact (z.1.eq_of_same_members s n hs).trans (z.1.eq_of_same_members t n ht).symm
  obtainₛ f,ff,read := ⟪k ∈ τ ↦ l ∈ τ | OccShift(ω,B,k,l)⟫ using J
  case total =>
    intro k kτ
    obtain ⟨m,n,h⟩ := occ_block_total_coords z hw hmul kτ
    by_cases sk : OccSkip (M := M) ω B m
    · obtain ⟨n',ns,n'ω⟩ := hw.1.2 n h.2.1
      obtain ⟨l,_,h'⟩ := occ_block_exists z hw h.1 n'ω hmul
      exact ⟨l,m,n,n',h,h',.inl ⟨sk,(occ_succ_iff).mpr ns⟩⟩
    · exact ⟨k,m,n,n,h,h,.inr ⟨sk,fun _ => Iff.rfl⟩⟩
  case unique =>
    intro k _ l l' h h'
    obtain ⟨m,n,s,kc,lc,hs⟩ := h
    obtain ⟨m',n',t,kc',lc',ht⟩ := h'
    obtain ⟨rfl,rfl⟩ := occ_block_coords_unique z hw kc kc'
    obtain rfl := sameShift m n s t hs ht
    exact occ_block_unique z hw lc lc'
  case bound =>
    intro k l _ h
    obtain ⟨m,n,s,_,lc,_⟩ := h
    obtain ⟨l',l'τ,h'⟩ := occ_block_exists z hw lc.1 lc.2.1 hmul
    exact (occ_block_unique z hw lc h').symm ▸ l'τ
  refine ⟨f,⟨ff,fun k l p q kl kp lq => ?_⟩,read⟩
  obtain ⟨_,m,n,s,kc,pc,hs⟩ := (read k p).mp kp
  obtain ⟨_,m',n',t,lc,qc,ht⟩ := (read l q).mp lq
  apply (occ_block_compare z hw pc qc).mpr
  rcases (occ_block_compare z hw kc lc).mp kl with mm' | ⟨rfl,nn'⟩
  · exact .inl mm'
  · right
    refine ⟨rfl,?_⟩
    rcases hs with ⟨h,hs⟩ | ⟨h,hs⟩
    · rcases ht with ⟨_,ht⟩ | ⟨hn,_⟩
      · exact occ_succ_order z hw kc.2.1 lc.2.1 ((occ_succ_iff).mp hs) ((occ_succ_iff).mp ht) nn'
      · exact (hn h).elim
    · rcases ht with ⟨hn,_⟩ | ⟨_,ht⟩
      · exact (h hn).elim
      · exact (z.1.eq_of_same_members s n hs).symm ▸ (z.1.eq_of_same_members t n' ht).symm ▸ nn'

theorem occ_shift_row_at_least {ω B m n k l : M.Domain}
    (hw : M.IsOmega ω) (kc : OccBlock J ω m n k)
    (kl : OccShift J ω B k l) :
    ∃ s, OccBlock J ω m s l ∧ (n = s ∨ M.mem n s) := by
  obtain ⟨m',n',s,c,c',h⟩ := kl
  obtain ⟨rfl,rfl⟩ := occ_block_coords_unique z hw kc c
  exact ⟨s,c',h.elim (fun h => .inr ((occ_succ_iff).mp h.2).predecessor_mem)
    (fun h => .inl (z.1.eq_of_same_members s n h.2).symm)⟩

theorem occ_shift_same_boundary {ω B m j zero k l : M.Domain}
    (hw : M.IsOmega ω) (mω : M.mem m ω) (succ : M.SuccessorOf j m)
    (mB : M.mem m B) (kc : OccBlock J ω j zero k)
    (kl : OccShift J ω B k l) : k = l := by
  obtain ⟨j',n',s,c,c',h⟩ := kl
  obtain ⟨rfl,rfl⟩ := occ_block_coords_unique z hw kc c
  rcases h with ⟨sk,_⟩ | ⟨_,e⟩
  · exact ((occ_skip_bit z hw mω succ).mp sk mB).elim
  · obtain rfl := z.1.eq_of_same_members s zero e
    exact occ_block_unique z hw kc c'

theorem occ_shift_dropped_boundary {ω B m j zero k l : M.Domain}
    (hw : M.IsOmega ω) (mω : M.mem m ω) (succ : M.SuccessorOf j m)
    (mB : ¬ M.mem m B) (kc : OccBlock J ω j zero k)
    (kl : OccShift J ω B k l) :
    ∃ s, M.SuccessorOf s zero ∧ OccBlock J ω j s l ∧ M.mem k l := by
  obtain ⟨j',n',s,c,c',h⟩ := kl
  obtain ⟨rfl,rfl⟩ := occ_block_coords_unique z hw kc c
  rcases h with ⟨_,hs⟩ | ⟨no,_⟩
  · exact ⟨s,(occ_succ_iff).mp hs,c',
      (occ_block_compare z hw kc c').mpr (.inr ⟨rfl,((occ_succ_iff).mp hs).predecessor_mem⟩)⟩
  · exact (no ((occ_skip_bit z hw mω succ).mpr mB)).elim

/-- A literal witness realizes every requested real as the pattern of
continuity at the ω-block boundaries inside one arbitrary ω-club. -/
theorem occ_realize_real {ω δ X S F C B : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (pres : Presentation J ω δ X S F) (club : OmegaClub J ω δ C)
    (_Bw : M.MemberSubset B ω) :
    ∃ x, M.mem x X ∧ M.MemberSubset x C ∧
      ∀ m, M.mem m ω → (OccCodeBit J ω x m ↔ M.mem m B) := by
  let kp := ZF.modelsKP z
  have ow := hw.isOrdinal kp
  have od := reg.1.1
  obtain ⟨zero,ze,zω⟩ := hw.1.1
  obtain ⟨τ,hmul,_⟩ := ZF.ordinalMultiplication_existsUnique z J ω ow
  have τδ := occ_square_below z hw wd reg hmul
  have oτ := ZF.ordinalMultiplication_isOrdinal z J ow ow hmul
  obtain ⟨e,enum⟩ := occ_unbounded_enum z reg club.1 club.2.1
  obtain ⟨h,hs,hr⟩ := occ_shift_exists z hw hmul (B:=B)
  have hδ := hs.1.mono_target_l J (od.transitive τ τδ)
  obtain ⟨s,sf,sread⟩ := ZF.exists_compositionFunction z J hδ enum.1.1.1
  have syn (i j a b : M.Domain) (ij : M.mem i j) (ia : M.PairMember J i a s)
      (jb : M.PairMember J j b s) : M.mem a b := by
    obtain ⟨_,u,iu,ua⟩ := (sread i a).mp ia
    obtain ⟨_,v,jv,vb⟩ := (sread j b).mp jb
    exact enum.2 u v a b (hs.2 i j u v ij iu jv) ua vb
  have syn' : MasterStrictMap z s τ δ := ⟨sf.mono_target_l J club.1,syn⟩
  obtainₛ x,xr := ⟪ranₛ(s)⟫ via sf
  have xC : M.MemberSubset x C := fun a ax =>
    sf.output_mem_of_pairMember ((xr a).mp ax).choose_spec
  have xδ : M.MemberSubset x δ := fun a ax => club.1 a (xC a ax)
  have si : M.IsSetInjectionFromTo J s τ x := ⟨⟨sf.1,sf.2.1,fun i iτ => by
    obtain ⟨a,_,ia⟩ := sf.2.2 i iτ
    exact ⟨a,(xr a).mpr ⟨i,ia⟩,ia⟩⟩,fun i j a ia ja => by
      rcases oτ.compare_eq_l z.1 (sf.input_mem_of_pairMember ia) (sf.input_mem_of_pairMember ja) with eq | lt | gt
      · exact eq
      · exact (KP.mem_irrefl_d kp a (syn i j a a lt ia ja)).elim
      · exact (KP.mem_irrefl_d kp a (syn j i a a gt ja ia)).elim⟩
  have sb : M.IsSetBijectionFromTo J s τ x := ⟨si,fun a ax => by
    obtain ⟨i,ia⟩ := (xr a).mp ax
    exact ⟨i,sf.input_mem_of_pairMember ia,ia⟩⟩
  obtain ⟨r,rb,rs⟩ := ZF.exists_inverseBijectionWithPairs z J sb
  have rank : Or_subset_rank_d J x τ r := by
    refine ⟨oτ,rb,fun a i ai j => ?_⟩
    have ia := (rs a i).mp ai
    constructor
    · intro ji
      obtain ⟨v,vx,jv⟩ := sb.1.1.2.2 j (oτ.transitive i (sf.input_mem_of_pairMember ia) j ji)
      exact ⟨v,vx,syn j i v a ji jv ia,(rs v j).mpr jv⟩
    · rintro ⟨v,vx,va,vj⟩
      have jv := (rs v j).mp vj
      rcases oτ.compare_eq_l z.1 (sf.input_mem_of_pairMember jv) (sf.input_mem_of_pairMember ia) with eq | lt | gt
      · exact (KP.mem_irrefl_d kp a ((sf.1.2 i v a (eq ▸ jv) ia) ▸ va)).elim
      · exact lt
      · exact (KP.mem_irrefl_d kp v ((od.mem (club.1 v (sf.output_mem_of_pairMember jv))).transitive a
          (syn i j a v gt ia jv) v va)).elim
  have countable : M.Equinumerous J x ω :=
    (show M.Equinumerous J x τ from ⟨r,rb⟩).trans z J (occ_countable_square z hw hmul)
  refine ⟨x,(pres.space x).mpr ⟨xδ,countable⟩,xC,fun m mω => ?_⟩
  obtain ⟨j,js,jω⟩ := hw.1.2 m mω
  obtain ⟨k,kτ,kc⟩ := occ_block_exists z hw jω zω hmul
  obtain ⟨l,lτ,kl⟩ := hs.1.2.2 k kτ
  obtain ⟨a,aC,la⟩ := enum.1.1.1.2.2 l (od.transitive τ τδ l lτ)
  have ka := (sread k a).mpr ⟨kτ,l,kl,la⟩
  have ak := (rs a k).mpr ka
  have shift := ((hr k l).mp kl).2
  constructor
  · intro bit
    obtain ⟨j',zero',k',τ',r',a',js',ze',kc',rank',ak',acc⟩ := bit
    have js'' : M.SuccessorOf j' m := js'
    obtain rfl := Structure.SuccessorOf.eq z.1 js js''
    have eq0 := z.1.eq_of_same_members zero' zero (fun u =>
      ⟨fun h => (ze' u h).elim,fun h => (ze u h).elim⟩)
    subst zero'
    obtain rfl := occ_block_unique z hw kc kc'
    have a'x := rank'.2.1.1.1.input_mem_of_pairMember ak'
    obtain ⟨b,bτ,a'b⟩ := rb.1.1.2.2 a' a'x
    have sameIndex := or_subset_rank_restrict_l J z od
      (show ∀ v, M.mem v x ↔ M.mem v x ∧ M.mem v δ from
        fun v => ⟨fun h => ⟨h,xδ v h⟩,And.left⟩) rank rank' a'b ak'
    obtain rfl := rb.1.2 a a' k ak (sameIndex ▸ a'b)
    apply Classical.byContradiction
    intro no
    obtain ⟨n,ns,lc,klt⟩ := occ_shift_dropped_boundary z hw mω js no kc shift
    obtain ⟨u,_,ku⟩ := enum.1.1.1.2.2 k (od.transitive τ τδ k kτ)
    have ua := enum.2 k l u a klt ku la
    obtain ⟨v,vx,uv,va⟩ := acc u ua
    obtain ⟨i,iv⟩ := (xr v).mp vx
    have iτ := sf.input_mem_of_pairMember iv
    have ik : M.mem i k := by
      rcases oτ.compare_eq_l z.1 iτ kτ with eq | lt | gt
      · exact (KP.mem_irrefl_d kp a ((sf.1.2 k v a (eq ▸ iv) ka) ▸ va)).elim
      · exact lt
      · exact (KP.mem_irrefl_d kp v ((od.mem (xδ v vx)).transitive a (syn k i a v gt ka iv) v va)).elim
    obtain ⟨m',p,ic⟩ := occ_block_total_coords z hw hmul iτ
    obtain ⟨_,t,it,tv⟩ := (sread i v).mp iv
    obtain ⟨n',tc,_⟩ := occ_shift_row_at_least z hw ic ((hr i t).mp it).2
    have tlt : M.mem t k := by
      rcases (occ_block_compare z hw ic kc).mp ik with mj | ⟨_,pzero⟩
      · exact (occ_block_compare z hw tc kc).mpr (.inl mj)
      · exact (ze p pzero).elim
    have vu := enum.2 t k v u tlt tv ku
    exact KP.mem_irrefl_d kp v ((od.mem (club.1 v (sf.output_mem_of_pairMember iv))).transitive u uv v vu)
  · intro mB
    have kl' := occ_shift_same_boundary z hw mω js mB kc shift
    have ka' : M.PairMember J k a e := kl'.symm ▸ la
    refine ⟨j,zero,k,τ,r,a,js,ze,kc,rank,ak,fun u ua => ?_⟩
    obtain ⟨n,v,p,pcode,pv,uv⟩ :=
      occ_enum_block_cofinal z hw wd reg club enum hmul mω jω js zω ze kc ka' u ua
    have pτ : M.mem p τ := (ZF.ordinalMultiplication_mem_iff z J ow ow hmul).mpr (by
      obtain ⟨mω,nω,b,hb,add⟩ := pcode
      exact ⟨m,mω,b,hb,n,nω,add⟩)
    obtain ⟨t,tτ,pt⟩ := hs.1.2.2 p pτ
    obtain ⟨s',sc',ge⟩ := occ_shift_row_at_least z hw pcode ((hr p t).mp pt).2
    obtain ⟨w,wC,tw⟩ := enum.1.1.1.2.2 t (od.transitive τ τδ t tτ)
    have pw := (sread p w).mpr ⟨pτ,t,pt,tw⟩
    have pk := (occ_block_compare z hw pcode kc).mpr (.inl js.predecessor_mem)
    have wa := syn p k w a pk pw ka
    have uw : M.mem u w := by
      rcases ge with eq | lt
      · subst s'
        have eq := occ_block_unique z hw pcode sc'
        subst t
        exact (enum.1.1.1.1.2 p v w pv tw) ▸ uv
      · have pt' := (occ_block_compare z hw pcode sc').mpr (.inr ⟨rfl,lt⟩)
        exact (od.mem (club.1 w wC)).transitive v (enum.2 p t v w pt' pv tw) u uv
    exact ⟨w,(xr w).mpr ⟨p,pw⟩,uw,wa⟩

section TotalCode
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate OccCodeSet / occCodeSet_m[𝒞] (ω x B) in M using I :=
  ⟪∀ m, m ∈ B ↔ m ∈ ω ∧ OccCodeBit(ω,x,m)⟫

set_predicate OccColor / occColor_m[𝒞] (ω P π x a) in M using I :=
  ⟪∃ B ∈ P, OccCodeSet(ω,x,B) ∧ rd_entry0_sat_l(B,a,π)⟫

end TotalCode

/-- Conditional all-color construction, with no internal AC:
if δ is an actual surjective image of P(ω), continuity bits give a
coloring of the full countable-sample carrier that is surjective on
the samples of EVERY ω-club. -/
theorem occ_color_surjective_on_every_club_range
    {ω δ η X S F P π : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (pres : Presentation J ω δ X S F)
    (power : M.IsPowerSetOf P ω)
    (pf : M.IsSetFunctionFromTo J π P η) (onto : M.IsSetSurjectiveOnto J π P η) :
    ∃ f, M.IsSetFunctionFromTo J f X η ∧
      ∀ C, OmegaClub J ω δ C → ∀ a, M.mem a η →
        ∃ x, M.mem x X ∧ M.MemberSubset x C ∧ M.PairMember J x a f := by
  obtainₛ f,ff,read := ⟪x ∈ X ↦ a ∈ η | OccColor(ω,P,π,x,a)⟫ using J
  case total =>
    intro x xX
    obtainₛ B,hB := ⟪m ∈ ω | OccCodeBit(ω,x,m)⟫ using J
    have BP := (power B).mpr (fun m mB => ((hB m).mp mB).1)
    obtain ⟨a,_,Ba⟩ := pf.2.2 B BP
    exact ⟨a,B,BP,hB,Ba⟩
  case unique =>
    intro x _ a b ha hb
    obtain ⟨A,AP,ar,Aa⟩ := ha
    obtain ⟨B,BP,br,Bb⟩ := hb
    obtain rfl := z.1.eq_of_same_members A B (fun m => (ar m).trans (br m).symm)
    exact pf.1.2 A a b Aa Bb
  case bound =>
    intro x a _ h
    exact pf.output_mem_of_pairMember h.choose_spec.2.2
  refine ⟨f,ff,fun C cc a aδ => ?_⟩
  obtain ⟨B,BP,Ba⟩ := onto a aδ
  have Bw := (power B).mp BP
  obtain ⟨x,xX,xC,bits⟩ := occ_realize_real z hw wd reg pres cc Bw
  have hc : OccCodeSet J ω x B := by
    intro m
    exact ⟨fun mB => ⟨Bw m mB,(bits m (Bw m mB)).mpr mB⟩,
      fun ⟨mw,h⟩ => (bits m mw).mp h⟩
  exact ⟨x,xX,xC,(read x a).mpr ⟨xX,B,BP,hc,Ba⟩⟩

theorem occ_color_surjective_on_every_club
    {ω δ X S F P π : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (pres : Presentation J ω δ X S F)
    (power : M.IsPowerSetOf P ω)
    (pf : M.IsSetFunctionFromTo J π P δ) (onto : M.IsSetSurjectiveOnto J π P δ) :
    ∃ f, M.IsSetFunctionFromTo J f X δ ∧
      ∀ C, OmegaClub J ω δ C → ∀ a, M.mem a δ →
        ∃ x, M.mem x X ∧ M.MemberSubset x C ∧ M.PairMember J x a f :=
  occ_color_surjective_on_every_club_range z hw wd reg pres power pf onto

/-- The exact full-sample notion used in this repository rules out a
surjection from the reals onto δ. This implication is about the
literal full countable subsets; restricting to order type ω would
lose the continuity-bit construction. -/
theorem omegaClubJonsson_no_real_surjection
    {ω δ P : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (jon : OmegaClubJonsson z ω δ)
    (power : M.IsPowerSetOf P ω) :
    ¬ ∃ π, M.IsSetFunctionFromTo J π P δ ∧ M.IsSetSurjectiveOnto J π P δ := by
  rintro ⟨π,ff,onto⟩
  obtain ⟨X,S,F,p⟩ := present J z ω δ
  obtain ⟨f,hf,full⟩ := occ_color_surjective_on_every_club z hw wd reg p power ff onto
  obtain ⟨i,C,iδ,cc,avoid⟩ := jon X S F p f hf
  obtain ⟨x,xX,xC,xi⟩ := full C cc i iδ
  exact avoid x xX xC xi


section ShapeCode
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate OccShape / occShape_m[𝒞] (x τ H) in M using I :=
  ⟪∃ r, Or_subset_rank_d(x,τ,r) ∧
    ∀ i, i ∈ H ↔ i ∈ τ ∧ ∃ a, rd_entry0_sat_l(a,i,r) ∧
      ∀ u ∈ a, ∃ v ∈ x, u ∈ v ∧ v ∈ a⟫

set_predicate OccShapeColor / occShapeColor_m[𝒞] (X f p a) in M using I :=
  ⟪∃ τ H x, kpair0_sat_l(p,τ,H) ∧ x ∈ X ∧
    OccShape(x,τ,H) ∧ rd_entry0_sat_l(x,a,f)⟫
end ShapeCode

theorem occ_countable_shape_exists {κ ω δ X S F P x : M.Domain}
    (hart : M.IsHartogsNumber J κ ω) (od : M.IsOrdinal δ)
    (pres : Presentation J ω δ X S F) (power : M.IsPowerSetOf P κ)
    (xX : M.mem x X) : ∃ τ H, M.mem τ κ ∧ M.mem H P ∧ OccShape J x τ H := by
  obtain ⟨xδ,eq⟩ := (pres.space x).mp xX
  obtain ⟨τ,r,rank⟩ := or_subset_rank_l J z od xδ
  obtain ⟨r',rb,_⟩ := ZF.exists_inverseBijectionWithPairs z J rank.2.1
  obtain ⟨g,gb⟩ := eq
  have tiny := ZF.exists_compositionInjection z J rb.1 gb.1
  have no := hart.not_cardinalLessOrEqual (ZF.modelsKP z)
  have τκ : M.mem τ κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rank.1 hart.1 with eq | lt | gt
    · exact (no (eq ▸ tiny)).elim
    · exact lt
    · obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection z J (rank.1.transitive κ gt)
      obtain ⟨h,hi⟩ := tiny
      exact (no (ZF.exists_compositionInjection z J ji hi)).elim
  obtainₛ H,hH := ⟪i ∈ τ | ∃ a, rd_entry0_sat_l(a,i,r) ∧
      ∀ u ∈ a, ∃ v ∈ x, u ∈ v ∧ v ∈ a⟫
  exact ⟨τ,H,τκ,(power H).mpr (fun i iH => hart.1.transitive τ τκ i ((hH i).mp iH).1),r,rank,hH⟩

/-- All abstract order/continuity shapes of countable samples are
coded in ONE fixed set, whose size bound is independent of δ.
A coloring depending only on such a shape cannot be surjective
onto arbitrary large regular cardinals. -/
theorem occ_shape_coloring_bound
    {ω κ P K Q θ δ X S F f : M.Domain}
    (hart : M.IsHartogsNumber J κ ω) (power : M.IsPowerSetOf P κ)
    (prod : M.IsCartesianProduct J K κ P) (qpow : M.IsPowerSetOf Q K)
    (cutoff : M.IsHartogsNumber J θ Q) (θδ : M.mem θ δ)
    (wd : M.mem ω δ) (od : M.IsOrdinal δ)
    (pres : Presentation J ω δ X S F)
    (ff : M.IsSetFunctionFromTo J f X δ)
    (respects : ∀ x y τ H a b, OccShape J x τ H → OccShape J y τ H →
      M.PairMember J x a f → M.PairMember J y b f → a = b) :
    ¬ M.IsSetSurjectiveOnto J f X δ := by
  intro onto
  obtainₛ g,gf,read := ⟪p ∈ K ↦ a ∈ δ |
    OccShapeColor(X,f,p,a) ∨ (a = ω ∧ (∀ b, ¬ OccShapeColor(X,f,p,b)))⟫ using J
  case total =>
    intro p pK
    by_cases ex : ∃ a, OccShapeColor J X f p a
    · obtain ⟨a,h⟩ := ex
      exact ⟨a,.inl h⟩
    · exact ⟨ω,.inr ⟨rfl,fun a h => ex ⟨a,h⟩⟩⟩
  case unique =>
    intro p pK a b ha hb
    rcases ha with ha | ⟨rfl,no⟩
    · rcases hb with hb | ⟨rfl,no⟩
      · obtain ⟨τ,H,x,px,xX,c,xa⟩ := ha
        obtain ⟨τ',H',y,py,yX,c',yb⟩ := hb
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M px py
        exact respects x y τ H a b c c' xa yb
      · exact (no a ha).elim
    · rcases hb with hb | ⟨rfl,_⟩
      · exact (no b hb).elim
      · rfl
  case bound =>
    intro p a _ ha
    exact ha.elim (fun ⟨τ,H,x,px,xX,c,xa⟩ => ff.output_mem_of_pairMember xa)
      (fun h => h.1.symm ▸ wd)
  have gon : M.IsSetSurjectiveOnto J g K δ := by
    intro a aδ
    obtain ⟨x,xX,xa⟩ := onto a aδ
    obtain ⟨τ,H,τκ,HP,shape⟩ := occ_countable_shape_exists z hart od pres power xX
    obtain ⟨p,pr⟩ := (kp_pair_l (ZF.modelsKP z)).total τ H
    have pK := (prod p).mpr ⟨τ,τκ,H,HP,pr⟩
    exact ⟨p,pK,(read p a).mpr ⟨pK,.inl ⟨τ,H,x,pr,xX,shape,xa⟩⟩⟩
  obtainₛ D,dp := ⟪𝒫(δ)⟫
  have inj := power_preimage_injection_of_onto z gf gon dp qpow
  obtainₛ h,hf,hr := ⟪a ∈ δ ↦ p ∈ D | ∀ b, b ∈ p ↔ b = a⟫
  case total =>
    intro a aδ
    obtainₛ p,pr := ⟪{a,a}⟫
    exact ⟨p,fun b => (pr b).trans ⟨fun h => h.elim id id,Or.inl⟩⟩
  case unique =>
    intro a _ p q hp hq
    exact z.1.eq_of_same_members p q (fun b => (hp b).trans (hq b).symm)
  case bound =>
    intro a p aδ h
    exact (dp p).mpr fun b bp => ((h b).mp bp).symm ▸ aδ
  have hi : M.IsSetInjectionFromTo J h δ D := ⟨hf,fun a b p ap bp => by
    have r := ((hr a p).mp ap).2
    have t := ((hr b p).mp bp).2
    exact (t a).mp ((r a).mpr rfl)⟩
  obtain ⟨l,li⟩ := inj
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection z J (od.transitive θ θδ)
  exact cutoff.not_cardinalLessOrEqual (ZF.modelsKP z)
    (ZF.exists_compositionInjection z J ii
      ((ZF.exists_compositionInjection z J hi li).choose_spec))

#print axioms occ_countable_square
#print axioms occ_unbounded_enum
#print axioms occ_enum_block_cofinal
#print axioms occ_shift_exists
#print axioms occ_realize_real
#print axioms occ_color_surjective_on_every_club_range
#print axioms occ_color_surjective_on_every_club
#print axioms omegaClubJonsson_no_real_surjection
#print axioms occ_countable_shape_exists
#print axioms occ_shape_coloring_bound
end Goldberg.Internal
