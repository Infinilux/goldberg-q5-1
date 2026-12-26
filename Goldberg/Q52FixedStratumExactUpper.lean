import Goldberg.Q52ExactUpperCover
import Goldberg.Q52FixedStratum
import Goldberg.Q52SingularASCAtomPartition
import Goldberg.Q52CanonicalStratumPush
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section Row
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate CoverClubRow / coverClubRow_m[𝒞] (δ aenum T i B) in M using I :=
  ⟪∃ A, rd_entry0_sat_l(i,A,aenum) ∧
    ∀ x, x ∈ B ↔ x ∈ δ ∧ (x ∉ A ∨ x ∈ T)⟫
end Row

/-- Converts one actual short stationary atom partition on a club
into an exact upper bound of the whole restricted club filter.
The local club witnesses are not chosen: their canonical supersets
are intersected using the genuine short ordinal completeness. -/
theorem exact_upper_for_short_stationary_atom_partition
    {ω η δ κ τ Z At e C F D : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η) (reg : M.IsRegularCardinal J δ) (wd : M.mem ω δ)
    (ok : M.IsOrdinal κ) (ek : M.mem η κ) (te : M.mem τ η) (td : M.mem τ δ)
    (st : Oc_stationary_d δ Z) (ei : M.IsSetInjectionFromTo J e At τ)
    (cc : Oc_club_d δ C)
    (cover : ∀ x, M.mem x Z → M.mem x C → ∃ A, M.mem A At ∧ M.mem x A)
    (info : ∀ A, M.mem A At → M.MemberSubset A Z ∧ Oc_stationary_d δ A ∧
      ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ A T)
    (disj : ∀ A B x, M.mem A At → M.mem B At → M.mem x A → M.mem x B → A = B)
    (df : IsFilter_d (ℳ := M) δ D) (dc : OrdComplete z κ D)
    (dr : ∀ B, M.mem B D ↔ M.MemberSubset B δ ∧ ∃ K, Oc_club_d δ K ∧ M.MemberSubset K B)
    (readF : Oc_slice_d δ Z F)
    (wf : ∀ A U, M.mem A At → Oc_slice_d δ A U → ReducedWellFoundedOn z δ δ U) :
    ∃ f, M.IsSetFunctionFromTo J f δ δ ∧ UnboundedMod δ F f ∧
      (∀ g, M.IsSetFunctionFromTo J g δ δ → BelowMod F g f →
        ∃ b A, M.mem b δ ∧ M.mem A F ∧ ∀ x y, M.mem x A → M.PairMember J x y g → M.mem y b) ∧
      (∀ g, M.IsSetFunctionFromTo J g δ δ → UnboundedMod δ F g →
        ∃ A, M.mem A F ∧ ∀ x y v, M.mem x A → M.PairMember J x y f →
          M.PairMember J x v g → ¬ M.mem v y) := by
  let K := ZF.modelsKP z
  let od := reg.1.1
  have top : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  obtain ⟨x,xZ,xC⟩ := st.2 C cc
  obtain ⟨A₀,A₀At,_⟩ := cover x xZ xC
  obtain ⟨aenum,ae,ao⟩ := atom_enumeration_from_injection z A₀At ei
  obtainₛ P,pP := ⟪𝒫(δ)⟫
  obtainₛ PP,pPP := ⟪𝒫(P)⟫
  obtainₛ (point) s,sf,sr := ⟪A ∈ At ↦ U ∈ PP | Oc_slice_d(δ,A,U)⟫ using J
  case value =>
    intro A _
    obtain ⟨U,sl⟩ := oc_slice_exists_l z δ A
    refine ⟨U,(pPP U).mpr (fun B BU => (pP B).mpr ((sl B).mp BU).1),sl,?_⟩
    intro V vs
    exact z.1.eq_of_same_members U V (fun B => (sl B).trans (vs B).symm)
  have allSlice A U (AU : M.PairMember J A U s) := ((sr A U).mp AU).2
  have atomUltra A U (AU : M.PairMember J A U s) :=
    stationary_atom_slice_maximal z hw wd reg
      (info A (sf.input_mem_of_pairMember AU)).2.1
      (info A (sf.input_mem_of_pairMember AU)).2.2 (allSlice A U AU)
  have Ameasure A U (AU : M.PairMember J A U s) : M.mem A U :=
    (allSlice A U AU A).mpr ⟨(info A (sf.input_mem_of_pairMember AU)).2.1.1,δ,top,fun _ h _ => h⟩
  have inj A B U (au : M.PairMember J A U s) (bu : M.PairMember J B U s) : A = B := by
    have ult := atomUltra A U au
    obtain ⟨Q,QU,qa,qb⟩ := ult.1.2.2.2 A B (Ameasure A U au) (Ameasure B U bu)
    obtain ⟨x,xQ⟩ := ult.2.1 Q QU
    exact disj A B x (sf.input_mem_of_pairMember au) (sf.input_mem_of_pairMember bu) (qa x xQ) (qb x xQ)
  obtainₛ L,lr := ⟪ranₛ(s)⟫ via sf
  have sL : M.IsSetFunctionFromTo J s At L := ⟨sf.1,sf.2.1,fun A h => by
    obtain ⟨U,_,au⟩ := sf.2.2 A h
    exact ⟨U,(lr U).mpr ⟨A,au⟩,au⟩⟩
  obtain ⟨enum,ef,er⟩ := ZF.exists_compositionFunction z J ae sL
  have onto : M.IsSetSurjectiveOnto J enum τ L := by
    intro U UL
    obtain ⟨A,AU⟩ := (lr U).mp UL
    obtain ⟨i,it,iA⟩ := ao A (sf.input_mem_of_pairMember AU)
    exact ⟨i,it,(er i U).mpr ⟨it,A,iA,AU⟩⟩
  obtain ⟨U₀,_,a₀U⟩ := sf.2.2 A₀ A₀At
  have nonempty : ∃ U, M.mem U L := ⟨U₀,(lr U₀).mpr ⟨A₀,a₀U⟩⟩
  obtainₛ h,hf,hr := ⟪U ∈ L ↦ A ∈ At | rd_entry0_sat_l(A,U,s)⟫ using J
  case total =>
    intro U UL
    exact (lr U).mp UL
  case unique =>
    intro U _ A B au bu
    exact inj A B U au bu
  case bound =>
    intro U A _ au
    exact sf.input_mem_of_pairMember au
  have degree U A (UA : M.PairMember J U A h) : OrdComplete z κ U := by
    have ua := ((hr U A).mp UA).2
    have sl := allSlice A U ua
    exact atom_extension_complete z (B := A) df dc (fun T => (sl T).trans
      ⟨fun ⟨tm,C,cc,inc⟩ => ⟨tm,C,(dr C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩,
        fun x xc xa => inc x xa xc⟩,
       fun ⟨tm,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (dr G).mp gF
                               exact ⟨tm,C,cc,fun x xa xc => inc x (cg x xc) xa⟩⟩)
  have all U (UL : M.mem U L) : Maximal_d (ℳ := M) δ U ∧ OrdComplete z κ U ∧
      ReducedWellFoundedOn z δ δ U ∧
      ∃ f, M.IsSetFunctionFromTo J f δ δ ∧ UnboundedMod δ U f := by
    obtain ⟨A,AAt,UA⟩ := hf.2.2 U UL
    have AU := ((hr U A).mp UA).2
    have sl := allSlice A U AU
    refine ⟨atomUltra A U AU,degree U A UA,wf A U AAt sl,?_⟩
    obtainₛ id,idf,ir := ⟪x ∈ δ ↦ y ∈ δ | x = y⟫ using J
    refine ⟨id,idf,fun b bd => ?_⟩
    obtain ⟨T,tc,tr⟩ := oc_tail_club_l K reg.isLimitOrdinal bd
    have TU := (sl T).mpr ⟨tc.1.1,T,tc,fun _ _ h => h⟩
    exact ⟨T,TU,fun x xt => ⟨x,(ir x x).mpr ⟨tc.1.1 x xt,rfl⟩,((tr x).mp xt).2⟩⟩
  have inter T : M.mem T F ↔ M.MemberSubset T δ ∧ ∀ U, M.mem U L → M.mem T U := by
    constructor
    · intro TF
      obtain ⟨td,C,cc,inc⟩ := (readF T).mp TF
      refine ⟨td,fun U UL => ?_⟩
      obtain ⟨A,AU⟩ := (lr U).mp UL
      exact (allSlice A U AU T).mpr ⟨td,C,cc,fun x xa xc => inc x ((info A (sf.input_mem_of_pairMember AU)).1 x xa) xc⟩
    · rintro ⟨subT,allT⟩
      have chooseRow i (it : M.mem i τ) : ∃ B, M.mem B D ∧ CoverClubRow δ aenum T i B := by
        obtain ⟨A,AAt,iA⟩ := ae.2.2 i it
        obtain ⟨U,UL,AU⟩ := sL.2.2 A AAt
        obtain ⟨_,H,hc,into⟩ := (allSlice A U AU T).mp (allT U UL)
        obtainₛ B,bB := ⟪x ∈ δ | x ∉ A ∨ x ∈ T⟫
        have subB : M.MemberSubset B δ := fun x xb => ((bB x).mp xb).1
        refine ⟨B,(dr B).mpr ⟨subB,H,hc,fun x xH => ?_⟩,A,iA,bB⟩
        exact (bB x).mpr ⟨hc.1.1 x xH,(Classical.em (M.mem x A)).elim (fun xa => .inr (into x xa xH)) Or.inl⟩
      obtainₛ q,qf,qr := ⟪i ∈ τ ↦ B ∈ D | CoverClubRow(δ,aenum,T,i,B)⟫ using J
      case unique =>
        intro i _ B B' br br'
        obtain ⟨A,iA,ar⟩ := br
        obtain ⟨A',iA',ar'⟩ := br'
        obtain rfl := ae.1.2 i A A' iA iA'
        exact z.1.eq_of_same_members B B' (fun x => (ar x).trans (ar' x).symm)
      case bound =>
        intro i B it br
        obtain ⟨A,iA,ar⟩ := br
        obtain ⟨B',BD,br'⟩ := chooseRow i it
        obtain ⟨A',iA',ar'⟩ := br'
        obtain rfl := ae.1.2 i A A' iA iA'
        exact (z.1.eq_of_same_members B B' (fun x => (ar x).trans (ar' x).symm)).symm ▸ BD
      obtain ⟨N,ND,meet⟩ := dc τ q (ok.transitive η ek τ te) qf
      obtain ⟨_,H,hc,hN⟩ := (dr N).mp ND
      obtain ⟨V,vc,vr⟩ := oc_inter_club_l J z hw wd reg cc hc
      refine (readF T).mpr ⟨subT,V,vc,fun x xZ xV => ?_⟩
      obtain ⟨A,AAt,xA⟩ := cover x xZ ((vr x).mp xV).1
      obtain ⟨i,it,iA⟩ := ao A AAt
      obtain ⟨B,_,iB⟩ := qf.2.2 i it
      obtain ⟨A',iA',ar⟩ := ((qr i B).mp iB).2
      obtain rfl := ae.1.2 i A A' iA iA'
      have xB := meet i B it iB x (hN x ((vr x).mp xV).2)
      exact ((ar x).mp xB).2.resolve_left (fun no => no xA)
  exact exact_upper_bound_of_small_atomic_filter_cover z hw oe wη asc reg wd ok ek te td ef onto
    nonempty all hf (fun U A ua => Ameasure A U ((hr U A).mp ua).2)
    (fun U V A B x ua vb xa xb => by
      obtain rfl := disj A B x (hf.output_mem_of_pairMember ua) (hf.output_mem_of_pairMember vb) xa xb
      exact sf.1.2 A U V ((hr U A).mp ua).2 ((hr V A).mp vb).2) inter

#print axioms exact_upper_for_short_stationary_atom_partition

/-- Bare rank Berkeley gives genuine exact upper bounds on every
stationary part of every fixed cofinality stratum at sufficiently high
regular cardinals. This says nothing about the filter of all
unbounded cofinality tails, whose atom family need not be short. -/
theorem eventual_fixed_stratum_exact_upper_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ θ, M.IsRegularCardinal J θ → M.mem θ δ →
      ∀ Z F, Oc_stationary_d δ Z →
        (∀ a, M.mem a Z → M.mem a δ ∧ M.IsCofinality J θ a) →
        Oc_slice_d δ Z F →
        ∃ f, M.IsSetFunctionFromTo J f δ δ ∧ UnboundedMod δ F f ∧
          (∀ g, M.IsSetFunctionFromTo J g δ δ → BelowMod F g f →
            ∃ b A, M.mem b δ ∧ M.mem A F ∧
              ∀ x y, M.mem x A → M.PairMember J x y g → M.mem y b) ∧
          (∀ g, M.IsSetFunctionFromTo J g δ δ → UnboundedMod δ F g →
            ∃ A, M.mem A F ∧ ∀ x y v, M.mem x A → M.PairMember J x y f →
              M.PairMember J x v g → ¬ M.mem v y) := by
  obtain ⟨b,ob,lb,coverAll⟩ := fixed_stratum_atomic_cover_of_rankBerkeley z hw rb
  obtain ⟨c,oc,_,wfAll⟩ := stratum_high_wellfounded_threshold z hw rb
  obtainₛ S,hS := ⟪{b,c}⟫
  obtain ⟨d,od,bd,up⟩ := ordinal_member_bound z ob S
  have cd := up c ((hS c).mpr (.inr rfl)) oc
  have ld := od.transitive b bd lam lb
  obtain ⟨η,de,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb od
  obtain ⟨κ,ek,ok,ascκ⟩ := asc_unbounded_of_ordinary z hw rb oe
  have lη := oe.transitive d de lam ld
  have wη := oe.transitive lam lη ω rb.2.1
  have lκ := ok.transitive η ek lam lη
  have wκ := ok.transitive η ek ω wη
  have bκ := ok.transitive η ek b (oe.transitive d de b bd)
  have cκ := ok.transitive η ek c (oe.transitive d de c cd)
  refine ⟨κ,ok,lκ,fun δ reg kd θ rt td Z F st str sl => ?_⟩
  let oδ := reg.1.1
  have wd := oδ.transitive κ kd ω wκ
  obtain ⟨At,C,τ,tl,⟨e,ei⟩,cc,cover,info,disj⟩ :=
    coverAll δ reg (oδ.transitive κ kd b bκ) θ rt td Z str
  have tη := oe.transitive lam lη τ tl
  have tδ := oδ.transitive κ kd τ (ok.transitive η ek τ tη)
  obtain ⟨D,df,_,dr,comp⟩ := ordinaryClubFilter_exists_and_complete z hw ok wκ ascκ reg
    (oδ.transitive κ kd)
  apply exact_upper_for_short_stationary_atom_partition z hw oe wη asc reg wd ok ek tη tδ
    st ei cc cover info disj df comp dr sl
  intro A U AAt Au
  have ult := stationary_atom_slice_maximal z hw wd reg (info A AAt).2.1 (info A AAt).2.2 Au
  have degree : OrdComplete z κ U := by
    exact atom_extension_complete z (B := A) df comp (fun T => (Au T).trans
      ⟨fun ⟨tm,C,cc,inc⟩ => ⟨tm,C,(dr C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩,
        fun x xc xa => inc x xa xc⟩,
       fun ⟨tm,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (dr G).mp gF
                               exact ⟨tm,C,cc,fun x xa xc => inc x (cg x xc) xa⟩⟩)
  have wf := wfAll δ κ U oδ wd ok cκ ult degree
  exact (ketReducedWf_iff z).mp (wf.2.2 δ oδ)

#print axioms eventual_fixed_stratum_exact_upper_of_rankBerkeley
end Goldberg.Internal
