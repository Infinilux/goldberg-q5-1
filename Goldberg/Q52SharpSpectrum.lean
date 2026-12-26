import Goldberg.Q52TraceImages
import Goldberg.Q52SingularASCAtomPartition
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)


/-- Pull back an actual ordinal-indexed block, not just its last regular
cardinal.  Every t below the ASC marker injects into its regulars. -/
theorem asc_many_regulars {ω lam η t R : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (oe : M.IsOrdinal η)
    (asc : AlmostSupercompactLimit z ω η) (te : M.mem t η)
    (rr : ∀ x, M.mem x R ↔ M.mem x η ∧ M.IsRegularCardinal J x) :
    M.CardinalLessOrEqual J t R := by
  have ot := oe.mem te
  obtain ⟨f,bl,_⟩ := sparse_block_exists_unique z hw rb oe ot
  obtain ⟨out,inc⟩ := sparse_block_outputs z bl
  obtain ⟨B,hb⟩ := ZF.exists_range_of_setFunction z J bl.1.2.1 bl.1.2.2
  have ff : M.IsSetFunctionFromTo J f t B := ⟨bl.1.2.1,bl.1.2.2,fun i it => by
    obtain ⟨x,ix⟩ := (bl.1.2.2 i).mp it
    exact ⟨x,(hb x).mpr ⟨i,ix⟩,ix⟩⟩
  have fi : M.IsSetInjectionFromTo J f t B := ⟨ff,fun i j x ix jx => by
    rcases ot.compare_eq_l z.1 (ff.input_mem_of_pairMember ix) (ff.input_mem_of_pairMember jx) with eq|ij|ji
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) x (inc i j x x ix jx ij)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) x (inc j i x x jx ix ji)).elim⟩
  obtain ⟨q,pair⟩ := (kp_pair_l (ZF.modelsKP z)).total B f
  obtain ⟨β,W,rW,lW,qW,eW,_,_⟩ := limit_rank_for_parameters z (A:=q) (ρ:=η) (lam:=η) (ζ:=η)
  obtain ⟨α,V,c,d,S,T,g,q',ae,rV,lV,src,dst,map,et,eq⟩ :=
    asc t β W q te (ZF.v_ordinal_height_l z rW oe eW) rW lW qW
  have tv := v_transitive_l J rV
  have tw := v_transitive_l J rW
  obtain ⟨B',f',_,_,_,eb,ef⟩ := map.kpair_preimage_l z hw tv tw src dst eq pair
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have tt := bd (co_inj0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (co_inj0_delta_l ..) (by decide)
    (triple M t B' f') (triple M t B f) (Fin.cases et (Fin.cases eb (Fin.cases ef (fun i => Fin.elim0 i))))
  rw [co_inj0_sat_l z.1,co_inj0_sat_l z.1] at tt
  have ii := (co_inj0_iff_l (ZF.modelsKP z)).mp (tt.mpr ((co_inj0_iff_l (ZF.modelsKP z)).mpr fi))
  have sub : M.MemberSubset B' R := fun x xb => by
    have xv := tv B' (map.1.1.input_mem_of_pairMember eb) x xb
    obtain ⟨y,_,ey⟩ := map.1.1.2.2 x xv
    obtain ⟨j,jy⟩ := (hb y).mp ((map.member_l J z hw src dst ey eb).mp xb)
    have reg := (reg_iff_of_limit_rank_map z hw rV lV rW lW src dst map ey).mpr (out j y jy).2.1
    exact (rr x).mpr ⟨oe.transitive α ae x (ZF.v_ordinal_height_l z rV reg.1.1 xv),reg⟩
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J sub
  exact ZF.exists_compositionInjection z J ii hi
#print axioms asc_many_regulars

section Syntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate FirstStratumAtom / firstStratumAtom_m[𝒞] (μ L r θ U) in M using I :=
  ⟪∃ X, SliceStratumName(μ,θ,X) ∧ LeastAtomHittingSet(L,r,X,U)⟫
end Syntax

/-- Distinct regular cofinalities hit distinct ordinary atoms. The real
model-set map chooses the least slice above each exact cofinality stratum. -/
theorem regular_strata_inject_into_all_atoms
    {μ R L r : M.Domain} (rm : M.IsRegularCardinal J μ)
    (rr : ∀ θ, M.mem θ R → M.mem θ μ ∧ M.IsRegularCardinal J θ)
    (ord : M.IsSetCodedWellOrder J r L)
    (ll : ∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A U)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) μ U)
    (atomic : ∀ X, Oc_stationary_d μ X → ∃ A, M.MemberSubset A X ∧ Oc_stationary_d μ A ∧
      ∀ B, M.MemberSubset B μ → ¬ Oc_splits_d μ A B) :
    M.CardinalLessOrEqual J R L := by
  obtainₛ f,ff,fr := ⟪θ ∈ R ↦ U ∈ L | FirstStratumAtom(μ,L,r,θ,U)⟫ using J
  case total =>
    intro θ θR
    obtain ⟨θμ,rt⟩ := rr θ θR
    obtainₛ X,xr := ⟪x ∈ μ | Formula.satisfies_isCofinality_iff(θ,x)⟫ using J
    have st : Oc_stationary_d μ X := ⟨fun x xx => ((xr x).mp xx).1,fun C cc => by
      obtain ⟨y,yc,cy⟩ := club_hits_smaller_cofinality z rt (show M.IsCofinality J μ μ from rm) θμ cc
      exact ⟨y,(xr y).mpr ⟨cc.1.1 y yc,cy⟩,yc⟩⟩
    obtain ⟨A,ax,ast,atm⟩ := atomic X st
    obtain ⟨U,sl⟩ := oc_slice_exists_l z μ A
    have limA : LimitStationaryAtom μ A := ⟨ast,fun a aa => ((xr a).mp (ax a aa)).2.hasCofinalSequence.choose_spec.1,atm⟩
    have UL := (ll U).mpr ⟨A,limA,sl⟩
    have XU := (sl X).mpr ⟨st.1,μ,oc_self_club_l rm.isLimitOrdinal,fun x xa _ => ax x xa⟩
    obtainₛ P,pr := ⟪V ∈ L | X ∈ V⟫
    obtain ⟨V,VP,min⟩ := ord.least P (fun W WP => ((pr W).mp WP).1) ⟨U,(pr U).mpr ⟨UL,XU⟩⟩
    exact ⟨V,X,xr,((pr V).mp VP).1,((pr V).mp VP).2,fun W WL XW =>
      (min W ((pr W).mpr ⟨WL,XW⟩)).imp (z.1.eq_of_same_members V W) id⟩
  case unique =>
    rintro θ _ U V ⟨X,xr,u⟩ ⟨X',xr',v⟩
    obtain rfl := z.1.eq_of_same_members X' X (fun x => (xr' x).trans (xr x).symm)
    rcases u.2.2 V v.1 v.2.1 with e|uv
    · exact e
    · rcases v.2.2 U u.1 u.2.1 with e|vu
      · exact e.symm
      · exact (ord.irrefl u.1 (ord.trans u.1 v.1 u.1 uv vu)).elim
  case bound =>
    rintro θ U _ ⟨_,_,u⟩
    exact u.1
  refine ⟨f,ff,fun θ τ U tU sU => ?_⟩
  obtain ⟨_,X,xr,u⟩ := (fr θ U).mp tU
  obtain ⟨_,Y,yr,v⟩ := (fr τ U).mp sU
  obtain ⟨B,BU,bX,bY⟩ := (ul U u.1).1.2.2.2 X Y u.2.1 v.2.1
  obtain ⟨a,ab⟩ := (ul U u.1).2.1 B BU
  exact ((xr a).mp (bX a ab)).2.eq ((yr a).mp (bY a ab)).2

#print axioms regular_strata_inject_into_all_atoms

/-- Sharp version of the all-atom bound: not merely an upper bound or a
possibly repetitive enumeration. There is an internal bijection from η to
the entire atom-slice space, and an η-indexed pairwise disjoint stationary
partition of a club. No choice of representatives is an input. -/
theorem eventual_singular_asc_successor_exact_atom_number
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧ ∀ η μ, M.mem b η →
      M.IsSingularCardinal J η → AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
      M.IsRegularCardinal J μ ∧ ∃ L P e g C,
        (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A U) ∧
        M.IsSetBijectionFromTo J e η L ∧ M.IsPowerSetOf P μ ∧ M.IsSetFunctionFromTo J g η P ∧
        (∀ i A, M.PairMember J i A g → LimitStationaryAtom μ A ∧
          ∃ U, M.PairMember J i U e ∧ Oc_slice_d μ A U ∧ OrdComplete z μ U) ∧
        (∀ i j A B x, M.PairMember J i A g → M.PairMember J j B g → M.mem x A → M.mem x B → i = j) ∧
        Oc_club_d μ C ∧ ∀ x, M.mem x C → ∃ i A, M.mem i η ∧ M.PairMember J i A g ∧ M.mem x A := by
  obtain ⟨d,od,ld,parts⟩ := eventual_singular_asc_successor_atom_partition z hw rb
  obtain ⟨c,oc,_,atom⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtainₛ S,sr := ⟪{c,d}⟫
  obtain ⟨b,ob,db,ab⟩ := ordinal_member_bound z od S
  have cb := ab c ((sr c).mpr (.inl rfl)) oc
  refine ⟨b,ob,ob.transitive d db lam ld,fun η μ be sing asc sc => ?_⟩
  have oe := sing.1.1
  obtain ⟨reg,L,r,P,_,h,C,ord,ll,up,allU,pow,_,_,hf,hrow,disj,club,cover⟩ :=
    parts η μ (oe.transitive b be d db) sing asc sc
  obtainₛ R,rr := ⟪x ∈ η | Formula.satisfies_isRegularCardinal_iff(x)⟫ using J
  have cm := reg.1.1.transitive η sc.2.1 c (oe.transitive b be c cb)
  obtain ⟨u,ui⟩ := regular_strata_inject_into_all_atoms z reg
    (R:=R) (fun x xr => ⟨reg.1.1.transitive η sc.2.1 x ((rr x).mp xr).1,((rr x).mp xr).2⟩)
    ord ll (fun U ul => (allU U ul).1) (atom μ reg cm)
  obtain ⟨ν,typ,_⟩ := ZF.wellOrderType_existsUnique z J ord
  have oν := typ.isOrdinal z J ord
  obtain ⟨v,vi⟩ := typ.equinumerous z J ord
  obtain ⟨w,wi⟩ := Structure.Equinumerous.symm z J (typ.equinumerous z J ord)
  have low : M.CardinalLessOrEqual J η L := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oe oν with eq|eν|νe
    · exact ⟨w,eq.symm ▸ wi.1⟩
    · obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection z J (oν.transitive η eν)
      exact ZF.exists_compositionInjection z J ki wi.1
    · obtain ⟨κ,νk,ke,rk⟩ := regulars_unbounded_below_asc_marker z hw rb oe asc ν νe
      obtain ⟨t,ti⟩ := asc_many_regulars z hw rb oe asc ke rr
      obtain ⟨v',v'i⟩ := ZF.exists_compositionInjection z J ti ui
      exact (ZF.cardinal_not_le_member_l J z rk.1 νk (ZF.exists_compositionInjection z J v'i vi.1)).elim
  obtain ⟨e,eb⟩ := ZF.equinumerous_of_cardinalLessOrEqual z J low up
  obtain ⟨g,gf,gr⟩ := ZF.exists_compositionFunction z J eb.1.1 hf
  refine ⟨reg,L,P,e,g,C,ll,eb,pow,gf,?_,?_,club,?_⟩
  · intro i A ia
    obtain ⟨_,U,iu,ua⟩ := (gr i A).mp ia
    exact ⟨(hrow U A ua).1,U,iu,(hrow U A ua).2,(allU U (hf.input_mem_of_pairMember ua)).2.1⟩
  · intro i j A B x ia jb xa xb
    obtain ⟨_,U,iu,ua⟩ := (gr i A).mp ia
    obtain ⟨_,V,jv,vb⟩ := (gr j B).mp jb
    obtain rfl := disj U V A B x ua vb xa xb
    exact eb.1.2 i j U iu jv
  · intro x xc
    obtain ⟨U,A,ul,ua,xa⟩ := cover x xc
    obtain ⟨i,ie,iu⟩ := eb.2 U ul
    exact ⟨i,A,ie,(gr i A).mpr ⟨ie,U,iu,ua⟩,xa⟩

#print axioms eventual_singular_asc_successor_exact_atom_number

end Goldberg.Internal
