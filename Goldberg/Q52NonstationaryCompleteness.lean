import Goldberg.Q52SparseSuccessor
/-! Dual ideal completeness at *every* sufficiently high singular ASC
successor. The family of complements is actual internal Separation and
Replacement, not a simultaneous choice of clubs. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate NullRowComplement / nullRowComplement_m (δ f i C) in M :=
  ⟪∃ A, rd_entry0_sat_l(i,A,f) ∧
    ∀ x, x ∈ C ↔ x ∈ δ ∧ x ∉ A⟫

/-- Duality at the level of actual internal sequences. Given a sequence
of null sets, its unique complement graph is a sequence of club-filter
members. No club witnesses are selected simultaneously. -/
theorem nonstationary_ideal_complete_of_ordinary_club_filter
    {δ F b f P : M.Domain} (read : Oc_club_filter_d δ F)
    (complete : OrdComplete z δ F)
    (pow : M.IsPowerSetOf P δ)
    (bd : M.mem b δ) (ff : M.IsSetFunctionFromTo J f b P)
    (null : ∀ i A, M.PairMember J i A f → ¬ Oc_stationary_d δ A) :
    ∃ C, Oc_club_d δ C ∧
      ∀ i A, M.mem i b → M.PairMember J i A f →
        ∀ x, M.mem x C → ¬ M.mem x A := by
  have existsComp (i : M.Domain) (ib : M.mem i b) :
      ∃ C, M.mem C F ∧ NullRowComplement (M := M) δ f i C := by
    obtain ⟨A,AP,iA⟩ := ff.2.2 i ib
    have subA := (pow A).mp AP
    obtainₛ C,cr := ⟪x ∈ δ | x ∉ A⟫
    have ex : ∃ D, Oc_club_d δ D ∧ M.MemberSubset D C := by
      classical
      apply Classical.byContradiction
      intro no
      apply null i A iA
      refine ⟨subA,fun D dc => ?_⟩
      apply Classical.byContradiction
      intro bad
      exact no ⟨D,dc,fun x xd => (cr x).mpr ⟨dc.1.1 x xd,fun xa => bad ⟨x,xa,xd⟩⟩⟩
    obtain ⟨D,dc,sub⟩ := ex
    exact ⟨C,(read C).mpr ⟨fun x xc => ((cr x).mp xc).1,D,dc,sub⟩,A,iA,cr⟩
  have unique {i C D : M.Domain}
      (hc : NullRowComplement (M := M) δ f i C)
      (hd : NullRowComplement (M := M) δ f i D) : C = D := by
    obtain ⟨A,iA,cr⟩ := hc
    obtain ⟨B,iB,dr⟩ := hd
    obtain rfl := ff.1.2 i A B iA iB
    exact z.1.eq_of_same_members C D (fun x => (cr x).trans (dr x).symm)
  obtainₛ (point) g,gf,gr := ⟪i ∈ b ↦ C ∈ F | NullRowComplement(δ,f,i,C)⟫ using J
  case bound =>
    intro i C ib h
    obtain ⟨D,DF,hd⟩ := existsComp i ib
    exact (unique h hd).symm ▸ DF
  obtain ⟨X,XF,under⟩ := complete b g bd gf
  obtain ⟨_,C,cl,cX⟩ := (read X).mp XF
  refine ⟨C,cl,fun i A ib iA x xc xa => ?_⟩
  obtain ⟨D,_,iD⟩ := gf.2.2 i ib
  obtain ⟨T,iT,dr⟩ := ((gr i D).mp iD).2
  obtain rfl := ff.1.2 i A T iA iT
  exact ((dr x).mp (under i D ib iD x (cX x xc))).2 xa

/-- For every sufficiently high singular ASC η, *all* stationary subsets
of its immediate successor admit fully ordinal-complete atoms. The
minimal incomplete degree would be a cardinal strictly between η and
η⁺ or would equal the singular η; either is impossible. -/
theorem eventual_singular_asc_successor_full_atoms
    {ω lam : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ η μ, M.mem bound η → M.IsSingularCardinal J η →
        AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
        M.IsRegularCardinal J μ ∧
        (∀ T, Oc_stationary_d μ T → ∃ A U, M.MemberSubset A T ∧ M.mem T U ∧
          Oc_slice_d μ A U ∧ Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U) := by
  let K := ZF.modelsKP z
  obtain ⟨c,oc,lc,normal⟩ := eventual_normal_measure_of_rankBerkeley z hw rb
  obtain ⟨d,od,ld,atoms⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtainₛ S,s := ⟪{c,d}⟫
  obtain ⟨q,oq,lq,up⟩ := ordinal_member_bound z rb.1 S
  have cq := up c ((s c).mpr (.inl rfl)) oc
  have dq := up d ((s d).mpr (.inr rfl)) od
  refine ⟨q,oq,lq,fun η μ qe sing asc succ => ?_⟩
  have oe := sing.1.1
  have ce := oe.transitive q qe c cq
  have de := oe.transitive q qe d dq
  have we := oe.transitive c ce ω (oc.transitive lam lc ω rb.2.1)
  have em := succ.1.1.transitive η succ.2.1
  have wμ := em ω we
  have noReg : ¬ M.IsRegularCardinal J η := by
    intro h
    obtain ⟨k,ke,co⟩ := sing.2
    rcases h.2.2 k co.2.1 with eq | ek
    · exact KP.mem_irrefl_d K η (eq ▸ ke)
    · exact KP.mem_irrefl_d K η (oe.transitive k ke η ek)
  have infη : M.IsInfiniteCardinal J ω η :=
    ⟨sing.1,ZF.exists_inclusionInjection z J (oe.transitive ω we)⟩
  have reg := (asc_regular_or_successor_regular z hw we infη asc succ).resolve_left noReg
  refine ⟨reg,fun T st => ?_⟩
  obtain ⟨A,subA,ast,atm⟩ := atoms μ reg (em d de) T st
  obtain ⟨U,sl⟩ := oc_slice_exists_l z μ A
  have ult := stationary_atom_slice_maximal z hw wμ reg ast atm sl
  have top : Oc_club_d μ μ :=
    ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  have TU := (sl T).mpr ⟨st.1,μ,top,fun x xa _ => subA x xa⟩
  have cmp := high_ordinary_atom_complete_at_threshold z hw oe we asc reg em sl
  refine ⟨A,U,subA,TU,sl,ult,?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,V,km,ek,inf,_,_,vu,vc,vf⟩ :=
    ordinal_incomplete_ultra_has_proper_degree z we oe reg.1.1 ult cmp bad
  obtain ⟨rk,_⟩ := normal k V (ek c ce) inf vu vc vf
  rcases KP.ordinal_trichotomy_l K oe rk.1.1 with eq | lt | gt
  · exact noReg (eq.symm ▸ rk)
  · rcases succ.2.2 k rk.1 lt with eq | mk
    · exact KP.mem_irrefl_d K μ (eq.symm ▸ km)
    · exact KP.mem_irrefl_d K μ (reg.1.1.transitive k km μ mk)
  · exact KP.mem_irrefl_d K k (ek k gt)

/-- Reusable universal conclusion: not merely a sparse selected
endpoint, every sufficiently high singular ASC's cardinal successor
is regular, has a normal measure, and the genuine ordinary
nonstationary ideal is complete for all internal ordinal-indexed
families of length below the successor. -/
theorem eventual_singular_asc_successor_nonstationary_complete
    {ω lam : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ η μ, M.mem bound η → M.IsSingularCardinal J η →
        AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
        M.IsRegularCardinal J μ ∧
        (∃ D, StratumNormalMeasure J μ D) ∧
        (∀ F, Oc_club_filter_d μ F → OrdComplete z μ F) ∧
        (∀ b f P, M.IsPowerSetOf P μ → M.mem b μ →
          M.IsSetFunctionFromTo J f b P →
          (∀ i A, M.PairMember J i A f → ¬ Oc_stationary_d μ A) →
          ∃ C, Oc_club_d μ C ∧ ∀ i A, M.mem i b →
            M.PairMember J i A f → ∀ x, M.mem x C → ¬ M.mem x A) := by
  obtain ⟨c,oc,lc,full⟩ := eventual_full_filter_wellfounded_of_rankBerkeley z hw rb
  obtain ⟨d,od,ld,atoms⟩ := eventual_singular_asc_successor_full_atoms z hw rb
  obtainₛ S,s := ⟪{c,d}⟫
  obtain ⟨q,oq,lq,up⟩ := ordinal_member_bound z rb.1 S
  have cq := up c ((s c).mpr (.inl rfl)) oc
  have dq := up d ((s d).mpr (.inr rfl)) od
  refine ⟨q,oq,lq,fun η μ qe sing asc succ => ?_⟩
  have oe := sing.1.1
  have ce := oe.transitive q qe c cq
  have de := oe.transitive q qe d dq
  have we := oe.transitive c ce ω (oc.transitive lam lc ω rb.2.1)
  have em := succ.1.1.transitive η succ.2.1
  have wμ := em ω we
  obtain ⟨reg,get⟩ := atoms η μ de sing asc succ
  have st : Oc_stationary_d μ μ := ⟨fun _ h => h,fun C cc => by
    obtain ⟨x,xc⟩ := cc.2 ω wμ
    exact ⟨x,(cc.1.1 x xc.1),xc.1⟩⟩
  obtain ⟨A,U,_,_,sl,ult,cmp⟩ := get μ st
  have inf : M.IsInfiniteCardinal J ω μ :=
    ⟨reg.1,ZF.exists_inclusionInjection z J (reg.1.1.transitive ω wμ)⟩
  have wf := full μ U (em c ce) reg.1.1 ult.1 ult.2.1 cmp μ reg.1.1
  obtain ⟨_,D,du,dn,dc⟩ := wellfounded_measurable_normal_measure z hw inf ult cmp
    (high_complete_club_atom_nonprincipal z reg ult sl) wf
  have comp (F : M.Domain) (read : Oc_club_filter_d μ F) : OrdComplete z μ F :=
    ordinary_club_complete_of_full_atoms z reg read get
  refine ⟨reg,⟨D,du.1,du.2.1,du.2.2,dn,dc⟩,comp,fun b f P pow bd ff null => ?_⟩
  obtain ⟨F,read⟩ := oc_club_filter_exists_l z μ
  exact nonstationary_ideal_complete_of_ordinary_club_filter z read (comp F read) pow bd ff null

#print axioms nonstationary_ideal_complete_of_ordinary_club_filter
#print axioms eventual_singular_asc_successor_full_atoms
#print axioms eventual_singular_asc_successor_nonstationary_complete
end Goldberg.Internal
