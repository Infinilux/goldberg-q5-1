import Goldberg.Q52SparseNormalStratum
import Goldberg.Q52ThinAtomicity

/-! At a high sparse endpoint the whole ordinary club filter, not just a
selected weakly normal atom, is complete up to its carrier. We do not
infer normality of arbitrary atoms or stationarity of regular cardinals. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

theorem high_ordinary_atom_complete_at_threshold
    {ω η δ A U : M.Domain} (hw : M.IsOmega ω)
    (oe : M.IsOrdinal η) (we : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (reg : M.IsRegularCardinal J δ) (ed : M.MemberSubset η δ)
    (sl : Oc_slice_d δ A U) :
    OrdComplete z η U := by
  obtain ⟨F,fil,_,read,comp⟩ := ordinaryClubFilter_exists_and_complete z hw oe we asc reg ed
  exact atom_extension_complete z (B := A) fil comp (fun T => (sl T).trans
    ⟨fun ⟨tm,C,cc,inc⟩ => ⟨tm,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ p => p⟩,
      fun x xc xa => inc x xa xc⟩,
     fun ⟨tm,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (read G).mp gF
                             exact ⟨tm,C,cc,fun x xa xc => inc x (cg x xc) xa⟩⟩)

theorem high_complete_club_atom_nonprincipal
    {δ A U : M.Domain} (reg : M.IsRegularCardinal J δ)
    (ult : Maximal_d (ℳ := M) δ U) (sl : Oc_slice_d δ A U) :
    Nonprincipal δ U := by
  have clubs C (cc : Oc_club_d δ C) : M.mem C U :=
    (sl C).mpr ⟨cc.1.1,C,cc,fun _ _ c => c⟩
  intro B b BU bd one
  obtain ⟨x,xB,bx⟩ := uniform_of_contains_clubs z reg ult.1 ult.2.1 clubs B b BU bd
  exact KP.mem_irrefl_d (ZF.modelsKP z) b (one x xB ▸ bx)

/-- Every sufficiently high sparse carrier admits no intervening regular
cardinal above its ASC threshold; all its ordinary club atoms are fully
ordinal-complete. Neither conclusion asserts that the carrier is a
limit cardinal. -/
theorem rankBerkeley_unbounded_sparse_full_ordinary_atoms
    {ω lam b : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ η μ, M.mem b η ∧ M.IsOrdinal η ∧ AlmostSupercompactLimit z ω η ∧ M.MemberSubset η μ ∧
      M.IsRegularCardinal J μ ∧ (∃ D, StratumNormalMeasure J μ D) ∧
      (∀ r, M.mem r μ → M.MemberSubset η r → ¬ M.IsRegularCardinal J r) ∧
      (∀ T, Oc_stationary_d μ T → ∃ A U, M.MemberSubset A T ∧ M.mem T U ∧
        Oc_slice_d μ A U ∧ Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U) := by
  let K := ZF.modelsKP z
  obtain ⟨c,oc,lc,full⟩ := eventual_full_filter_wellfounded_of_rankBerkeley z hw rb
  obtain ⟨d,od,ld,atoms⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtainₛ S,s := ⟪{c,d}⟫
  obtain ⟨q,oq,bq,up⟩ := ordinal_member_bound z ob S
  have cq := up c ((s c).mpr (.inl rfl)) oc
  have dq := up d ((s d).mpr (.inr rfl)) od
  obtain ⟨γ,μ,X,U,_,qg,gm,rg,rm,_,_,_,_,_,_,_,mg,sparse⟩ :=
    rankBerkeley_unbounded_measured_gap_atom z hw rb oq
  obtain ⟨_,nm,η,oe,we,em,asc,least⟩ := sparse
  have ge : M.mem γ η := by
    rcases KP.ordinal_trichotomy_l K rg.1.1 oe with eq|le|gt
    · exact (least γ gm rg mg (eq ▸ fun _ h => h)).elim
    · exact le
    · exact (least γ gm rg mg (rg.1.1.transitive η gt)).elim
  have qe := oe.transitive γ ge q qg
  have ce := oe.transitive q qe c cq
  have de := oe.transitive q qe d dq
  have asc' : AlmostSupercompactLimit z ω η :=
    fun i α V A ih he hV lim aV => asc i ih α V A he hV lim aV
  have getAtom (r : M.Domain) (rr : M.IsRegularCardinal J r) (er : M.MemberSubset η r)
      (T : M.Domain) (st : Oc_stationary_d r T) :
      ∃ A W, M.MemberSubset A T ∧ M.mem T W ∧ Oc_slice_d r A W ∧
        Maximal_d (ℳ := M) r W ∧ OrdComplete z η W := by
    obtain ⟨A,subA,ast,atm⟩ := atoms r rr (er d de) T st
    obtain ⟨W,sl⟩ := oc_slice_exists_l z r A
    have ult := stationary_atom_slice_maximal z hw (er ω we) rr ast atm sl
    have top : Oc_club_d r r :=
      ⟨⟨fun _ h => h,fun _ h _ => h⟩,rr.isLimitOrdinal.2.2⟩
    have TW := (sl T).mpr ⟨st.1,r,top,fun x xa _ => subA x xa⟩
    exact ⟨A,W,subA,TW,sl,ult,high_ordinary_atom_complete_at_threshold z hw oe we asc' rr er sl⟩
  have normDegree (r : M.Domain) (rr : M.IsRegularCardinal J r) (er : M.MemberSubset η r)
      (W : M.Domain) (ult : Maximal_d (ℳ := M) r W) (cmp : OrdComplete z η W)
      (free : Nonprincipal r W) :
      ∃ k, M.MemberSubset η k ∧ M.MemberSubset k r ∧ M.IsRegularCardinal J k ∧
        ∃ D, StratumNormalMeasure J k D := by
    by_cases all : OrdComplete z r W
    · have inf : M.IsInfiniteCardinal J ω r :=
        ⟨rr.1,ZF.exists_inclusionInjection z J (rr.1.1.transitive ω (er ω we))⟩
      have wk := full r W (er c ce) rr.1.1 ult.1 ult.2.1 all r rr.1.1
      obtain ⟨rk,V,vu,vn,vc⟩ := wellfounded_measurable_normal_measure z hw inf ult all free wk
      exact ⟨r,er,fun _ h => h,rk,V,vu.1,vu.2.1,vu.2.2,vn,vc⟩
    · obtain ⟨k,V,kr,ek,inf,_,_,vu,vc,vf⟩ :=
        ordinal_incomplete_ultra_has_proper_degree z we oe rr.1.1 ult cmp all
      have wk := full k V (ek c ce) inf.1.1 vu.1 vu.2.1 vc k inf.1.1
      obtain ⟨rk,D,du,dn,dc⟩ := wellfounded_measurable_normal_measure z hw inf vu vc vf wk
      exact ⟨k,ek,rr.1.1.transitive k kr,rk,D,du.1,du.2.1,du.2.2,dn,dc⟩
  refine ⟨η,μ,oe.transitive q qe b bq,oe,asc',em,rm,nm,?_,?_⟩
  · intro r rμ er rr
    have st : Oc_stationary_d r r := ⟨fun _ h => h,fun C cc => by
      obtain ⟨x,xc⟩ := cc.2 ω (er ω we)
      exact ⟨x,(cc.1.1 x xc.1),xc.1⟩⟩
    obtain ⟨A,W,_,_,sl,ult,cmp⟩ := getAtom r rr er r st
    obtain ⟨k,ek,kr,rk,nd⟩ := normDegree r rr er W ult cmp
      (high_complete_club_atom_nonprincipal z rr ult sl)
    have km : M.mem k μ := by
      rcases KP.ordinal_trichotomy_l K rk.1.1 rr.1.1 with eq|lt|gt
      · exact eq.symm ▸ rμ
      · exact rm.1.1.transitive r rμ k lt
      · exact (KP.mem_irrefl_d K r (kr r gt)).elim
    exact least k km rk nd ek
  · intro T st
    obtain ⟨A,W,subA,TW,sl,ult,cmp⟩ := getAtom μ rm em T st
    refine ⟨A,W,subA,TW,sl,ult,?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨k,V,km,ek,inf,_,_,vu,vc,vf⟩ :=
      ordinal_incomplete_ultra_has_proper_degree z we oe rm.1.1 ult cmp bad
    have wk := full k V (ek c ce) inf.1.1 vu.1 vu.2.1 vc k inf.1.1
    obtain ⟨rk,D,du,dn,dc⟩ := wellfounded_measurable_normal_measure z hw inf vu vc vf wk
    exact least k km rk ⟨D,du.1,du.2.1,du.2.2,dn,dc⟩ ek

#print axioms rankBerkeley_unbounded_sparse_full_ordinary_atoms

/-- If every stationary set contains a full-complete club atom, completeness
holds for the ordinary club filter itself. The family is one actual
internal function; its full intersection is constructed by Separation. -/
theorem ordinary_club_complete_of_full_atoms
    {δ F : M.Domain} (_reg : M.IsRegularCardinal J δ)
    (read : Oc_club_filter_d δ F)
    (atoms : ∀ T, Oc_stationary_d δ T → ∃ A U, M.MemberSubset A T ∧
      M.mem T U ∧ Oc_slice_d δ A U ∧ Maximal_d (ℳ := M) δ U ∧ OrdComplete z δ U) :
    OrdComplete z δ F := by
  intro l f ld ff
  obtainₛ B,br := ⟪x ∈ δ | ∀ i ∈ l, ∀ A ∈ F, rd_entry0_sat_l(i,A,f) → x ∈ A⟫ using J
  by_cases bf : M.mem B F
  · exact ⟨B,bf,fun i A il ia x xb => ((br x).mp xb).2 i il A
      (ff.output_mem_of_pairMember ia) ia⟩
  · obtainₛ T,tr := ⟪x ∈ δ | x ∉ B⟫
    have st : Oc_stationary_d δ T := ⟨fun x xt => ((tr x).mp xt).1,fun C cc => by
      apply Classical.byContradiction
      intro bad
      apply bf
      refine (read B).mpr ⟨fun x xb => ((br x).mp xb).1,C,cc,fun x xc => ?_⟩
      apply Classical.byContradiction
      intro nb
      exact bad ⟨x,(tr x).mpr ⟨cc.1.1 x xc,nb⟩,xc⟩⟩
    obtain ⟨A,U,_,tu,sl,ult,comp⟩ := atoms T st
    have fu : M.MemberSubset F U := fun H hf => by
      obtain ⟨hd,C,cc,sub⟩ := (read H).mp hf
      exact (sl H).mpr ⟨hd,C,cc,fun x _ xc => sub x xc⟩
    have ffU : M.IsSetFunctionFromTo J f l U :=
      ⟨ff.1,ff.2.1,fun i il => by
        obtain ⟨H,hf,ih⟩ := ff.2.2 i il
        exact ⟨H,fu H hf,ih⟩⟩
    obtain ⟨L,lu,sub⟩ := comp l f ld ffU
    obtain ⟨Y,yu,yt,yl⟩ := ult.1.2.2.2 T L tu lu
    obtain ⟨x,xy⟩ := ult.2.1 Y yu
    exact (((tr x).mp (yt x xy)).2) ((br x).mpr
      ⟨((tr x).mp (yt x xy)).1,fun i il H _ ih => sub i H il ih x (yl x xy)⟩) |>.elim

theorem rankBerkeley_unbounded_complete_ordinary_club_filter
    {ω lam b : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ η μ, M.mem b η ∧ M.IsOrdinal η ∧ AlmostSupercompactLimit z ω η ∧ M.MemberSubset η μ ∧
      M.IsRegularCardinal J μ ∧ (∃ D, StratumNormalMeasure J μ D) ∧
      (∀ r, M.mem r μ → M.MemberSubset η r → ¬ M.IsRegularCardinal J r) ∧
      (∀ F, Oc_club_filter_d μ F → OrdComplete z μ F) := by
  obtain ⟨η,μ,be,oe,asc,em,rm,nm,gap,atoms⟩ :=
    rankBerkeley_unbounded_sparse_full_ordinary_atoms z hw rb ob
  exact ⟨η,μ,be,oe,asc,em,rm,nm,gap,fun F read => ordinary_club_complete_of_full_atoms z rm read atoms⟩

#print axioms ordinary_club_complete_of_full_atoms
#print axioms rankBerkeley_unbounded_complete_ordinary_club_filter
end Goldberg.Internal
