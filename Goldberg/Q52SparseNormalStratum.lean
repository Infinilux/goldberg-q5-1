import Goldberg.Q52CanonicalStratumPush
import Goldberg.Q52CompletenessSpectrum
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Keep the actual separating ASC and its whole open right interval.
In particular a short incompleteness witness above this threshold would
have to normalize to a measure *strictly between* these actual ordinals. -/
theorem rankBerkeley_unbounded_gap_for_normalization_with_ASC {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ γ η μ X U, M.mem b γ ∧ M.mem γ η ∧ M.IsOrdinal η ∧ M.MemberSubset η μ ∧
      M.mem γ μ ∧ M.IsRegularCardinal J γ ∧ M.IsRegularCardinal J μ ∧
      (∃ D, StratumNormalMeasure J γ D) ∧ (∃ D, StratumNormalMeasure J μ D) ∧
      StratumAtomPiece J γ μ X ∧ M.mem X U ∧ Oc_slice_d μ X U ∧
      StratumSeedUltra (M := M) μ U ∧ StratumSeedWeak J μ U ∧ OrdComplete z η U ∧
      AlmostSupercompactLimit z ω η ∧ ∀ r, M.mem r μ → M.MemberSubset η r → M.IsRegularCardinal J r →
        ¬ ∃ D, StratumNormalMeasure J r D := by
  obtain ⟨γ,μ,X,U,_,bg,gm,rg,rm,_,p,XU,sl,ul,wn,_,mγ,sparse⟩ :=
    rankBerkeley_unbounded_measured_gap_atom z hw rb ob
  obtain ⟨_,nm,η,oe,we,em,asc,least⟩ := sparse
  have ge : M.mem γ η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rg.1.1 oe with eq|le|gt
    · exact (least γ gm rg mγ (eq ▸ fun _ h => h)).elim
    · exact le
    · exact (least γ gm rg mγ (rg.1.1.transitive η gt)).elim
  obtain ⟨F,fil,_,read,complete⟩ := ordinaryClubFilter_exists_and_complete z hw oe we
    (fun i α V A ih he hV lim aV => asc i ih α V A he hV lim aV) rm em
  have comp := atom_extension_complete z (B := X) fil complete (F := F) (U := U) (fun A => (sl A).trans
    ⟨fun ⟨am,C,cc,inc⟩ => ⟨am,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ p => p⟩,fun a ac ax => inc a ax ac⟩,
     fun ⟨am,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (read G).mp gF
                             exact ⟨am,C,cc,fun a ax ac => inc a (cg a ac) ax⟩⟩)
  exact ⟨γ,η,μ,X,U,bg,ge,oe,em,gm,rg,rm,mγ,nm,p,XU,sl,ul,wn,comp,(fun i α V A ih he hV lim aV => asc i ih α V A he hV lim aV),
    fun r rμ er rr nr => least r rμ rr nr er⟩

#print axioms rankBerkeley_unbounded_gap_for_normalization_with_ASC

theorem rankBerkeley_unbounded_gap_for_normalization {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ γ η μ X U, M.mem b γ ∧ M.mem γ η ∧ M.IsOrdinal η ∧ M.MemberSubset η μ ∧
      M.mem γ μ ∧ M.IsRegularCardinal J γ ∧ M.IsRegularCardinal J μ ∧
      (∃ D, StratumNormalMeasure J γ D) ∧ (∃ D, StratumNormalMeasure J μ D) ∧
      StratumAtomPiece J γ μ X ∧ M.mem X U ∧ Oc_slice_d μ X U ∧
      StratumSeedUltra (M := M) μ U ∧ StratumSeedWeak J μ U ∧ OrdComplete z η U ∧
      ∀ r, M.mem r μ → M.MemberSubset η r → M.IsRegularCardinal J r →
        ¬ ∃ D, StratumNormalMeasure J r D := by
  obtain ⟨γ,η,μ,X,U,bg,ge,oe,em,gm,rg,rm,mg,mm,ax,xu,sl,ul,wn,ce,_,gap⟩ :=
    rankBerkeley_unbounded_gap_for_normalization_with_ASC z hw rb ob
  exact ⟨γ,η,μ,X,U,bg,ge,oe,em,gm,rg,rm,mg,mm,ax,xu,sl,ul,wn,ce,gap⟩

/-- From ordinary rank Berkeley alone, with no choice or predecessor
measure assumptions, above every ordinal we produce a genuinely NORMAL
ultrafilter on μ, supported on a club atom of fixed cofinality γ. The
cofinality γ itself carries an actual normal measure. It is essential to
exclude *all* measured cardinals in the open-right ASC gap: equality of
the completeness threshold η and the carrier μ is not being assumed. -/
theorem rankBerkeley_unbounded_normal_measured_stratum_with_ASC {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ γ η μ X U D, M.mem b γ ∧ M.mem γ η ∧ M.IsOrdinal η ∧ M.MemberSubset η μ ∧
      M.mem γ μ ∧ M.IsRegularCardinal J γ ∧ M.IsRegularCardinal J μ ∧
      StratumNormalMeasure J γ D ∧ StratumAtomPiece J γ μ X ∧ M.mem X U ∧
      Oc_slice_d μ X U ∧ StratumNormalMeasure J μ U ∧ OrdComplete z μ U ∧
      AlmostSupercompactLimit z ω η ∧ ∀ r, M.mem r μ → M.MemberSubset η r → M.IsRegularCardinal J r →
        ¬ ∃ D, StratumNormalMeasure J r D := by
  obtain ⟨c,oc,lc,full⟩ := eventual_full_filter_wellfounded_of_rankBerkeley z hw rb
  obtainₛ S,s := ⟪{b,b}⟫
  obtain ⟨q,oq,cq,up⟩ := ordinal_member_bound z oc S
  have bq := up b ((s b).mpr (.inl rfl)) ob
  obtain ⟨γ,η,μ,X,U,qg,ge,oe,em,gm,rg,rm,⟨D,nd⟩,_,atX,xu,sl,ul,wn,cη,asc,gap⟩ :=
    rankBerkeley_unbounded_gap_for_normalization_with_ASC z hw rb oq
  have cg := rg.1.1.transitive q qg c cq
  have ce := oe.transitive γ ge c cg
  have we := oe.transitive c ce ω (oc.transitive lam lc ω rb.2.1)
  have complete : OrdComplete z μ U := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨κ,W,km,ek,inf,_,_,wu,wc,free⟩ :=
      ordinal_incomplete_ultra_has_proper_degree z we oe rm.1.1 ul cη fail
    have wk := full κ W (ek c ce) inf.1.1 wu.1 wu.2.1 wc κ inf.1.1
    obtain ⟨rk,V,vu,vn,vc⟩ := wellfounded_measurable_normal_measure z hw inf wu wc free wk
    exact gap κ km ek rk ⟨V,vu.1,vu.2.1,vu.2.2,vn,vc⟩
  have norm := full_complete_weak_normal_is_normal z ul complete wn
  have clubs C (cc : Oc_club_d μ C) : M.mem C U := (sl C).mpr ⟨cc.1.1,C,cc,fun _ _ c => c⟩
  exact ⟨γ,η,μ,X,U,D,rg.1.1.transitive q qg b bq,ge,oe,em,gm,rg,rm,nd,atX,xu,sl,
    ⟨ul.1,ul.2.1,ul.2.2,norm,clubs⟩,complete,asc,gap⟩

#print axioms rankBerkeley_unbounded_normal_measured_stratum_with_ASC
theorem rankBerkeley_unbounded_normal_measured_stratum {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ γ η μ X U D, M.mem b γ ∧ M.mem γ η ∧ M.IsOrdinal η ∧ M.MemberSubset η μ ∧
      M.mem γ μ ∧ M.IsRegularCardinal J γ ∧ M.IsRegularCardinal J μ ∧
      StratumNormalMeasure J γ D ∧ StratumAtomPiece J γ μ X ∧ M.mem X U ∧
      Oc_slice_d μ X U ∧ StratumNormalMeasure J μ U ∧ OrdComplete z μ U ∧
      ∀ r, M.mem r μ → M.MemberSubset η r → M.IsRegularCardinal J r →
        ¬ ∃ D, StratumNormalMeasure J r D := by
  obtain ⟨γ,η,μ,X,U,D,bg,ge,oe,em,gm,rg,rm,nd,ax,xu,sl,nu,cu,_,gap⟩ :=
    rankBerkeley_unbounded_normal_measured_stratum_with_ASC z hw rb ob
  exact ⟨γ,η,μ,X,U,D,bg,ge,oe,em,gm,rg,rm,nd,ax,xu,sl,nu,cu,gap⟩

#print axioms rankBerkeley_unbounded_normal_measured_stratum

end Goldberg.Internal
