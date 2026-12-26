import Goldberg.Q52SparseNormalStratum
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Genuine alternative. If there is no high weakly Mahlo, there are arbitrarily
high actual carriers μ with two NORMAL club atoms in strict Ketonen order.
The upper atom has measurable cofinality γ. The lower atom has the exact
cofinality τ selected by the normal γ-measure, with no lower bound asserted
on τ. These are not an unconditionally iteratable descending family. -/
theorem rankBerkeley_weaklyMahlo_or_normal_atom_descent {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    Question52 z ω lam ∨
    ∃ γ μ τ X Y U D W K h, M.mem b γ ∧ M.mem lam γ ∧ M.mem γ μ ∧ M.mem τ γ ∧
      M.IsRegularCardinal J γ ∧ M.IsRegularCardinal J μ ∧ M.IsRegularCardinal J τ ∧
      StratumNormalMeasure J γ D ∧ StratumAtomPiece J γ μ X ∧ Oc_slice_d μ X U ∧
      StratumNormalMeasure J μ U ∧ StratumAtomPiece J τ μ Y ∧ Oc_slice_d μ Y W ∧
      StratumNormalMeasure J μ W ∧ OrdComplete z μ W ∧
      (∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) ∧ M.IsSetFunctionFromTo J h X K ∧
      (∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V) ∧
      KetLimit (M := M) μ μ U h W ∧ KetLt (M := M) K W U := by
  by_cases yes : Question52 z ω lam
  · exact .inl yes
  right
  obtain ⟨c,oc,lc,fullUF⟩ := stratum_high_wellfounded_threshold z hw rb
  obtain ⟨t,ot,_,full⟩ := eventual_full_filter_wellfounded_of_rankBerkeley z hw rb
  obtain ⟨u,ou,_,cover⟩ := stratum_cover_color_below_rankBerkeley z hw rb
  obtainₛ P,pair := ⟪{t,u}⟫
  obtain ⟨q,oq,cq,up⟩ := ordinal_member_bound z oc P
  have tq := up t ((pair t).mpr (.inl rfl)) ot
  have uq := up u ((pair u).mpr (.inr rfl)) ou
  obtainₛ S,s := ⟪{b,b}⟫
  obtain ⟨p,op,qp,up'⟩ := ordinal_member_bound z oq S
  have bp := up' b ((s b).mpr (.inl rfl)) ob
  obtain ⟨γ,η,μ,X,U,D,pg,ge,oe,em,gm,rg,rm,nd,atX,xu,sl,nu,uc,asc,gap⟩ :=
    rankBerkeley_unbounded_normal_measured_stratum_with_ASC z hw rb op
  have qg := rg.1.1.transitive p pg q qp
  have cg := rg.1.1.transitive q qg c cq
  have tg := rg.1.1.transitive q qg t tq
  have te := oe.transitive γ ge t tg
  have um := rm.1.1.transitive γ gm u (rg.1.1.transitive q qg u uq)
  have lg := rg.1.1.transitive c cg lam lc
  have wg := rg.1.1.transitive lam lg ω rb.2.1
  have we := oe.transitive γ ge ω wg
  have wm := rm.1.1.transitive γ gm ω wg
  have du : Maximal_d (ℳ := M) γ D := ⟨nd.1,nd.2.1,nd.2.2.1⟩
  have uu : Maximal_d (ℳ := M) μ U := ⟨nu.1,nu.2.1,nu.2.2.1⟩
  have dc := normal_ultra_complete z rg du nd.2.2.2.1 nd.2.2.2.2
  have dw := fullUF γ γ D rg.1.1 wg rg.1.1 cg du dc
  have uw := fullUF μ μ U rm.1.1 wm rm.1.1 (rm.1.1.transitive γ gm c cg) uu uc
  obtain ⟨K,h,W,kr,hK,rows,wl,ww,lt⟩ := canonical_stratum_ketonen_predecessor z hw wg rg rm.1.1
    atX.1.1 atX.2.1 du nd.2.2.2.2 dw uw xu
  have rs a V (av : M.PairMember J a V h) := (rows a V av).1
  have wu := canonical_limit_maximal z uu xu hK (fun a V av => (rows a V av).2.1) wl ww
  have clubs := canonical_limit_contains_clubs z hw wg rg wm rm du nd.2.2.2.2 uu.1 nu.2.2.2.2
    xu atX.2.1 hK rs wl
  have weak := canonical_limit_weak_normal z hw wg rg rm.1.1 nd nu rs wl
  have wcγ : OrdComplete z γ W := stratum_limit_complete z uu.1 xu
    (fun i f ig iff' => uc i f (rm.1.1.transitive γ gm i ig) iff') hK (fun a V av => by
      obtain ⟨⟨f,fc,_,pv⟩,vu,_⟩ := rows a V av
      have am := atX.1.1 a (hK.input_mem_of_pairMember av)
      exact ⟨vu.1,push_ordinal_complete z
        (fc.isSetFunctionFromTo.mono_target_l J (rm.1.1.transitive a am)) pv du.1 dc⟩) wl
  have bad : ∃ C, Oc_club_d γ C ∧ ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a := by
    apply Classical.byContradiction
    intro no
    apply yes
    refine ⟨γ,lg,wg,rg,fun C cc => ?_⟩
    apply Classical.byContradiction
    intro empty
    exact no ⟨C,cc,fun a ac ra => empty ⟨a,ac,ra⟩⟩
  obtain ⟨C,cc,bc⟩ := bad
  obtain ⟨τ,T,tg',td,_,ct⟩ := constant_cofinality_on_bad_club z hw wg rg nd.2.2.2.1 nd.2.2.2.2 cc bc
  obtain ⟨i,iT⟩ := du.2.1 T td
  have rt := (ct i iT).2.isRegularCardinal z J
  obtain ⟨A,aw,afs⟩ := stratum_limit_transfers_fixed_cofinality z rm.1.1 du.1 uu.1 xu hK rs td
    (fun i it => (ct i it).2) wl
  obtain ⟨v,⟨vl,vco⟩,_⟩ := cover μ rm um τ rt (rm.1.1.transitive γ gm τ tg')
  obtain ⟨H,f,P',hc,pow,ff,cv,ai⟩ := stratum_cover_color_rows z vco
  obtain ⟨B,bw,ba,bh⟩ := wu.1.2.2.2 A H aw (clubs H hc)
  obtain ⟨j,Y,jv,jY,yw⟩ := complete_ultra_selects_actual_cover z wu wcγ
    (rg.1.1.transitive lam lg v vl) pow ff bw (fun a ab => cv a (bh a ab) (afs a (ba a ab)))
  have atY := (ai j Y jv jY).resolve_right (fun empty => by
    obtain ⟨a,ay⟩ := wu.2.1 Y yw; exact empty a ay)
  have sy := ordinary_club_extension_equals_atom wu.1 wu.2.1 clubs yw atY.2.2
  obtain ⟨F,fil,_,read,complete⟩ := ordinaryClubFilter_exists_and_complete z hw oe we asc rm em
  have wcη := atom_extension_complete z (B := Y) fil complete (F := F) (U := W) (fun A => (sy A).trans
    ⟨fun ⟨am,C,cc,inc⟩ => ⟨am,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ p => p⟩,fun a ac ax => inc a ax ac⟩,
     fun ⟨am,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg'⟩ := (read G).mp gF
                             exact ⟨am,C,cc,fun a ax ac => inc a (cg' a ac) ax⟩⟩)
  have wcμ : OrdComplete z μ W := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨κ,V,km,ek,inf,_,_,vu,vc,free⟩ :=
      ordinal_incomplete_ultra_has_proper_degree z we oe rm.1.1 wu wcη fail
    have wk := full κ V (ek t te) inf.1.1 vu.1 vu.2.1 vc κ inf.1.1
    obtain ⟨rk,N,nu',nn,nc⟩ := wellfounded_measurable_normal_measure z hw inf vu vc free wk
    exact gap κ km ek rk ⟨N,nu'.1,nu'.2.1,nu'.2.2,nn,nc⟩
  have norm := full_complete_weak_normal_is_normal z wu wcμ weak
  exact ⟨γ,μ,τ,X,Y,U,D,W,K,h,rg.1.1.transitive p pg b bp,lg,gm,tg',rg,rm,rt,nd,atX,sl,nu,atY,sy,
    ⟨wu.1,wu.2.1,wu.2.2,norm,clubs⟩,wcμ,kr,hK,rs,wl,lt⟩

#print axioms rankBerkeley_weaklyMahlo_or_normal_atom_descent

end Goldberg.Internal
