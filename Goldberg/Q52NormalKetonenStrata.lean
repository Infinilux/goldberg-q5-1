import Goldberg.Q52LiveAtomOrbit
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Arbitrarily high *measured* lower cofinality in an actual strict descent
between two fully normal atoms on a common regular μ. Both τ and γ are normal
measurables; D on γ carries an atom of cofinality τ; W below U carries the
same τ on μ. There is no Mahlo-or-low-cofinality escape in this theorem. -/
theorem rankBerkeley_unbounded_high_normal_atom_descent {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ γ μ τ X Y U D W K h, M.mem b τ ∧ M.mem lam τ ∧ M.mem γ μ ∧ M.mem τ γ ∧
      M.IsRegularCardinal J γ ∧ M.IsRegularCardinal J μ ∧ M.IsRegularCardinal J τ ∧ (∃ N, StratumNormalMeasure J τ N) ∧
      (∃ T, M.mem T D ∧ StratumAtomPiece J τ γ T ∧ Oc_slice_d γ T D) ∧
      StratumNormalMeasure J γ D ∧ StratumAtomPiece J γ μ X ∧ Oc_slice_d μ X U ∧
      StratumNormalMeasure J μ U ∧ StratumAtomPiece J τ μ Y ∧ Oc_slice_d μ Y W ∧
      StratumNormalMeasure J μ W ∧ OrdComplete z μ W ∧
      (∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) ∧ M.IsSetFunctionFromTo J h X K ∧
      (∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V) ∧
      KetLimit (M := M) μ μ U h W ∧ KetLt (M := M) K W U := by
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
  obtain ⟨S₀,g,⟨τ,ts⟩,_,orb⟩ := rankBerkeley_successor_closed_normal_atom_orbit z hw rb op
  obtain ⟨pt,spt,γ,gs,_,tg',T,D,atT,td,slD,nd,_⟩ := orb τ ts
  obtain ⟨pg,spg,μ,ms,_,gm,X,U,atX,xu,sl,nu,uc⟩ := orb γ gs
  have spm := (orb μ ms).2.1
  have rt := spt.1
  have rg := spg.1
  have rm := spm.1
  have qg := rg.1.1.transitive p pg q qp
  have cg := rg.1.1.transitive q qg c cq
  have thg := rg.1.1.transitive q qg t tq
  have um := rm.1.1.transitive γ gm u (rg.1.1.transitive q qg u uq)
  have qt := rt.1.1.transitive p pt q qp
  have lτ := rt.1.1.transitive c (rt.1.1.transitive q qt c cq) lam lc
  have lg := rg.1.1.transitive τ tg' lam lτ
  have wg := rg.1.1.transitive lam lg ω rb.2.1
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
  obtain ⟨A,aw,afs⟩ := stratum_limit_transfers_fixed_cofinality z rm.1.1 du.1 uu.1 xu hK rs td
    atT.2.1 wl
  obtain ⟨v,⟨vl,vco⟩,_⟩ := cover μ rm um τ rt (rm.1.1.transitive γ gm τ tg')
  obtain ⟨H,f,P',hc,pow,ff,cv,ai⟩ := stratum_cover_color_rows z vco
  obtain ⟨B,bw,ba,bh⟩ := wu.1.2.2.2 A H aw (clubs H hc)
  obtain ⟨j,Y,jv,jY,yw⟩ := complete_ultra_selects_actual_cover z wu wcγ
    (rg.1.1.transitive lam lg v vl) pow ff bw (fun a ab => cv a (bh a ab) (afs a (ba a ab)))
  have atY := (ai j Y jv jY).resolve_right (fun empty => by
    obtain ⟨a,ay⟩ := wu.2.1 Y yw; exact empty a ay)
  have sy := ordinary_club_extension_equals_atom wu.1 wu.2.1 clubs yw atY.2.2
  have nW := sparse_normalize_any_weak_slice z hw thg gm rg spg.2.1 spm full wu weak sy
  exact ⟨γ,μ,τ,X,Y,U,D,W,K,h,rt.1.1.transitive p pt b bp,lτ,gm,tg',rg,rm,rt,spt.2.1,
    ⟨T,td,atT,slD⟩,nd,atX,sl,nu,atY,sy,nW.1,nW.2,kr,hK,rs,wl,lt⟩
#print axioms rankBerkeley_unbounded_high_normal_atom_descent

/-- Backwards-compatible weaker alternative. -/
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
  right
  obtain ⟨γ,μ,τ,X,Y,U,D,W,K,h,bt,lt',gm,tg,rg,rm,rt,_,_,nd,ax,sl,nu,ay,sy,nw,cw,
    kr,hk,rows,lim,desc⟩ := rankBerkeley_unbounded_high_normal_atom_descent z hw rb ob
  exact ⟨γ,μ,τ,X,Y,U,D,W,K,h,rg.1.1.transitive τ tg b bt,rg.1.1.transitive τ tg lam lt',
    gm,tg,rg,rm,rt,nd,ax,sl,nu,ay,sy,nw,cw,kr,hk,rows,lim,desc⟩
#print axioms rankBerkeley_weaklyMahlo_or_normal_atom_descent

end Goldberg.Internal
