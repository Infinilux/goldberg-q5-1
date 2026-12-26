import Goldberg.Q52LadderComposition
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)


private theorem canonical_lift_normal_on_measured_gap {ω lam t γ μ D U W : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (lg : M.mem lam γ) (gm : M.mem γ μ)
    (rg : M.IsRegularCardinal J γ) (spm : StratumSparseMeasured J ω μ)
    (thg : M.mem t γ)
    (full : ∀ κ V, M.mem t κ → M.IsOrdinal κ → IsFilter_d (ℳ := M) κ V → Proper_d V →
      OrdComplete z κ V → ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z κ ξ V)
    (cover : ∀ τ, M.IsRegularCardinal J τ → M.mem τ μ → ∃ v, M.mem v lam ∧ StratumCoverColor J τ μ v)
    (bad : ∃ C, Oc_club_d γ C ∧ ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a)
    (nd : StratumNormalMeasure J γ D) (nu : StratumNormalMeasure J μ U)
    (wu : Maximal_d (ℳ := M) μ W) (lift : CanonicalStratumLift J γ μ D U W) :
    StratumNormalMeasure J μ W ∧
      ∃ τ Y, M.mem τ γ ∧ StratumAtomPiece J τ μ Y ∧ Oc_slice_d μ Y W := by
  have rm := spm.1
  have du : Maximal_d (ℳ := M) γ D := ⟨nd.1,nd.2.1,nd.2.2.1⟩
  have uu : Maximal_d (ℳ := M) μ U := ⟨nu.1,nu.2.1,nu.2.2.1⟩
  have dc := normal_ultra_complete z rg du nd.2.2.2.1 nd.2.2.2.2
  have uc := normal_ultra_complete z rm uu nu.2.2.2.1 nu.2.2.2.2
  obtain ⟨X,_,h,xu,axc,hK,rs,wl⟩ := lift
  have clubs := canonical_limit_contains_clubs z hw wg rg (rm.1.1.transitive γ gm ω wg) rm du
    nd.2.2.2.2 uu.1 nu.2.2.2.2 xu axc hK rs wl
  have weak := canonical_limit_weak_normal z hw wg rg rm.1.1 nd nu rs wl
  obtain ⟨C,cc,bc⟩ := bad
  obtain ⟨τ,T,tg',td,_,cts⟩ := constant_cofinality_on_bad_club z hw wg rg nd.2.2.2.1 nd.2.2.2.2 cc bc
  obtain ⟨i,it⟩ := du.2.1 T td
  have rt := (cts i it).2.isRegularCardinal z J
  have ct x (xt : M.mem x T) := (cts x xt).2
  have wcγ : OrdComplete z γ W := stratum_limit_complete z uu.1 xu
    (fun i f ig iff' => uc i f (rm.1.1.transitive γ gm i ig) iff') hK (fun a V av => by
      have ax := hK.input_mem_of_pairMember av
      have am := uu.1.1 X xu a ax
      obtain ⟨T,pt,vu,_⟩ := stratum_ladder_push_exists z (rm.1.1.transitive a am) (axc a ax) du
      obtain rfl := stratum_ladder_push_unique z hw wg rg (rm.1.1.transitive a am) du.1 nd.2.2.2.2 pt (rs a V av)
      obtain ⟨f,fc,_,pv⟩ := rs a T av
      exact ⟨vu.1,push_ordinal_complete z
        (fc.isSetFunctionFromTo.mono_target_l J (rm.1.1.transitive a am)) pv du.1 dc⟩) wl
  obtain ⟨A,aw,afs⟩ := stratum_limit_transfers_fixed_cofinality z rm.1.1 du.1 uu.1 xu hK rs td
    ct wl
  obtain ⟨v,vl,vco⟩ := cover τ rt (rm.1.1.transitive γ gm τ tg')
  obtain ⟨H,f,P',hc,pow,ff,cv,ai⟩ := stratum_cover_color_rows z vco
  obtain ⟨B,bw,ba,bh⟩ := wu.1.2.2.2 A H aw (clubs H hc)
  obtain ⟨j,Y,jv,jY,yw⟩ := complete_ultra_selects_actual_cover z wu wcγ
    (rg.1.1.transitive lam lg v vl) pow ff bw (fun a ab => cv a (bh a ab) (afs a (ba a ab)))
  have atY := (ai j Y jv jY).resolve_right (fun empty => by
    obtain ⟨a,ay⟩ := wu.2.1 Y yw; exact empty a ay)
  have sy := ordinary_club_extension_equals_atom wu.1 wu.2.1 clubs yw atY.2.2
  have nW := sparse_normalize_any_weak_slice z hw thg gm rg ⟨D,nd⟩ spm full wu weak sy
  exact ⟨nW.1,τ,Y,tg',atY,sy⟩

/-- Either the original question holds, or arbitrarily high sparse carriers
support a *whole internal cone* of normal atoms. The domain consists of all
normal club measures on γ. Every image on the same μ is a normal club atom
and a canonical strict predecessor of U; the whole source edge relation is
preserved. This is not injectivity on noncomparable nodes. -/
theorem rankBerkeley_weakMahlo_or_whole_normal_cone {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    Question52 z ω lam ∨ ∃ γ μ U A K R r θ F ρ,
      M.mem b γ ∧ M.mem lam γ ∧ M.mem γ μ ∧ StratumSparseMeasured J ω γ ∧
      StratumSparseMeasured J ω μ ∧ StratumNormalMeasure J μ U ∧
      (∀ D, M.mem D A ↔ StratumNormalMeasure J γ D) ∧
      ((∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) ∧
        (∀ V T, Rd_entry_d V T R ↔ M.mem V K ∧ M.mem T K ∧ KetLt (M := M) K V T) ∧ Wr_d J K R r) ∧
      M.PairMember J U θ r ∧ M.IsOrdinal θ ∧
      M.IsSetFunctionFromTo J F A K ∧ M.IsSetFunctionFromTo J ρ A θ ∧
      (∀ D W, M.PairMember J D W F ↔ M.mem D A ∧ CanonicalStratumLift J γ μ D U W) ∧
      (∀ D W, M.PairMember J D W F →
        StratumNormalMeasure J μ W ∧ (∃ τ Y, M.mem τ γ ∧ StratumAtomPiece J τ μ Y ∧ Oc_slice_d μ Y W) ∧
        CanonicalMeasureEdge J ω μ W U ∧ KetLt (M := M) K W U) ∧
      (∀ D a, M.PairMember J D a ρ ↔ ∃ W, M.PairMember J D W F ∧ M.PairMember J W a r) ∧
      ∀ D₀ D₁ W₀ W₁ s t, M.PairMember J D₀ W₀ F → M.PairMember J D₁ W₁ F →
        M.PairMember J D₀ s ρ → M.PairMember J D₁ t ρ → CanonicalMeasureEdge J ω γ D₀ D₁ →
        CanonicalMeasureEdge J ω μ W₀ W₁ ∧ KetLt (M := M) K W₀ W₁ ∧ M.mem s t := by
  classical
  by_cases done : Question52 z ω lam
  · exact .inl done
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
  obtain ⟨S₀,g,⟨γ,gs⟩,_,orb⟩ := rankBerkeley_successor_closed_normal_atom_orbit z hw rb op
  obtain ⟨pg,spg,μ,ms,_,gm,X,U,atX,xu,_,nu,uc⟩ := orb γ gs
  have spm := (orb μ ms).2.1
  have rg := spg.1
  have rm := spm.1
  have qg := rg.1.1.transitive p pg q qp
  have cg := rg.1.1.transitive q qg c cq
  have thg := rg.1.1.transitive q qg t tq
  have um := rm.1.1.transitive γ gm u (rg.1.1.transitive q qg u uq)
  have lg := rg.1.1.transitive c cg lam lc
  have wg := rg.1.1.transitive lam lg ω rb.2.1
  have wm := rm.1.1.transitive γ gm ω wg
  have uu : Maximal_d (ℳ := M) μ U := ⟨nu.1,nu.2.1,nu.2.2.1⟩
  have uw := fullUF μ μ U rm.1.1 wm rm.1.1 (rm.1.1.transitive γ gm c cg) uu uc
  have bad : ∃ C, Oc_club_d γ C ∧ ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a := by
    apply Classical.byContradiction
    intro nb
    apply done
    refine ⟨γ,lg,wg,rg,fun C cc => ?_⟩
    apply Classical.byContradiction
    intro nh
    exact nb ⟨C,cc,fun a ac ra => nh ⟨a,ac,ra⟩⟩
  obtainₛ Pγ,pγ := ⟪𝒫(γ)⟫
  obtainₛ Qγ,qγ := ⟪𝒫(Pγ)⟫
  obtainₛ A,Ar := ⟪D ∈ Qγ | StratumNormalMeasure(γ,D)⟫ using J
  have ar D : M.mem D A ↔ StratumNormalMeasure J γ D := (Ar D).trans ⟨And.right,
    fun nd => ⟨(qγ D).mpr (fun Z zD => (pγ Z).mpr (nd.1.1 Z zD)),nd⟩⟩
  have src D (da : M.mem D A) : Maximal_d (ℳ := M) γ D ∧
      (∀ C, Oc_club_d γ C → M.mem C D) ∧ KetWfFilter (M := M) γ D := by
    have nd := (ar D).mp da
    have du : Maximal_d (ℳ := M) γ D := ⟨nd.1,nd.2.1,nd.2.2.1⟩
    exact ⟨du,nd.2.2.2.2,fullUF γ γ D rg.1.1 wg rg.1.1 cg du (normal_ultra_complete z rg du nd.2.2.2.1 nd.2.2.2.2)⟩
  obtain ⟨K,R,r,θ,F,ρ,kr,uθ,oθ,ff,pf,fr,down,rptr,edge⟩ :=
    canonical_lifts_rank_whole_diagram_below_one_filter z hw wg rg rm.1.1 uu uw xu atX.2.1 src
  refine ⟨γ,μ,U,A,K,R,r,θ,F,ρ,rg.1.1.transitive p pg b bp,lg,gm,spg,spm,nu,ar,kr,uθ,oθ,
    ff,pf,fr,?_,rptr,edge⟩
  intro D W dw
  obtain ⟨da,lift⟩ := (fr D W).mp dw
  obtain ⟨du,dc,dwf⟩ := src D da
  obtain ⟨T,lt,tu,_,_⟩ := canonical_lift_in_Ketonen_cone z hw wg rg rm.1.1 du dc dwf uu uw xu atX.2.1 kr.1
  obtain rfl := canonical_lift_unique z hw wg rg rm.1.1 du.1 dc uu.1 lt lift
  obtain ⟨nw,ay⟩ := canonical_lift_normal_on_measured_gap z hw wg lg gm rg spm thg full
    (fun τ rt tm => by obtain ⟨v,vco,_⟩ := cover μ rm um τ rt tm; exact ⟨v,vco⟩)
    bad ((ar D).mp da) nu tu lift
  exact ⟨nw,ay,⟨γ,D,wg,rg,du,dc,dwf,lift⟩,down D T dw⟩
#print axioms rankBerkeley_weakMahlo_or_whole_normal_cone

end Goldberg.Internal
