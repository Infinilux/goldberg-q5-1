import Goldberg.Q52StratumEndpoint
import Goldberg.Q52KetonenWf
/-! A canonical local pushforward does not choose a ladder at each point:
any two continuous cofinal ladders of the same uncountable regular length
agree on an actual ordinary club of indices. All graphs live in M. -/
set_option warningAsError true
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)
private set_predicate StratumLadderLater / stratumLadderLater_m (f g i j) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,y,g) ∧ x ∈ y⟫

private theorem stratum_continuous_ladder_club_bound {ω γ α f g : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (fc : M.IsCofinalOrdinalSequence J f γ α) (fn : M.IsContinuousOrdinalSequence J f γ)
    (gc : M.IsCofinalOrdinalSequence J g γ α) :
    ∃ C, Oc_club_d γ C ∧ ∀ i x y, M.mem i C →
      M.PairMember J i x f → M.PairMember J i y g → ¬ M.mem y x := by
  let φ : BinarySchema 2 := ⟨closedₛ stratumLadderLater_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ((⟨Fin.elim0,fun _ => f⟩ : Env M 0).push f).push g
  have sat i j : φ.denote ρ i j ↔ StratumLadderLater (M := M) f g i j :=
    readₛ stratumLadderLater_sat_l z.1 ..
  obtainₛ R,rr := ⟪ranₛ(g)⟫ via gc.isSetFunctionFromTo
  obtain ⟨k,kf,kr⟩ := zf_least_in_ordinal_l z φ ρ (X := γ) rg.1.1 (fun i hi => by
    obtain ⟨x,xa,ix⟩ := fc.isSetFunctionFromTo.2.2 i hi
    obtain ⟨y,yr,xy⟩ := ((gc.range_isCofinalSubset z.1 rr).2.2 x).mp xa
    obtain ⟨j,jy⟩ := (rr y).mp yr
    exact ⟨j,gc.isSetFunctionFromTo.input_mem_of_pairMember jy,(sat i j).mpr ⟨x,y,ix,jy,xy⟩⟩)
  obtain ⟨C,cc,closed⟩ := oc_fn_club_l J z hw wg rg kf
  refine ⟨C,cc,fun i x y iC ix iy yx => ?_⟩
  obtain ⟨F,S,rest,ran,pc⟩ := ZF.cf_normal_prefix_l J fc fn ((closed i).mp iC).2.1 ix
  obtain ⟨u,uS,yu⟩ := ((pc.range_isCofinalSubset z.1 ran).2.2 y).mp yx
  obtain ⟨l,lu⟩ := (ran u).mp uS
  obtain ⟨li,luf⟩ := (rest.2 l u).mp lu
  obtain ⟨j,jg,lj⟩ := (fn0_function_l (ZF.modelsKP z) kf).2.2 l
    (rg.1.1.transitive i (cc.1.1 i iC) l li)
  have ji := ((closed i).mp iC).2.2 l j li lj
  obtain ⟨u',v,lu',jv,uv⟩ := (sat l j).mp (kr l j lj).2.2
  obtain rfl := fc.isSetFunctionFromTo.1.2 l u u' luf lu'
  have vy := gc.isIncreasing.2 j jg i (cc.1.1 i iC) ji v y jv iy
  have oy := gc.isLimitOrdinal.1.mem (gc.isSetFunctionFromTo.output_mem_of_pairMember iy)
  exact KP.mem_irrefl_d (ZF.modelsKP z) y (oy.transitive u (oy.transitive v vy u uv) y yu)

theorem stratum_continuous_ladders_agree_on_club {ω γ α f g : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (fc : M.IsCofinalOrdinalSequence J f γ α) (fn : M.IsContinuousOrdinalSequence J f γ)
    (gc : M.IsCofinalOrdinalSequence J g γ α) (gn : M.IsContinuousOrdinalSequence J g γ) :
    ∃ C, Oc_club_d γ C ∧ ∀ i x y, M.mem i C →
      M.PairMember J i x f → M.PairMember J i y g → x = y := by
  obtain ⟨C,cc,fg⟩ := stratum_continuous_ladder_club_bound z hw wg rg fc fn gc
  obtain ⟨D,dc,gf⟩ := stratum_continuous_ladder_club_bound z hw wg rg gc gn fc
  obtain ⟨E,ec,er⟩ := oc_inter_club_l J z hw wg rg cc dc
  refine ⟨E,ec,fun i x y iE ix iy => ?_⟩
  obtain ⟨iC,iD⟩ := (er i).mp iE
  rcases gc.isLimitOrdinal.1.compare_eq_l z.1 (fc.isSetFunctionFromTo.output_mem_of_pairMember ix)
      (gc.isSetFunctionFromTo.output_mem_of_pairMember iy) with h | xy | yx
  · exact h
  · exact (gf i y x iD iy ix xy).elim
  · exact (fg i x y iC ix iy yx).elim

#print axioms stratum_continuous_ladders_agree_on_club

section PushSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate StratumLadderPush / stratumLadderPush_m[𝒞] (γ μ D a V) in M using I :=
  ⟪∃ f, Formula.satisfies_isCofinalOrdinalSequence_iff(f,γ,a) ∧
    Formula.satisfies_isContinuousOrdinalSequence_iff(f,γ) ∧ fi_push_sat_l(μ,f,D,V)⟫
end PushSyntax

private theorem ladder_push_transport {γ μ D f g C U V : M.Domain}
    (ff : M.IsSetFunctionFromTo J f γ μ) (gf : M.IsSetFunctionFromTo J g γ μ)
    (fil : IsFilter_d (ℳ := M) γ D) (CD : M.mem C D)
    (agree : ∀ i x y, M.mem i C → M.PairMember J i x f → M.PairMember J i y g → x = y)
    (fu : Fi_push_d J μ f D U) (gv : Fi_push_d J μ g D V) :
    M.MemberSubset U V := by
  intro B BU
  obtain ⟨bm,A,AD,pre⟩ := (fu B).mp BU
  obtainₛ T,tr := ⟪i ∈ γ | ∃ y ∈ B, rd_entry0_sat_l(i,y,g)⟫
  have pull i : M.mem i T ↔ ∃ y, M.mem y B ∧ M.PairMember J i y g :=
    ⟨fun h => ((tr i).mp h).2,fun ⟨y,yB,iy⟩ => (tr i).mpr ⟨gf.input_mem_of_pairMember iy,y,yB,iy⟩⟩
  obtain ⟨Z,ZD,zA,zC⟩ := fil.2.2.2 A C AD CD
  have zT : M.MemberSubset Z T := by
    intro i iZ
    obtain ⟨x,xB,ix⟩ := (pre i).mp (zA i iZ)
    obtain ⟨y,_,iy⟩ := gf.2.2 i (ff.input_mem_of_pairMember ix)
    exact (pull i).mpr ⟨y,agree i x y (zC i iZ) ix iy ▸ xB,iy⟩
  exact (gv B).mpr ⟨bm,T,fil.2.2.1 Z T ZD zT (fun i iT => ((tr i).mp iT).1),pull⟩

theorem stratum_ladder_push_unique {ω γ μ D a U V : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (am : M.MemberSubset a μ) (fil : IsFilter_d (ℳ := M) γ D)
    (clubs : ∀ C, Oc_club_d γ C → M.mem C D)
    (fu : StratumLadderPush J γ μ D a U) (gv : StratumLadderPush J γ μ D a V) : U = V := by
  obtain ⟨f,fc,fn,pf⟩ := fu
  obtain ⟨g,gc,gn,pg⟩ := gv
  have weak {k} (kf : M.IsSetFunctionFromTo J k γ a) : M.IsSetFunctionFromTo J k γ μ :=
    ⟨kf.1,kf.2.1,fun i hi => by obtain ⟨y,ya,iy⟩ := kf.2.2 i hi; exact ⟨y,am y ya,iy⟩⟩
  obtain ⟨C,cc,agree⟩ := stratum_continuous_ladders_agree_on_club z hw wg rg fc fn gc gn
  have ff := weak fc.isSetFunctionFromTo
  have gf := weak gc.isSetFunctionFromTo
  have cu := clubs C cc
  exact z.1.eq_of_same_members U V (fun B => ⟨ladder_push_transport z ff gf fil cu agree pf pg B,
    ladder_push_transport z gf ff fil cu (fun i y x ic iy ix => (agree i x y ic ix iy).symm) pg pf B⟩)

theorem stratum_ladder_push_exists {γ μ D a : M.Domain}
    (am : M.MemberSubset a μ) (cf : M.IsCofinality J γ a)
    (ul : Maximal_d (ℳ := M) γ D) :
    ∃ V, StratumLadderPush J γ μ D a V ∧ Maximal_d (ℳ := M) μ V ∧ M.mem a V := by
  obtain ⟨_,c⟩ := cf.hasCofinalSequence
  have lim := c.isLimitOrdinal
  obtain ⟨f,fc,fn,_⟩ := ZF.cf_normal_cofinal_l J z cf (fun (i : M.Domain) (hi : M.mem i a) => hi) lim.2.2
  have weak : M.IsSetFunctionFromTo J f γ μ :=
    ⟨fc.isSetFunctionFromTo.1,fc.isSetFunctionFromTo.2.1,fun i hi => by
      obtain ⟨y,ya,iy⟩ := fc.isSetFunctionFromTo.2.2 i hi; exact ⟨y,am y ya,iy⟩⟩
  obtain ⟨V,pf,uv⟩ := fi_push_ultra_l J z weak ul
  refine ⟨V,⟨f,fc,fn,pf⟩,uv,(pf a).mpr ⟨am,γ,ul.1.2.1,fun i => ⟨?_,?_⟩⟩⟩
  · exact fc.isSetFunctionFromTo.2.2 i
  · rintro ⟨y,_,iy⟩
    exact fc.isSetFunctionFromTo.input_mem_of_pairMember iy

/-- One model-owned graph assigns the canonical local measure at every
member of a whole cofinality stratum. No choice of a simultaneous ladder
system, and no normal measure on the outer μ, are assumed. -/
theorem stratum_ladder_push_family {ω γ μ D X : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (om : M.IsOrdinal μ) (xm : M.MemberSubset X μ) (stratum : ∀ a, M.mem a X → M.IsCofinality J γ a)
    (ul : Maximal_d (ℳ := M) γ D) (clubs : ∀ C, Oc_club_d γ C → M.mem C D) :
    ∃ K h, M.IsSetFunctionFromTo J h X K ∧
      ∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V ∧
        Maximal_d (ℳ := M) μ V ∧ M.mem a V := by
  obtainₛ P,p := ⟪𝒫(μ)⟫
  obtainₛ K,k := ⟪𝒫(P)⟫
  have am a (ax : M.mem a X) := om.transitive a (xm a ax)
  obtainₛ h,hf,hr := ⟪a ∈ X ↦ V ∈ K | StratumLadderPush(γ,μ,D,a,V)⟫ using J
  case total =>
    intro a ax
    obtain ⟨V,pf,_,_⟩ := stratum_ladder_push_exists z (am a ax) (stratum a ax) ul
    exact ⟨V,pf⟩
  case unique =>
    intro a ax V T v t
    exact stratum_ladder_push_unique z hw wg rg (am a ax) ul.1 clubs v t
  case bound =>
    intro a V _ hV
    obtain ⟨_,_,_,push⟩ := hV
    exact (k V).mpr fun B bv => (p B).mpr ((push B).mp bv).1
  refine ⟨K,h,hf,fun a V aV => ?_⟩
  obtain ⟨ax,pushV⟩ := (hr a V).mp aV
  obtain ⟨W,pw,uw,aw⟩ := stratum_ladder_push_exists z (am a ax) (stratum a ax) ul
  obtain rfl := stratum_ladder_push_unique z hw wg rg (am a ax) ul.1 clubs pushV pw
  exact ⟨pushV,uw,aw⟩

#print axioms stratum_ladder_push_family

theorem stratum_high_wellfounded_threshold {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ c, M.IsOrdinal c ∧ M.mem lam c ∧ ∀ δ ε F, M.IsOrdinal δ → M.mem ω δ →
      M.IsOrdinal ε → M.mem c ε → Maximal_d (ℳ := M) δ F → OrdComplete z ε F →
      KetWfFilter (M := M) δ F := by
  obtain ⟨c,oc,lc,full⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  refine ⟨c,oc,lc,fun δ ε F od wd oe ce ul cp => ?_⟩
  obtain ⟨L,_,_,_,_,_,_,_,all,extend⟩ := full δ ε od wd oe ce
  obtain ⟨T,TL,sub⟩ := extend F ul.1 ul.2.1 cp
  obtain ⟨tu,_,tw⟩ := all T TL
  obtain rfl := z.1.eq_of_same_members T F (fun B => ⟨ul.2.2 T tu.1 tu.2.1 sub B,sub B⟩)
  exact ⟨tu.1,tu.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr (tw ξ oξ)⟩

/-- The canonical family yields an actual strict predecessor in the
well-founded Ketonen relation, not merely a family of pairwise possible
row witnesses. The strictness uses a ∈ D_a for every a in the seed. -/
theorem canonical_stratum_ketonen_predecessor {ω γ μ X D U : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (om : M.IsOrdinal μ) (xm : M.MemberSubset X μ) (stratum : ∀ a, M.mem a X → M.IsCofinality J γ a)
    (du : Maximal_d (ℳ := M) γ D) (clubs : ∀ C, Oc_club_d γ C → M.mem C D)
    (dw : KetWfFilter (M := M) γ D) (uw : KetWfFilter (M := M) μ U) (xu : M.mem X U) :
    ∃ K h W, (∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) ∧ M.IsSetFunctionFromTo J h X K ∧
      (∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V ∧
        Maximal_d (ℳ := M) μ V ∧ M.mem a V) ∧ KetLimit (M := M) μ μ U h W ∧
      KetWfFilter (M := M) μ W ∧ KetLt (M := M) K W U := by
  obtain ⟨_,h,hf,all⟩ := stratum_ladder_push_family z hw wg rg om xm stratum du clubs
  obtain ⟨K,kr⟩ := ketonen_filter_space z μ
  have rowwf a V (av : M.PairMember J a V h) : KetWfFilter (M := M) μ V := by
    obtain ⟨⟨f,fc,_,pv⟩,vu,_⟩ := all a V av
    have aμ := xm a (hf.input_mem_of_pairMember av)
    have ff : M.IsSetFunctionFromTo J f γ μ := fc.isSetFunctionFromTo.mono_target_l J (om.transitive a aμ)
    exact ⟨vu.1,vu.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr (push_reduced_wellfounded z ff pv
      ((ketReducedWf_iff z).mp (dw.2.2 ξ oξ)))⟩
  have hK : M.IsSetFunctionFromTo J h X K := ⟨hf.1,hf.2.1,fun a ax => by
    obtain ⟨V,_,av⟩ := hf.2.2 a ax; exact ⟨V,(kr V).mpr (rowwf a V av),av⟩⟩
  obtain ⟨W,wlim,ww⟩ := ketonen_limit_exists z uw xu (fun a ax => by
    obtain ⟨V,_,av⟩ := hK.2.2 a ax; exact ⟨V,av,rowwf a V av⟩) hf.1
  exact ⟨K,h,W,kr,hK,all,wlim,ww,X,h,xu,fn0_of_function_l (ZF.modelsKP z) hK,
    fun a _ V _ av => (all a V av).2.2,fun B BW => ((wlim B).mp BW).2⟩

#print axioms stratum_high_wellfounded_threshold
#print axioms canonical_stratum_ketonen_predecessor

/-- Unconditional, arbitrarily high strict Ketonen descent on actual
regulars. The upper filter is the weakly normal club atom on the measured
cofinality γ. The lower filter is the limit of the canonical local
pushforwards of one and the same actual normal D on γ. -/
theorem rankBerkeley_unbounded_canonical_Ketonen_strata {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ γ μ X U D K h W, M.mem b γ ∧ M.mem γ μ ∧ M.IsRegularCardinal J γ ∧
      M.IsRegularCardinal J μ ∧ StratumNormalMeasure J γ D ∧ StratumAtomPiece J γ μ X ∧
      Oc_slice_d μ X U ∧ StratumSeedWeak J μ U ∧
      (∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) ∧ M.IsSetFunctionFromTo J h X K ∧
      (∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V ∧
        Maximal_d (ℳ := M) μ V ∧ M.mem a V) ∧ KetLimit (M := M) μ μ U h W ∧
      KetWfFilter (M := M) μ W ∧ KetWfFilter (M := M) μ U ∧ KetLt (M := M) K W U := by
  obtain ⟨c,oc,lc,full⟩ := stratum_high_wellfounded_threshold z hw rb
  obtainₛ T,t := ⟪{b,b}⟫
  obtain ⟨k,ok,ck,up⟩ := ordinal_member_bound z oc T
  have bk := up b ((t b).mpr (.inl rfl)) ob
  obtain ⟨e,ke,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb ok
  have ce := oe.transitive k ke c ck
  have we := oe.transitive c ce ω (oc.transitive lam lc ω rb.2.1)
  obtain ⟨γ,μ,X,U,_,eg,gm,rg,rm,_,atX,XU,sl,ul,wn,_,⟨D,nd⟩,_⟩ :=
    rankBerkeley_unbounded_measured_weak_normal_atomic_stratum z hw rb oe
  have wg := rg.1.1.transitive e eg ω we
  have wm := rm.1.1.transitive γ gm ω wg
  have du : Maximal_d (ℳ := M) γ D := ⟨nd.1,nd.2.1,nd.2.2.1⟩
  have uu : Maximal_d (ℳ := M) μ U := ul
  have kd := full γ γ D rg.1.1 wg rg.1.1 (rg.1.1.transitive e eg c ce) du
    (normal_ultra_complete z rg du nd.2.2.2.1 nd.2.2.2.2)
  obtain ⟨F,fil,_,read,complete⟩ := ordinaryClubFilter_exists_and_complete z hw oe we asc rm
    (rm.1.1.transitive e (rm.1.1.transitive γ gm e eg))
  have comp := atom_extension_complete z (B := X) fil complete (F := F) (U := U) (fun A => (sl A).trans
    ⟨fun ⟨am,C,cc,inc⟩ => ⟨am,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ p => p⟩,fun a ac ax => inc a ax ac⟩,
     fun ⟨am,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (read G).mp gF
                             exact ⟨am,C,cc,fun a ax ac => inc a (cg a ac) ax⟩⟩)
  have ku := full μ e U rm.1.1 wm oe ce uu comp
  obtain ⟨K,h,W,kr,hK,all,wl,kw,lt⟩ := canonical_stratum_ketonen_predecessor z hw wg rg rm.1.1
    atX.1.1 atX.2.1 du nd.2.2.2.2 kd ku XU
  exact ⟨γ,μ,X,U,D,K,h,W,rg.1.1.transitive e eg b (oe.transitive k ke b bk),gm,rg,rm,nd,
    atX,sl,wn,kr,hK,all,wl,kw,ku,lt⟩

#print axioms rankBerkeley_unbounded_canonical_Ketonen_strata

private set_predicate StratumRowContains / stratumRowContains_m (h i B) in M :=
  ⟪∃ V, rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫

theorem canonical_limit_maximal {μ X U h W K : M.Domain}
    (uu : Maximal_d (ℳ := M) μ U) (xu : M.mem X U)
    (hh : M.IsSetFunctionFromTo J h X K)
    (loc : ∀ a V, M.PairMember J a V h → Maximal_d (ℳ := M) μ V)
    (wl : KetLimit (M := M) μ μ U h W) (ww : KetWfFilter (M := M) μ W) :
    Maximal_d (ℳ := M) μ W := by
  refine ⟨ww.1,ww.2.1,fun G gf gp wG B bG => ?_⟩
  obtainₛ P,pow := ⟪𝒫(μ)⟫
  obtainₛ T,tr := ⟪a ∈ X | StratumRowContains(h,a,B)⟫
  obtainₛ N,nr := ⟪a ∈ μ | a ∉ T⟫
  have xm := uu.1.1 X xu
  rcases maximal_decides_d (ZF.modelsKP z) pow uu (fun a aT => xm a ((tr a).mp aT).1) nr with tU | nU
  · exact (wl B).mpr ⟨gf.1 B bG,T,tU,fun a aT => ((tr a).mp aT).2⟩
  · obtainₛ A,ar := ⟪a ∈ X | a ∈ N⟫
    obtainₛ Z,zr := ⟪a ∈ μ | a ∉ B⟫
    have au := inter_mem_d uu.1 xu nU ar
    have zW : M.mem Z W := (wl Z).mpr ⟨fun a az => ((zr a).mp az).1,A,au,fun a aa => by
      obtain ⟨ax,an⟩ := (ar a).mp aa
      obtain ⟨V,_,av⟩ := hh.2.2 a ax
      rcases maximal_decides_d (ZF.modelsKP z) pow (loc a V av) (gf.1 B bG) zr with bv|zv
      · exact (((nr a).mp an).2 ((tr a).mpr ⟨ax,V,av,bv⟩)).elim
      · exact ⟨V,av,zv⟩⟩
    obtain ⟨Y,yG,yB,yZ⟩ := gf.2.2.2 B Z bG (wG Z zW)
    obtain ⟨i,iy⟩ := gp Y yG
    exact (((zr i).mp (yZ i iy)).2 (yB i iy)).elim

private theorem stratum_accum_extension {ω μ C : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (rm : M.IsRegularCardinal J μ) (c : Oc_club_d μ C) :
    ∃ L, Oc_club_d μ L ∧ ∀ a, M.mem a L → Oc_acc_d C a := by
  obtainₛ L,lr := ⟪a ∈ μ | Oc_acc_d(C,a)⟫
  have sub a (h : M.mem a L) := ((lr a).mp h).1
  have acc a (h : M.mem a L) := ((lr a).mp h).2
  refine ⟨L,⟨⟨sub,?_⟩,?_⟩,acc⟩
  · intro a am h
    have co b (ba : M.mem b a) : ∃ v, M.mem v a ∧ M.mem b v ∧ M.mem v C := by
      obtain ⟨s,sa,bs,sL⟩ := h.2 b ba
      obtain ⟨v,vs,bv,vC⟩ := (acc s sL).2 b bs
      exact ⟨v,(rm.1.1.mem am).transitive s sa v vs,bv,vC⟩
    obtain ⟨b,ba,_⟩ := h.1
    obtain ⟨v,va,_,vC⟩ := co b ba
    exact (lr a).mpr ⟨am,⟨v,va,vC⟩,co⟩
  · intro b bm
    obtain ⟨a,am,ba,ac,_⟩ := oc_common_acc_l J z hw wm rm c.1.1 c.1.1 c.2 c.2 bm
    exact ⟨a,(lr a).mpr ⟨am,ac⟩,ba⟩

theorem canonical_limit_contains_clubs {ω γ μ X D U h W K : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (wm : M.mem ω μ) (rm : M.IsRegularCardinal J μ)
    (du : Maximal_d (ℳ := M) γ D) (dclub : ∀ C, Oc_club_d γ C → M.mem C D)
    (uf : IsFilter_d (ℳ := M) μ U) (uclub : ∀ C, Oc_club_d μ C → M.mem C U)
    (xu : M.mem X U) (stratum : ∀ a, M.mem a X → M.IsCofinality J γ a)
    (hh : M.IsSetFunctionFromTo J h X K) (rows : ∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V)
    (wl : KetLimit (M := M) μ μ U h W) : ∀ C, Oc_club_d μ C → M.mem C W := by
  intro C c
  obtain ⟨L,lc,acc⟩ := stratum_accum_extension z hw wm rm c
  obtain ⟨A,au,ax,al⟩ := uf.2.2.2 X L xu (uclub L lc)
  refine (wl C).mpr ⟨c.1.1,A,au,fun a aa => ?_⟩
  obtain ⟨V,_,av⟩ := hh.2.2 a (ax a aa)
  obtainₛ S,sr := ⟪v ∈ a | v ∈ C⟫
  have am := uf.1 X xu a (ax a aa)
  have sclub : Oc_club_d a S := by
    refine ⟨⟨fun v vs => ((sr v).mp vs).1,fun v va hit => (sr v).mpr ⟨va,c.1.2 v
      (rm.1.1.transitive a am v va) ?_⟩⟩,?_⟩
    · obtain ⟨t,tv,tS⟩ := hit.1
      exact ⟨⟨t,tv,((sr t).mp tS).2⟩,fun b bv => by
        obtain ⟨t,tv,bt,tS⟩ := hit.2 b bv; exact ⟨t,tv,bt,((sr t).mp tS).2⟩⟩
    · intro b ba
      obtain ⟨v,va,bv,vC⟩ := (acc a (al a aa)).2 b ba
      exact ⟨v,(sr v).mpr ⟨va,vC⟩,bv⟩
  obtain ⟨f,fc,fn,sel⟩ := ZF.cf_normal_cofinal_l J z (stratum a (ax a aa)) sclub.1.1 sclub.2
  have ff := fc.isSetFunctionFromTo.mono_target_l J (rm.1.1.transitive a am)
  obtain ⟨V',pv,_⟩ := fi_push_ultra_l J z ff du
  have eqV := stratum_ladder_push_unique z hw wg rg (rm.1.1.transitive a am) du.1 dclub
    (rows a V av) (show StratumLadderPush J γ μ D a V' from ⟨f,fc,fn,pv⟩)
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  have rs := oc_normal_range_subset_l J z fc fn rr sclub.1 sel
  refine ⟨V,av,eqV ▸ (pv C).mpr ⟨c.1.1,γ,du.1.2.1,fun i => ⟨fun ig => ?_,fun ⟨_,_,iy⟩ =>
    ff.input_mem_of_pairMember iy⟩⟩⟩
  obtain ⟨y,_,iy⟩ := ff.2.2 i ig
  exact ⟨y,((sr y).mp (rs y ((rr y).mpr ⟨i,iy⟩))).2,iy⟩

#print axioms canonical_limit_contains_clubs
#print axioms canonical_limit_maximal

private set_predicate StratumLimitRow / stratumLimitRow_m (X h f i A) in M :=
  ⟪∃ B, rd_entry0_sat_l(i,B,f) ∧
    ∀ a, a ∈ A ↔ a ∈ X ∧ StratumRowContains(h,a,B)⟫

/-- A uniform lower completeness degree survives the genuine limit. The
row membership sets are obtained by separation, not a choice of measure-
one witnesses indexed by the length of a sequence. -/
theorem stratum_limit_complete {μ X U h W K γ : M.Domain}
    (uf : IsFilter_d (ℳ := M) μ U) (ux : M.mem X U)
    (uc : OrdComplete z γ U) (hh : M.IsSetFunctionFromTo J h X K)
    (rows : ∀ a V, M.PairMember J a V h → IsFilter_d (ℳ := M) μ V ∧ OrdComplete z γ V)
    (wl : KetLimit (M := M) μ μ U h W) : OrdComplete z γ W := by
  intro l f lg ff
  have existsRow i (il : M.mem i l) : ∃ A, StratumLimitRow (M := M) X h f i A ∧ M.mem A U := by
    obtain ⟨B,bw,iB⟩ := ff.2.2 i il
    obtainₛ A,ar := ⟪a ∈ X | StratumRowContains(h,a,B)⟫
    obtain ⟨_,S,su,yes⟩ := (wl B).mp bw
    obtain ⟨T,tu,tx,ts⟩ := uf.2.2.2 X S ux su
    exact ⟨A,⟨B,iB,ar⟩,uf.2.2.1 T A tu (fun a at' => (ar a).mpr ⟨tx a at',yes a (ts a at')⟩)
      (fun a aA => uf.1 X ux a ((ar a).mp aA).1)⟩
  obtainₛ g,gf,gr := ⟪i ∈ l ↦ A ∈ U | StratumLimitRow(X,h,f,i,A) ∧ A ∈ U⟫ using J
  case unique =>
    intro i _ A T a t
    obtain ⟨⟨B,iB,ar⟩,_⟩ := a
    obtain ⟨⟨Y,iY,tr⟩,_⟩ := t
    obtain rfl := ff.1.2 i B Y iB iY
    exact z.1.eq_of_same_members A T (fun a => (ar a).trans (tr a).symm)
  obtain ⟨L,lu,lb⟩ := uc l g lg gf
  obtain ⟨S,su,sx,sl⟩ := uf.2.2.2 X L ux lu
  obtainₛ Z,zr := ⟪x ∈ μ | ∀ i ∈ l, ∀ B, rd_entry0_sat_l(i,B,f) → x ∈ B⟫
  have zm x (xz : M.mem x Z) := ((zr x).mp xz).1
  refine ⟨Z,(wl Z).mpr ⟨zm,S,su,fun a sa => ?_⟩,fun i B il iB x xz => ((zr x).mp xz).2 i il B iB⟩
  obtain ⟨V,_,av⟩ := hh.2.2 a (sx a sa)
  have fb i B (il : M.mem i l) (iB : M.PairMember J i B f) : M.mem B V := by
    obtain ⟨A,_,iA⟩ := gf.2.2 i il
    obtain ⟨_,⟨B',iB',ar⟩,_⟩ := (gr i A).mp iA
    obtain rfl := ff.1.2 i B B' iB iB'
    obtain ⟨T,aT,bT⟩ := ((ar a).mp (lb i A il iA a (sl a sa))).2
    exact hh.1.2 a T V aT av ▸ bT
  have fV : M.IsSetFunctionFromTo J f l V := ⟨ff.1,ff.2.1,fun i il => by
    obtain ⟨B,_,iB⟩ := ff.2.2 i il; exact ⟨B,fb i B il iB,iB⟩⟩
  obtain ⟨vf,vc⟩ := rows a V av
  obtain ⟨Y,yv,small⟩ := vc l f lg fV
  exact ⟨V,av,vf.2.2.1 Y Z yv (fun x xy => (zr x).mpr ⟨vf.1 Y yv x xy,
    fun i il B iB => small i B il iB x xy⟩) zm⟩

/-- Cofinality of a limit index is preserved by a normal ladder. -/
theorem stratum_ladder_preserves_cofinality {γ α f i y τ : M.Domain}
    (fc : M.IsCofinalOrdinalSequence J f γ α) (fn : M.IsContinuousOrdinalSequence J f γ)
    (iy : M.PairMember J i y f) (ci : M.IsCofinality J τ i) : M.IsCofinality J τ y := by
  obtain ⟨_,seq⟩ := ci.hasCofinalSequence
  obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J fc fn seq.isLimitOrdinal iy
  have nd : M.IsCofinalNondecreasingOrdinalSequence J F i y :=
    ⟨pc.1,⟨pc.2.1.1,fun a ha b hb ab v w av bw => .inr (pc.2.1.2 a ha b hb ab v w av bw)⟩,pc.2.2⟩
  obtain ⟨r,cr⟩ := ZF.cofinality_exists_l J z pc.1
  exact (nd.cofinality_eq_lengthCofinality z J ci cr).symm ▸ cr

theorem stratum_limit_transfers_fixed_cofinality {γ μ X D U h W K τ T : M.Domain}
    (om : M.IsOrdinal μ) (du : IsFilter_d (ℳ := M) γ D)
    (uf : IsFilter_d (ℳ := M) μ U) (xu : M.mem X U)
    (hh : M.IsSetFunctionFromTo J h X K) (rows : ∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V)
    (td : M.mem T D) (ct : ∀ i, M.mem i T → M.IsCofinality J τ i)
    (wl : KetLimit (M := M) μ μ U h W) :
    ∃ Y, M.mem Y W ∧ ∀ y, M.mem y Y → M.IsCofinality J τ y := by
  obtainₛ Y,yr := ⟪y ∈ μ | isCof(τ,y)⟫ using J
  have ym y (yy : M.mem y Y) := ((yr y).mp yy).1
  refine ⟨Y,(wl Y).mpr ⟨ym,X,xu,fun a ax => ?_⟩,fun y yy => ((yr y).mp yy).2⟩
  obtain ⟨V,_,av⟩ := hh.2.2 a ax
  obtain ⟨f,fc,fn,pv⟩ := rows a V av
  have ff := fc.isSetFunctionFromTo.mono_target_l J (om.transitive a (uf.1 X xu a ax))
  obtain ⟨B,br⟩ := YesMetaZFC.SetTheory.Combinatorics.fe_pull_exists_l J z ff Y
  have tb i (it : M.mem i T) : M.mem i B := by
    obtain ⟨y,ym',iy⟩ := ff.2.2 i (du.1 T td i it)
    exact (br i).mpr ⟨y,(yr y).mpr ⟨ym',stratum_ladder_preserves_cofinality z fc fn iy (ct i it)⟩,iy⟩
  exact ⟨V,av,(pv Y).mpr ⟨ym,B,du.2.2.1 T B td tb (fun i ib => by
    obtain ⟨_,_,iy⟩ := (br i).mp ib; exact ff.input_mem_of_pairMember iy),br⟩⟩

#print axioms stratum_limit_complete
#print axioms stratum_limit_transfers_fixed_cofinality

private set_predicate StratumLadderRegress / stratumLadderRegress_m (g f i j) in M :=
  ⟪j ∈ i ∧ ∃ x y v, rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(x,y,f) ∧
    rd_entry0_sat_l(j,v,g) ∧ y ∈ v⟫

set_predicate StratumBelowRow / stratumBelowRow_m (S f b T) in M :=
  ⟪∀ x, x ∈ T ↔ x ∈ S ∧ ∃ y ∈ b, rd_entry0_sat_l(x,y,f)⟫

/-- A fixed regressive function is bounded below a on a D_a-positive
set. Normality of D is used on the *index* j<i, not illicitly as
normality of D_a on the possibly singular a. -/
theorem canonical_row_weak_bound {ω γ μ a D V S f : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (om : M.IsOrdinal μ) (am : M.mem a μ) (pd : StratumNormalMeasure J γ D)
    (row : StratumLadderPush J γ μ D a V) (sv : M.mem S V)
    (ff : M.IsSetFunctionFromTo J f S μ)
    (down : ∀ x y, M.mem x S → M.PairMember J x y f → M.mem y x) :
    ∃ b, M.mem b a ∧ ∃ T, StratumBelowRow (M := M) S f b T ∧ M.mem T V := by
  obtain ⟨g,gc,gn,gv⟩ := row
  have gf := gc.isSetFunctionFromTo.mono_target_l J (om.transitive a am)
  obtain ⟨sm,A,ad,ar⟩ := (gv S).mp sv
  obtain ⟨L,lc,_,ll⟩ := club_accumulation z hw wg rg (oc_self_club_l rg.isLimitOrdinal)
  obtain ⟨F,fd,fA,fL⟩ := pd.1.2.2.2 A L ad (pd.2.2.2.2 L lc)
  let φ : BinarySchema 2 := ⟨closedₛ stratumLadderRegress_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env : Env M 2 := ((⟨Fin.elim0,fun _ => f⟩ : Env M 0).push g).push f
  have sat i j : φ.denote env i j ↔ StratumLadderRegress (M := M) g f i j :=
    readₛ stratumLadderRegress_sat_l z.1 ..
  obtain ⟨k,kf,kr⟩ := zf_least_in_ordinal_l z φ env (X := F) rg.1.1 (fun i iF => by
    obtain ⟨x,xS,ix⟩ := (ar i).mp (fA i iF)
    obtain ⟨y,_,xy⟩ := ff.2.2 x xS
    obtain ⟨p,R,rest,rr,pc⟩ := ZF.cf_normal_prefix_l J gc gn (ll i (fL i iF)) ix
    obtain ⟨t,tR,yt⟩ := ((pc.range_isCofinalSubset z.1 rr).2.2 y).mp (down x y xS xy)
    obtain ⟨j,jt⟩ := (rr t).mp tR
    obtain ⟨ji,jtg⟩ := (rest.2 j t).mp jt
    exact ⟨j,gf.input_mem_of_pairMember jtg,(sat i j).mpr ⟨ji,x,y,t,ix,xy,jtg,yt⟩⟩)
  obtain ⟨j,H,jg,hd,hj⟩ := pd.2.2.2.1 F k fd (fn0_function_l (ZF.modelsKP z) kf)
    (fun i j _ ij => ((sat i j).mp (kr i j ij).2.2).1)
  obtain ⟨v,va,jv⟩ := gc.isSetFunctionFromTo.2.2 j jg
  obtainₛ T,tr := ⟪x ∈ S | ∃ y ∈ v, rd_entry0_sat_l(x,y,f)⟫
  obtain ⟨B,br⟩ := YesMetaZFC.SetTheory.Combinatorics.fe_pull_exists_l J z gf T
  have hb i (ih : M.mem i H) : M.mem i B := by
    obtain ⟨iF,ij⟩ := hj i ih
    obtain ⟨_,x,y,v',ix,xy,jv',yv⟩ := (sat i j).mp (kr i j ij).2.2
    obtain rfl := gc.isSetFunctionFromTo.1.2 j v' v jv' jv
    obtain ⟨x',xS,ix'⟩ := (ar i).mp (fA i iF)
    obtain rfl := gf.1.2 i x' x ix' ix
    exact (br i).mpr ⟨x',(tr x').mpr ⟨xS,y,yv,xy⟩,ix⟩
  refine ⟨v,va,T,tr,(gv T).mpr ⟨fun x xT => sm x ((tr x).mp xT).1,B,
    pd.1.2.2.1 H B hd hb (fun i ib => ?_),br⟩⟩
  obtain ⟨_,_,iy⟩ := (br i).mp ib
  exact gf.input_mem_of_pairMember iy

private set_predicate StratumOuterBound / stratumOuterBound_m (h S f a b) in M :=
  ⟪b ∈ a ∧ ∃ V T, rd_entry0_sat_l(a,V,h) ∧ StratumBelowRow(S,f,b,T) ∧ T ∈ V⟫

theorem canonical_limit_weak_normal {ω γ μ D U h W : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (om : M.IsOrdinal μ) (nd : StratumNormalMeasure J γ D)
    (nu : StratumNormalMeasure J μ U)
    (rows : ∀ a V, M.PairMember J a V h → StratumLadderPush J γ μ D a V)
    (wl : KetLimit (M := M) μ μ U h W) : StratumSeedWeak J μ W := by
  intro S f sw ff down
  obtain ⟨sm,B,bu,br⟩ := (wl S).mp sw
  let φ : BinarySchema 3 := ⟨closedₛ stratumOuterBound_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env : Env M 3 := (((⟨Fin.elim0,fun _ => S⟩ : Env M 0).push h).push S).push f
  have sat i j : φ.denote env i j ↔ StratumOuterBound (M := M) h S f i j :=
    readₛ stratumOuterBound_sat_l z.1 ..
  obtain ⟨q,qf,qr⟩ := zf_least_in_ordinal_l z φ env (X := B) om (fun a ab => by
    obtain ⟨V,av,sv⟩ := br a ab
    have am := nu.1.1 B bu a ab
    obtain ⟨b,ba,T,tr,tv⟩ := canonical_row_weak_bound z hw wg rg om am nd (rows a V av) sv ff down
    exact ⟨b,om.transitive a am b ba,(sat a b).mpr ⟨ba,V,T,av,tr,tv⟩⟩)
  obtain ⟨b,A,bm,au,ar⟩ := nu.2.2.2.1 B q bu (fn0_function_l (ZF.modelsKP z) qf)
    (fun a b _ ab => ((sat a b).mp (qr a b ab).2.2).1)
  obtainₛ T,tr := ⟪x ∈ S | ∃ y ∈ b, rd_entry0_sat_l(x,y,f)⟫
  refine ⟨b,T,bm,(wl T).mpr ⟨fun x xT => sm x ((tr x).mp xT).1,A,au,fun a aa => ?_⟩,
    fun x xT => ((tr x).mp xT).1,fun x y xT xy => ?_⟩
  · obtain ⟨_,ab⟩ := ar a aa
    obtain ⟨_,V,Z,av,zr,zv⟩ := (sat a b).mp (qr a b ab).2.2
    exact ⟨V,av,z.1.eq_of_same_members Z T (fun x => (zr x).trans (tr x).symm) ▸ zv⟩
  · obtain ⟨y',yb,xy'⟩ := ((tr x).mp xT).2
    exact ff.1.2 x y' y xy' xy ▸ yb

#print axioms canonical_limit_weak_normal

end Goldberg.Internal
