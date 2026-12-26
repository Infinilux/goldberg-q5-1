import Goldberg.Q52StratumEndpoint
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

end Goldberg.Internal
