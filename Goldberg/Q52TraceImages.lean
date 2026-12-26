import Goldberg.Q52NormalCone
import Goldberg.Q52ThinAtomicity
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)


/-- Trace at a possibly singular ordinal: no ambient subset assumption on Y. -/
set_predicate LadderTrace / ladderTrace_m (Y a) in M :=
  ⟪∀ C, Oc_club_d(a,C) → ∃ y ∈ C, y ∈ Y⟫

/-- Pull back a reflecting homogeneous set to exactly the same cofinality
stratum on the regular index, not merely the union of its small strata. -/
theorem reflecting_ladder_pullback_stationary {ω γ a c Y τ : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (fc : M.IsCofinalOrdinalSequence J c γ a) (fn : M.IsContinuousOrdinalSequence J c γ)
    (ys : ∀ y, M.mem y Y → M.IsCofinality J τ y) (hit : LadderTrace (M := M) Y a) :
    ∃ T, Oc_stationary_d γ T ∧ ∀ i, M.mem i T → M.IsCofinality J τ i ∧
      ∃ y, M.mem y Y ∧ M.PairMember J i y c := by
  obtainₛ T,tr := ⟪i ∈ γ | isCof(τ,i) ∧ ∃ y ∈ Y, rd_entry0_sat_l(i,y,c)⟫ using J
  refine ⟨T,⟨fun i it => ((tr i).mp it).1,fun C cc => ?_⟩,fun i it => ((tr i).mp it).2⟩
  obtain ⟨I,ic,iC,il⟩ := club_accumulation z hw wg rg cc
  obtain ⟨p,pc,pn,ps⟩ := ZF.cf_normal_cofinal_l J z rg ic.1.1 ic.2
  obtainₛ R,rr := ⟪ranₛ(p)⟫ via pc.isSetFunctionFromTo
  have ri := oc_normal_range_subset_l J z pc pn rr ic.1 ps
  obtain ⟨d,dc,dn,dr⟩ := normal_ladder_composite_exists z pc pn fc fn
  obtainₛ B,br := ⟪ranₛ(d)⟫ via dc.isSetFunctionFromTo
  obtain ⟨y,yb,yY⟩ := hit B (oc_normal_range_club_l J z dc dn br)
  obtain ⟨j,jy⟩ := (br y).mp yb
  obtain ⟨i,ji,iy⟩ := (dr j y).mp jy
  have ii := ri i ((rr i).mpr ⟨j,ji⟩)
  obtain ⟨ν,cf⟩ := ZF.cofinality_exists_l J z (il i ii)
  obtain rfl := (stratum_ladder_preserves_cofinality z fc fn iy cf).eq (ys y yY)
  exact ⟨i,(tr i).mpr ⟨ic.1.1 i ii,cf,y,yY,iy⟩,iC i ii⟩

private theorem single_ladder_row_trace {ω γ μ a D V Y : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (am : M.MemberSubset a μ) (ac : M.IsCofinality J γ a) (du : Maximal_d (ℳ := M) γ D)
    (dclubs : ∀ C, Oc_club_d γ C → M.mem C D) (row : StratumLadderPush J γ μ D a V)
    (yv : M.mem Y V) : LadderTrace (M := M) Y a := by
  intro C cc
  obtain ⟨p,pc,pn,choose⟩ := ZF.cf_normal_cofinal_l J z ac cc.1.1 cc.2
  obtainₛ R,rr := ⟪ranₛ(p)⟫ via pc.isSetFunctionFromTo
  have sub := oc_normal_range_subset_l J z pc pn rr cc.1 choose
  have ff := pc.isSetFunctionFromTo.mono_target_l J am
  obtain ⟨T,push,_⟩ := fi_push_ultra_l J z ff du
  obtain rfl := stratum_ladder_push_unique z hw wg rg am du.1 dclubs row (show StratumLadderPush J γ μ D a T from ⟨p,pc,pn,push⟩)
  obtain ⟨_,P,pD,read⟩:= (push Y).mp yv
  obtain ⟨i,ip⟩ := du.2.1 P pD
  obtain ⟨y,yY,iy⟩ := (read i).mp ip
  exact ⟨y,sub y ((rr y).mpr ⟨i,iy⟩),yY⟩

/-- Forward direction: every positive lifted set reflects on an actual
U-large set. No normality of D, trace completeness, or choice of rows. -/
theorem canonical_lift_reflects_positive_sets {ω γ μ D U W Y : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ) (om : M.IsOrdinal μ)
    (du : Maximal_d (ℳ := M) γ D) (dc : ∀ C, Oc_club_d γ C → M.mem C D)
    (uf : IsFilter_d (ℳ := M) μ U) (lift : CanonicalStratumLift J γ μ D U W)
    (yW : M.mem Y W) :
    ∃ S, M.mem S U ∧ ∀ a, M.mem a S → LadderTrace (M := M) Y a := by
  obtain ⟨X,_,h,xU,cf,hh,rows,lim⟩ := lift
  obtain ⟨_,A,aU,hit⟩ := (lim Y).mp yW
  refine ⟨A,aU,fun a aa => ?_⟩
  obtain ⟨V,av,yv⟩ := hit a aa
  have ax := hh.input_mem_of_pairMember av
  exact single_ladder_row_trace z hw wg rg (om.transitive a (uf.1 X xU a ax)) (cf a ax) du dc (rows a V av) yv

section TraceSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate ReflectedSourceCode / reflectedSourceCode_m[𝒞] (γ μ τ L r i a Y) in M using I :=
  ⟪∃ D ∈ L, SliceStratumIndex(γ,L,r,D,τ,i) ∧
    (∃ Z, StratumAtomPiece(τ,γ,Z) ∧ Oc_slice_d(γ,Z,D)) ∧
    ∃ V, StratumLadderPush(γ,μ,D,a,V) ∧ Y ∈ V⟫
end TraceSyntax

private theorem reflecting_source_code_exists {ω lam τ γ μ a Y L r : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (wg : M.mem ω γ)
    (rg : M.IsRegularCardinal J γ) (tg : M.mem τ γ) (rt : M.IsRegularCardinal J τ)
    (om : M.IsOrdinal μ) (am : M.mem a μ) (ac : M.IsCofinality J γ a)
    (ym : M.MemberSubset Y μ) (yc : ∀ y, M.mem y Y → M.IsCofinality J τ y)
    (hit : LadderTrace (M := M) Y a) (ord : M.IsSetCodedWellOrder J r L)
    (atom : ∀ T, Oc_stationary_d γ T → ∃ Z, M.MemberSubset Z T ∧ Oc_stationary_d γ Z ∧
      ∀ B, M.MemberSubset B γ → ¬ Oc_splits_d γ Z B)
    (ll : ∀ D, M.mem D L ↔ ∃ Z, LimitStationaryAtom γ Z ∧ Oc_slice_d γ Z D)
    (info : ∀ D, M.mem D L → KetWfFilter (M := M) γ D ∧ Maximal_d (ℳ := M) γ D ∧
      ∀ C, Oc_club_d γ C → M.mem C D) :
    ∃ i, M.mem i lam ∧ ReflectedSourceCode J γ μ τ L r i a Y := by
  obtain ⟨_,co⟩ := ac.hasCofinalSequence
  obtain ⟨c,fc,fn,_⟩ := ZF.cf_normal_cofinal_l J z ac (fun i (ia : M.mem i a) => ia) co.1.2.2
  obtain ⟨T,st,read⟩ := reflecting_ladder_pullback_stationary z hw wg rg fc fn yc hit
  obtain ⟨Z,zt,zs,az⟩ := atom T st
  have zcf i (iz : M.mem i Z) := (read i (zt i iz)).1
  obtain ⟨D,sl⟩ := oc_slice_exists_l z γ Z
  have dl : M.mem D L := (ll D).mpr ⟨Z,⟨zs,fun i iz =>
    (zcf i iz).hasCofinalSequence.choose_spec.1,az⟩,sl⟩
  obtain ⟨_,du,_⟩ := info D dl
  obtainₛ X,xr := ⟪i ∈ γ | isCof(τ,i)⟫ using J
  have xd := (sl X).mpr ⟨fun i ix => ((xr i).mp ix).1,γ,oc_self_club_l rg.isLimitOrdinal,
    fun i iz _ => (xr i).mpr ⟨zs.1 i iz,zcf i iz⟩⟩
  obtain ⟨i,il,code⟩ := slice_stratum_index_exists_small z hw rb wg rg ord dl tg rt xr xd
    (fun D a => (info D a).2.1) (fun D a => (info D a).2.2)
  have ff := fc.isSetFunctionFromTo.mono_target_l J (om.transitive a am)
  obtain ⟨V,pv,_⟩ := fi_push_ultra_l J z ff du
  obtain ⟨P,pr⟩ := YesMetaZFC.SetTheory.Combinatorics.fe_pull_exists_l J z ff Y
  have pp : M.mem P D := (sl P).mpr ⟨fun i ip => by
    obtain ⟨y,_,iy⟩ := (pr i).mp ip; exact ff.input_mem_of_pairMember iy,
    γ,oc_self_club_l rg.isLimitOrdinal,fun i iz _ => (pr i).mpr (read i (zt i iz)).2⟩
  exact ⟨i,il,D,dl,code,⟨Z,⟨zs,zcf,az⟩,sl⟩,V,⟨c,fc,fn,pv⟩,(pv Y).mpr ⟨ym,P,pp,pr⟩⟩

/-- On all sufficiently high regular source carriers, a fixed thin target
atom is in the image of the ladder lift iff its trace is positive in the
upper measure. The source is a real stationary atom with the SAME
cofinality; its slice is well-founded and maximal. Normality of that source
is neither needed nor concluded. The upper measure only needs completion
past λ, well-foundedness, and containment of ordinary clubs and Eγ.
There is no assumption asserting that every target atom reflects. -/
theorem rankBerkeley_trace_iff_image_of_source_atom {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧ ∀ γ μ k τ X U Y W,
      M.IsRegularCardinal J γ → M.mem b γ → M.IsRegularCardinal J μ → M.mem γ μ →
      M.IsRegularCardinal J τ → M.mem τ γ → M.mem lam k → OrdComplete z k U →
      Maximal_d (ℳ := M) μ U → (∀ C, Oc_club_d μ C → M.mem C U) → KetWfFilter (M := M) μ U →
      M.mem X U → (∀ a, M.mem a X → M.IsCofinality J γ a) → StratumAtomPiece J τ μ Y → Oc_slice_d μ Y W →
      ((∃ S, M.mem S U ∧ ∀ a, M.mem a S → LadderTrace (M := M) Y a) ↔
        ∃ D Z, StratumAtomPiece J τ γ Z ∧ Oc_slice_d γ Z D ∧ KetWfFilter (M := M) γ D ∧
          Maximal_d (ℳ := M) γ D ∧ (∀ C, Oc_club_d γ C → M.mem C D) ∧ CanonicalStratumLift J γ μ D U W) := by
  obtain ⟨b₀,o₀,l₀,atomic⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtain ⟨b₁,o₁,_,all⟩ := ordinary_atom_slices_wellordered_of_rankBerkeley z hw rb
  obtainₛ B,br := ⟪{b₁,b₁}⟫
  obtain ⟨b,ob,h₀,up⟩ := ordinal_member_bound z o₀ B
  have h₁ := up b₁ ((br b₁).mpr (.inl rfl)) o₁
  refine ⟨b,ob,ob.transitive b₀ h₀ lam l₀,?_⟩
  intro γ μ k τ X U Y W rg bg rm gm rt tg lk uc uu uclub uw xu cf ay sly
  have wg := rg.1.1.transitive b₀ (rg.1.1.transitive b bg b₀ h₀) ω (o₀.transitive lam l₀ ω rb.2.1)
  have wm := rm.1.1.transitive γ gm ω wg
  have atom := atomic γ rg (rg.1.1.transitive b bg b₀ h₀)
  obtain ⟨L,r,ord,ll,info⟩ := all γ rg (rg.1.1.transitive b bg b₁ h₁)
  constructor
  · rintro ⟨S,su,hit⟩
    obtain ⟨P,pU,pX,pS⟩ := uu.1.2.2.2 X S xu su
    obtainₛ pow,hp := ⟪𝒫(μ)⟫
    obtainₛ (point) f,ff,fr := ⟪i ∈ lam ↦ A ∈ pow | ∀ a, a ∈ A ↔ a ∈ P ∧ ReflectedSourceCode(γ,μ,τ,L,r,i,a,Y)⟫ using J
    case value =>
      intro i _
      obtainₛ A,ar := ⟪a ∈ P | ReflectedSourceCode(γ,μ,τ,L,r,i,a,Y)⟫ using J
      exact ⟨A,(hp A).mpr (fun a aa => uu.1.1 P pU a ((ar a).mp aa).1),ar,
        fun T tr => z.1.eq_of_same_members A T (fun a => (ar a).trans (tr a).symm)⟩
    obtain ⟨i,H,il,ih,hu⟩ := complete_ultra_selects_actual_cover z uu uc lk hp ff pU (fun a ap => by
      obtain ⟨i,il,code⟩ := reflecting_source_code_exists z hw rb wg rg tg rt rm.1.1
        (uu.1.1 P pU a ap) (cf a (pX a ap)) ay.1.1 ay.2.1 (hit a (pS a ap)) ord atom ll info
      obtain ⟨H,_,ih⟩ := ff.2.2 i il
      exact ⟨i,H,il,ih,(((fr i H).mp ih).2 a).mpr ⟨ap,code⟩⟩)
    have hr a (ah : M.mem a H) := ((((fr i H).mp ih).2 a).mp ah).2
    obtain ⟨a₀,ah₀⟩ := uu.2.1 H hu
    obtain ⟨D,dl,ci,⟨Z,az,sl⟩,_⟩ := hr a₀ ah₀
    obtain ⟨dw,du,dc⟩ := info D dl
    obtain ⟨K,h,W',kr,hk,rows,lim,ww,_⟩ := canonical_stratum_ketonen_predecessor z hw wg rg rm.1.1
      (uu.1.1 X xu) cf du dc dw uw xu
    have wu := canonical_limit_maximal z uu xu hk (fun a V av => (rows a V av).2.1) lim ww
    have wclub := canonical_limit_contains_clubs z hw wg rg wm rm du dc uu.1 uclub
      xu cf hk (fun a V av => (rows a V av).1) lim
    have yw : M.mem Y W' := (lim Y).mpr ⟨ay.1.1,H,hu,fun a aH => by
      obtain ⟨D',d'l,ci',_,V,vr,yv⟩ := hr a aH
      obtain rfl := (slice_stratum_index_same_fiber z ord dl d'l ci ci').mpr rfl
      have ap := ((((fr i H).mp ih).2 a).mp aH).1
      obtain ⟨T,_,atT⟩ := hk.2.2 a (pX a ap)
      have eq := stratum_ladder_push_unique z hw wg rg (rm.1.1.transitive a (uu.1.1 P pU a ap)) du.1 dc vr (rows a T atT).1
      exact ⟨T,atT,eq ▸ yv⟩⟩
    have sl' := ordinary_club_extension_equals_atom wu.1 wu.2.1 wclub yw ay.2.2
    obtain rfl := z.1.eq_of_same_members W' W (fun A => (sl' A).trans (sly A).symm)
    exact ⟨D,Z,az,sl,dw,du,dc,X,K,h,xu,cf,hk,fun a V av => (rows a V av).1,lim⟩
  · rintro ⟨D,_,_,_,_,du,dc,lift⟩
    exact canonical_lift_reflects_positive_sets z hw wg rg rm.1.1 du dc uu.1 lift
      ((sly Y).mpr ⟨ay.1.1,μ,oc_self_club_l rm.isLimitOrdinal,fun _ ya _ => ya⟩)

#print axioms rankBerkeley_trace_iff_image_of_source_atom

end Goldberg.Internal
