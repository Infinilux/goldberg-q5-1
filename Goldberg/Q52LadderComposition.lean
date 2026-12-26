import Goldberg.Q52NormalKetonenStrata
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)


private theorem cofinal_composite {a b c f g h : M.Domain}
    (fc : M.IsCofinalOrdinalSequence J f a b) (gc : M.IsCofinalOrdinalSequence J g b c)
    (hf : M.IsSetFunctionFromTo J h a c)
    (val : ∀ i y, M.PairMember J i y h ↔ ∃ j, M.PairMember J i j f ∧ M.PairMember J j y g) :
    M.IsCofinalOrdinalSequence J h a c := by
  have av : M.IsOrdinalValuedSequence J h a :=
    ⟨⟨(fc.length_isLimitOrdinal z).1,hf.1,hf.2.1⟩,fun _ _ _ iy => gc.1.1.mem (hf.output_mem_of_pairMember iy)⟩
  obtainₛ R,rr := ⟪ranₛ(h)⟫ using J via hf
  obtainₛ F,fr := ⟪ranₛ(f)⟫ using J via fc.isSetFunctionFromTo
  obtainₛ G,gr := ⟪ranₛ(g)⟫ using J via gc.isSetFunctionFromTo
  refine ⟨gc.1,⟨av,fun i ia j ja ij v w iv jw => ?_⟩,⟨gc.1.1,av,R,rr,fun x => ⟨fun xc => ?_,?_⟩⟩,
    fun _ _ _ iy => hf.output_mem_of_pairMember iy⟩
  · obtain ⟨k,ik,kv⟩ := (val i v).mp iv
    obtain ⟨l,jl,lw⟩ := (val j w).mp jw
    exact gc.isIncreasing.2 k (fc.isSetFunctionFromTo.output_mem_of_pairMember ik) l
      (fc.isSetFunctionFromTo.output_mem_of_pairMember jl) (fc.isIncreasing.2 i ia j ja ij k l ik jl) v w kv lw
  · obtain ⟨v,vG,xv⟩ := ((gc.range_isCofinalSubset z.1 gr).2.2 x).mp xc
    obtain ⟨j,jv⟩ := (gr v).mp vG
    obtain ⟨k,kF,jk⟩ := ((fc.range_isCofinalSubset z.1 fr).2.2 j).mp
      (gc.isSetFunctionFromTo.input_mem_of_pairMember jv)
    obtain ⟨i,ik⟩ := (fr k).mp kF
    obtain ⟨w,wc,kw⟩ := gc.isSetFunctionFromTo.2.2 k (fc.isSetFunctionFromTo.output_mem_of_pairMember ik)
    have vw := gc.isIncreasing.2 j (gc.isSetFunctionFromTo.input_mem_of_pairMember jv)
      k (fc.isSetFunctionFromTo.output_mem_of_pairMember ik) jk v w jv kw
    exact ⟨w,(rr w).mpr ⟨i,(val i w).mpr ⟨k,ik,kw⟩⟩,(gc.1.1.mem wc).transitive v vw x xv⟩
  · rintro ⟨w,wr,xw⟩
    obtain ⟨i,iw⟩ := (rr w).mp wr
    exact gc.1.1.transitive w (hf.output_mem_of_pairMember iw) x xw

/-- Composition preserves normal ladders, including at genuine internal limit
indices. No external countable sequence/choice is used. -/
theorem normal_ladder_composite_exists {a b c f g : M.Domain}
    (fc : M.IsCofinalOrdinalSequence J f a b) (fn : M.IsContinuousOrdinalSequence J f a)
    (gc : M.IsCofinalOrdinalSequence J g b c) (gn : M.IsContinuousOrdinalSequence J g b) :
    ∃ h, M.IsCofinalOrdinalSequence J h a c ∧ M.IsContinuousOrdinalSequence J h a ∧
      ∀ i y, M.PairMember J i y h ↔ ∃ j, M.PairMember J i j f ∧ M.PairMember J j y g := by
  obtain ⟨h,hf,hr⟩ := ZF.exists_compositionFunction z J fc.isSetFunctionFromTo gc.isSetFunctionFromTo
  have val i y : M.PairMember J i y h ↔ ∃ j, M.PairMember J i j f ∧ M.PairMember J j y g :=
    (hr i y).trans ⟨And.right,fun ⟨j,ij,jy⟩ => ⟨fc.isSetFunctionFromTo.input_mem_of_pairMember ij,j,ij,jy⟩⟩
  have hc := cofinal_composite z fc gc hf val
  refine ⟨h,hc,⟨hc.isIncreasing.1,fun i ia w ⟨li,iw⟩ => ?_⟩,val⟩
  obtain ⟨j,ij,jw⟩ := (val i w).mp iw
  obtain ⟨F,_,fi,_,fci⟩ := ZF.cf_normal_prefix_l J fc fn li ij
  obtain ⟨G,_,gj,_,gcj⟩ := ZF.cf_normal_prefix_l J gc gn fci.1 jw
  obtainₛ H,hi := ⟪h ↾ i⟫ using J
  have hrw p q : M.PairMember J p q H ↔ ∃ k, M.PairMember J p k F ∧ M.PairMember J k q G := by
    constructor
    · rintro hp
      obtain ⟨pi,pq⟩ := (hi.2 p q).mp hp
      obtain ⟨k,pk,kq⟩ := (val p q).mp pq
      exact ⟨k,(fi.2 p k).mpr ⟨pi,pk⟩,(gj.2 k q).mpr ⟨fc.isIncreasing.2 p
        ((fc.length_isLimitOrdinal z).1.transitive i ia p pi) i ia pi k j pk ij,kq⟩⟩
    · rintro ⟨k,pk,kq⟩
      obtain ⟨pi,pf⟩ := (fi.2 p k).mp pk
      exact (hi.2 p q).mpr ⟨pi,(val p q).mpr ⟨k,pf,((gj.2 k q).mp kq).2⟩⟩
  have Hf' := hi.isSetFunctionFromTo hf ((fc.length_isLimitOrdinal z).1.transitive i ia)
  have Hf : M.IsSetFunctionFromTo J H i w := ⟨Hf'.1,Hf'.2.1,fun p pi => by
    obtain ⟨q,_,pq⟩ := Hf'.2.2 p pi
    obtain ⟨_,_,kq⟩ := (hrw p q).mp pq
    exact ⟨q,gcj.isSetFunctionFromTo.output_mem_of_pairMember kq,pq⟩⟩
  obtain ⟨R,rr,uni⟩ := (cofinal_composite z fci gcj Hf hrw).2.2.1.2.2
  exact ⟨H,R,hi,rr,uni⟩

/-- On a genuine limit row, pulling B first through c and then through the
canonical β-ladder gives exactly the canonical β-row at c(i). This statement
does not need either an outer ultrafilter or a global choice of ladders. -/
theorem canonical_ladder_row_pull {ω β γ μ a i t c E V W B P : M.Domain}
    (hw : M.IsOmega ω) (wb : M.mem ω β) (rb : M.IsRegularCardinal J β)
    (om : M.IsOrdinal μ) (am : M.mem a μ) (eu : Maximal_d (ℳ := M) β E)
    (ec : ∀ C, Oc_club_d β C → M.mem C E)
    (cf : M.IsCofinalOrdinalSequence J c γ a) (cn : M.IsContinuousOrdinalSequence J c γ)
    (it : M.PairMember J i t c) (iv : StratumLadderPush J β γ E i V)
    (tw : StratumLadderPush J β μ E t W) (bm : M.MemberSubset B μ)
    (pull : Combinatorics.Fe_pull_d J c B P) : M.mem P V → M.mem B W := by
  obtain ⟨d,dc,dn,pv⟩ := iv
  obtain ⟨F,_,fi,_,fc⟩ := ZF.cf_normal_prefix_l J cf cn dc.1 it
  have fn : M.IsContinuousOrdinalSequence J F i := by
    refine ⟨fc.isIncreasing.1,fun l li y ⟨ll,ly⟩ => ?_⟩
    have ig := cf.isSetFunctionFromTo.input_mem_of_pairMember it
    have lg := (cf.length_isLimitOrdinal z).1.transitive i ig l li
    obtain ⟨G,R,gr,rr,ur⟩ := cn.2 l lg y ⟨ll,((fi.2 l y).mp ly).2⟩
    refine ⟨G,R,⟨gr.1,fun k v => ?_⟩,rr,ur⟩
    refine (gr.2 k v).trans ⟨fun ⟨kl,kv⟩ => ?_,fun ⟨kl,kv⟩ => ⟨kl,((fi.2 k v).mp kv).2⟩⟩
    exact ⟨kl,(fi.2 k v).mpr ⟨dc.1.1.transitive l li k kl,kv⟩⟩
  obtain ⟨h,hc,hn,read⟩ := normal_ladder_composite_exists z dc dn fc fn
  have tm := om.transitive a am t (cf.isSetFunctionFromTo.output_mem_of_pairMember it)
  obtain ⟨Q,pq,_⟩ := fi_push_ultra_l J z (hc.isSetFunctionFromTo.mono_target_l J (om.transitive t tm)) eu
  obtain rfl := stratum_ladder_push_unique z hw wb rb (om.transitive t tm) eu.1 ec
    (show StratumLadderPush J β μ E t Q from ⟨h,hc,hn,pq⟩) tw
  intro pV
  obtain ⟨_,A,ae,pa⟩ := (pv P).mp pV
  refine (pq B).mpr ⟨bm,A,ae,fun k => (pa k).trans ?_⟩
  constructor
  · rintro ⟨j,jP,kj⟩
    obtain ⟨v,vB,jv⟩ := (pull j).mp jP
    exact ⟨v,vB,(read k v).mpr ⟨j,kj,(fi.2 j v).mpr ⟨dc.isSetFunctionFromTo.output_mem_of_pairMember kj,jv⟩⟩⟩
  · rintro ⟨v,vB,kv⟩
    obtain ⟨j,kj,jv⟩ := (read k v).mp kv
    exact ⟨j,(pull j).mpr ⟨v,vB,((fi.2 j v).mp jv).2⟩,kj⟩

section LiftSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate CanonicalStratumLift / canonicalStratumLift_m[𝒞] (γ μ D U W) in M using I :=
  ⟪∃ X K h, X ∈ U ∧ (∀ a ∈ X, isCof(γ,a)) ∧
    Formula.satisfies_isFunctionFromTo_iff(h,X,K) ∧
    (∀ a V, rd_entry0_sat_l(a,V,h) → StratumLadderPush(γ,μ,D,a,V)) ∧ KetLimit(μ,μ,U,h,W)⟫
end LiftSyntax

private theorem canonical_lift_sub {ω γ μ D U W W' : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (om : M.IsOrdinal μ) (df : IsFilter_d (ℳ := M) γ D) (dc : ∀ C, Oc_club_d γ C → M.mem C D)
    (uf : IsFilter_d (ℳ := M) μ U)
    (a : CanonicalStratumLift J γ μ D U W) (b : CanonicalStratumLift J γ μ D U W') :
    M.MemberSubset W W' := by
  obtain ⟨X,_,h,xu,_,_,rows,lim⟩ := a
  obtain ⟨Y,_,k,yu,_,kk,rows',lim'⟩ := b
  intro B bw
  obtain ⟨bm,A,au,hit⟩ := (lim B).mp bw
  obtain ⟨S,su,sa,sy⟩ := uf.2.2.2 A Y au yu
  refine (lim' B).mpr ⟨bm,S,su,fun t ts => ?_⟩
  obtain ⟨V,tv,bv⟩ := hit t (sa t ts)
  obtain ⟨T,_,tT⟩ := kk.2.2 t (sy t ts)
  obtain rfl := stratum_ladder_push_unique z hw wg rg (om.transitive t (uf.1 S su t ts)) df dc
    (rows t V tv) (rows' t T tT)
  exact ⟨V,tT,bv⟩

theorem canonical_lift_unique {ω γ μ D U W W' : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (om : M.IsOrdinal μ) (df : IsFilter_d (ℳ := M) γ D) (dc : ∀ C, Oc_club_d γ C → M.mem C D)
    (uf : IsFilter_d (ℳ := M) μ U)
    (a : CanonicalStratumLift J γ μ D U W) (b : CanonicalStratumLift J γ μ D U W') : W = W' :=
  z.1.eq_of_same_members W W' (fun T => ⟨canonical_lift_sub z hw wg rg om df dc uf a b T,
    canonical_lift_sub z hw wg rg om df dc uf b a T⟩)

/-- Existence, actual maximality, and strictness for this unique lift. -/
theorem canonical_lift_in_Ketonen_cone {ω γ μ D U X K : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ)
    (om : M.IsOrdinal μ) (du : Maximal_d (ℳ := M) γ D) (dc : ∀ C, Oc_club_d γ C → M.mem C D)
    (dw : KetWfFilter (M := M) γ D) (uu : Maximal_d (ℳ := M) μ U) (uw : KetWfFilter (M := M) μ U)
    (xu : M.mem X U) (cf : ∀ a, M.mem a X → M.IsCofinality J γ a)
    (space : ∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) :
    ∃ W, CanonicalStratumLift J γ μ D U W ∧ Maximal_d (ℳ := M) μ W ∧ M.mem W K ∧ KetLt (M := M) K W U := by
  obtain ⟨L,h,W,lr,hf,rs,lim,ww,lt⟩ := canonical_stratum_ketonen_predecessor z hw wg rg om
    (uu.1.1 X xu) cf du dc dw uw xu
  obtain rfl := z.1.eq_of_same_members L K fun Z => (lr Z).trans (space Z).symm
  exact ⟨W,⟨X,L,h,xu,cf,hf,fun a V av => (rs a V av).1,lim⟩,
    canonical_limit_maximal z uu xu hf (fun a V av => (rs a V av).2.1) lim ww,(lr W).mpr ww,lt⟩

private set_predicate LiftHit / liftHit_m (k t B) in M := ⟪∃ V, rd_entry0_sat_l(t,V,k) ∧ B ∈ V⟫

private theorem composite_lift_row_forward {ω β γ μ a D₀ D₁ E V₀ V₁ B G Y k L : M.Domain}
    (hw : M.IsOmega ω) (wb : M.mem ω β) (rb : M.IsRegularCardinal J β)
    (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ) (om : M.IsOrdinal μ) (am : M.mem a μ)
    (eu : Maximal_d (ℳ := M) β E) (ec : ∀ C, Oc_club_d β C → M.mem C E)
    (d1 : Maximal_d (ℳ := M) γ D₁) (dc : ∀ C, Oc_club_d γ C → M.mem C D₁)
    (inner : CanonicalStratumLift J β γ E D₁ D₀)
    (v0 : StratumLadderPush J γ μ D₀ a V₀) (v1 : StratumLadderPush J γ μ D₁ a V₁)
    (yr : ∀ t, M.mem t Y ↔ M.mem t μ ∧ M.IsCofinality J β t)
    (kf : M.IsSetFunctionFromTo J k Y L) (rows : ∀ t V, M.PairMember J t V k → StratumLadderPush J β μ E t V)
    (gr : ∀ t, M.mem t G ↔ M.mem t Y ∧ LiftHit (M := M) k t B)
    (bv : M.mem B V₀) : M.mem G V₁ := by
  obtain ⟨X,_,h,_,cfx,hf,hr,lim⟩ := inner
  obtain ⟨c,cf,cn,p0⟩ := v0
  have ff := cf.isSetFunctionFromTo.mono_target_l J (om.transitive a am)
  obtain ⟨V,p1,_⟩ := fi_push_ultra_l J z ff d1
  obtain rfl := stratum_ladder_push_unique z hw wg rg (om.transitive a am) d1.1 dc
    (show StratumLadderPush J γ μ D₁ a V from ⟨c,cf,cn,p1⟩) v1
  obtain ⟨bm,P,pd,pr⟩ := (p0 B).mp bv
  obtain ⟨_,A,ad,read⟩ := (lim P).mp pd
  obtain ⟨T,tr⟩ := Combinatorics.fe_pull_exists_l J z ff G
  have gm : M.MemberSubset G μ := fun t tg => ((yr t).mp ((gr t).mp tg).1).1
  refine (p1 G).mpr ⟨gm,T,d1.1.2.2.1 A T ad (fun i ia => ?_)
    (fun i it => by obtain ⟨_,_,ix⟩ := (tr i).mp it; exact ff.input_mem_of_pairMember ix),tr⟩
  obtain ⟨F,if',pv⟩ := read i ia
  obtain ⟨t,tm,it⟩ := ff.2.2 i (d1.1.1 A ad i ia)
  have ty := (yr t).mpr ⟨tm,stratum_ladder_preserves_cofinality z cf cn it (cfx i (hf.input_mem_of_pairMember if'))⟩
  obtain ⟨W,_,tw⟩ := kf.2.2 t ty
  exact (tr i).mpr ⟨t,(gr t).mpr ⟨ty,W,tw,canonical_ladder_row_pull z hw wb rb om am eu ec
    cf cn it (hr i F if') (rows t W tw) bm pr pv⟩,it⟩

/-- Canonical lifting commutes with canonical predecessor formation. It
preserves the very same smaller measure E, not just the cofinality β, and
maps the source edge to a strict edge on the single larger carrier μ. -/
theorem canonical_lift_preserves_predecessor {ω β γ μ E D₀ D₁ U W₀ W₁ K : M.Domain}
    (hw : M.IsOmega ω) (wb : M.mem ω β) (rb : M.IsRegularCardinal J β)
    (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ) (om : M.IsOrdinal μ)
    (eu : Maximal_d (ℳ := M) β E) (ec : ∀ C, Oc_club_d β C → M.mem C E) (ew : KetWfFilter (M := M) β E)
    (d1 : Maximal_d (ℳ := M) γ D₁) (dc : ∀ C, Oc_club_d γ C → M.mem C D₁)
    (uf : IsFilter_d (ℳ := M) μ U) (w0u : Maximal_d (ℳ := M) μ W₀)
    (w1u : Maximal_d (ℳ := M) μ W₁) (w1wf : KetWfFilter (M := M) μ W₁)
    (inner : CanonicalStratumLift J β γ E D₁ D₀)
    (lift0 : CanonicalStratumLift J γ μ D₀ U W₀) (lift1 : CanonicalStratumLift J γ μ D₁ U W₁)
    (space : ∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) :
    CanonicalStratumLift J β μ E W₁ W₀ ∧ KetLt (M := M) K W₀ W₁ := by
  obtain ⟨X₀,_,h₀,_,_,hf₀,r₀,l₀⟩ := lift0
  obtain ⟨X₁,_,h₁,x₁,_,hf₁,r₁,l₁⟩ := lift1
  have keepInner := inner
  obtain ⟨T,_,_,td,ct,_,_,_⟩ := inner
  obtain ⟨A,aw,afs⟩ := stratum_limit_transfers_fixed_cofinality z om d1.1 uf x₁ hf₁ r₁ td ct l₁
  obtainₛ Y,yr := ⟪t ∈ μ | isCof(β,t)⟫ using J
  have ym : M.MemberSubset Y μ := fun t ty => ((yr t).mp ty).1
  have cy t (ty : M.mem t Y) := ((yr t).mp ty).2
  have yw := w1u.1.2.2.1 A Y aw (fun t ta => (yr t).mpr ⟨w1u.1.1 A aw t ta,afs t ta⟩) ym
  obtain ⟨L,k,W,lr,kf,rs,lim,ww,desc⟩ := canonical_stratum_ketonen_predecessor z hw wb rb om
    ym cy eu ec ew w1wf yw
  obtain rfl := z.1.eq_of_same_members L K fun V => (lr V).trans (space V).symm
  have sub : M.MemberSubset W₀ W := by
    intro B bw
    obtain ⟨bm,S,su,hit⟩ := (l₀ B).mp bw
    obtainₛ G,gr := ⟪t ∈ Y | LiftHit(k,t,B)⟫
    obtain ⟨Z,zu,zs,zx⟩ := uf.2.2.2 S X₁ su x₁
    have gw : M.mem G W₁ := (l₁ G).mpr ⟨fun t tg => ym t ((gr t).mp tg).1,Z,zu,fun a az => by
      obtain ⟨V₀,aV₀,bv⟩ := hit a (zs a az)
      obtain ⟨V₁,_,aV₁⟩ := hf₁.2.2 a (zx a az)
      exact ⟨V₁,aV₁,composite_lift_row_forward z hw wb rb wg rg om (uf.1 Z zu a az) eu ec d1 dc keepInner
        (r₀ a V₀ aV₀) (r₁ a V₁ aV₁) yr kf (fun t V tv => (rs t V tv).1) gr bv⟩⟩
    exact (lim B).mpr ⟨bm,G,gw,fun t tg => ((gr t).mp tg).2⟩
  obtain rfl := z.1.eq_of_same_members W₀ W (fun B => ⟨sub B,w0u.2.2 W ww.1 ww.2.1 sub B⟩)
  exact ⟨⟨Y,L,k,yw,cy,kf,fun t V tv => (rs t V tv).1,lim⟩,desc⟩
#print axioms canonical_lift_preserves_predecessor

section EdgeSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate CanonicalMeasureEdge / canonicalMeasureEdge_m[𝒞] (ω γ D₀ D₁) in M using I :=
  ⟪∃ β E, ω ∈ β ∧ Formula.satisfies_isRegularCardinal_iff(β) ∧ StratumSeedUltra(β,E) ∧
    (∀ C, Oc_club_d(β,C) → C ∈ E) ∧ KetWfFilter(β,E) ∧ CanonicalStratumLift(β,γ,E,D₁,D₀)⟫
end EdgeSyntax

/-- Simultaneously lift an entire set-sized predecessor diagram, of any
internal height. The output maps are sets in the original ZF model. Every
edge with an actual canonical local disintegration is carried to a strict
edge on the ONE larger carrier; its rank lies literally below the actual
Ketonen rank of U. Nothing asserts that arbitrary incomparable nodes have
distinct lifts, nor that every Ketonen edge has a canonical disintegration. -/
theorem canonical_lifts_rank_whole_diagram_below_one_filter {ω γ μ U X A : M.Domain}
    (hw : M.IsOmega ω) (wg : M.mem ω γ) (rg : M.IsRegularCardinal J γ) (om : M.IsOrdinal μ)
    (uu : Maximal_d (ℳ := M) μ U) (uw : KetWfFilter (M := M) μ U) (xu : M.mem X U)
    (cf : ∀ a, M.mem a X → M.IsCofinality J γ a)
    (src : ∀ D, M.mem D A → Maximal_d (ℳ := M) γ D ∧
      (∀ C, Oc_club_d γ C → M.mem C D) ∧ KetWfFilter (M := M) γ D) :
    ∃ K R r θ F ρ, ((∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) ∧
      (∀ V T, Rd_entry_d V T R ↔ M.mem V K ∧ M.mem T K ∧ KetLt (M := M) K V T) ∧ Wr_d J K R r) ∧ M.PairMember J U θ r ∧ M.IsOrdinal θ ∧
      M.IsSetFunctionFromTo J F A K ∧ M.IsSetFunctionFromTo J ρ A θ ∧
      (∀ D W, M.PairMember J D W F ↔ M.mem D A ∧ CanonicalStratumLift J γ μ D U W) ∧
      (∀ D W, M.PairMember J D W F → KetLt (M := M) K W U) ∧
      (∀ D a, M.PairMember J D a ρ ↔ ∃ W, M.PairMember J D W F ∧ M.PairMember J W a r) ∧
      ∀ D₀ D₁ W₀ W₁ s t, M.PairMember J D₀ W₀ F → M.PairMember J D₁ W₁ F →
        M.PairMember J D₀ s ρ → M.PairMember J D₁ t ρ → CanonicalMeasureEdge J ω γ D₀ D₁ →
        CanonicalMeasureEdge J ω μ W₀ W₁ ∧ KetLt (M := M) K W₀ W₁ ∧ M.mem s t := by
  obtain ⟨K,R,η,r,kr,rr,_,oη,rf,_,wr⟩ := ketonen_rank_graph z om
  have Uin := (kr U).mpr uw
  obtain ⟨θ,te,uθ⟩ := rf.2.2 U Uin
  have build D (da : M.mem D A) := canonical_lift_in_Ketonen_cone z hw wg rg om
    (src D da).1 (src D da).2.1 (src D da).2.2 uu uw xu cf kr
  obtainₛ (point) F,ff,fr := ⟪D ∈ A ↦ W ∈ K | CanonicalStratumLift(γ,μ,D,U,W)⟫ using J
  case unique =>
    intro D da W T lw lt
    exact canonical_lift_unique z hw wg rg om (src D da).1.1 (src D da).2.1 uu.1 lw lt
  case bound =>
    intro D W da lw
    obtain ⟨T,lt,_,tk,_⟩ := build D da
    exact canonical_lift_unique z hw wg rg om (src D da).1.1 (src D da).2.1 uu.1 lt lw ▸ tk
  have wprops D W (dw : M.PairMember J D W F) : Maximal_d (ℳ := M) μ W ∧ KetLt (M := M) K W U := by
    obtain ⟨da,lw⟩ := (fr D W).mp dw
    obtain ⟨T,lt,tu,_,down⟩ := build D da
    obtain rfl := canonical_lift_unique z hw wg rg om (src D da).1.1 (src D da).2.1 uu.1 lt lw
    exact ⟨tu,down⟩
  obtain ⟨ρ,pf,pr⟩ := ZF.exists_compositionFunction z J ff rf
  have rankread D a : M.PairMember J D a ρ ↔ ∃ W, M.PairMember J D W F ∧ M.PairMember J W a r :=
    (pr D a).trans ⟨And.right,fun ⟨W,dw,wa⟩ => ⟨ff.input_mem_of_pairMember dw,W,dw,wa⟩⟩
  have rt : M.IsSetFunctionFromTo J ρ A θ := ⟨pf.1,pf.2.1,fun D da => by
    obtain ⟨s,_,ds⟩ := pf.2.2 D da
    obtain ⟨W,dw,ws⟩ := (rankread D s).mp ds
    have wk := ff.output_mem_of_pairMember dw
    exact ⟨s,tagged_rank_strict z wr wk ((rr W U).mpr ⟨wk,Uin,(wprops D W dw).2⟩) ws uθ,ds⟩⟩
  refine ⟨K,R,r,θ,F,ρ,⟨kr,rr,wr⟩,uθ,oη.mem te,ff,rt,fr,fun D W dw => (wprops D W dw).2,
    rankread,fun D₀ D₁ W₀ W₁ s t d₀w d₁w d₀s d₁t e => ?_⟩
  obtain ⟨β,E,wb,rb,eu,ec,ew,inner⟩ := e
  obtain ⟨_,h₀⟩ := (fr D₀ W₀).mp d₀w
  obtain ⟨a₁,h₁⟩ := (fr D₁ W₁).mp d₁w
  have wk₀ := ff.output_mem_of_pairMember d₀w
  have wk₁ := ff.output_mem_of_pairMember d₁w
  obtain ⟨cw,lt⟩ := canonical_lift_preserves_predecessor z hw wb rb wg rg om eu ec ew
    (src D₁ a₁).1 (src D₁ a₁).2.1 uu.1 (wprops D₀ W₀ d₀w).1 (wprops D₁ W₁ d₁w).1
    ((kr W₁).mp wk₁) inner h₀ h₁ kr
  obtain ⟨V,dV,vs⟩ := (rankread D₀ s).mp d₀s
  obtain ⟨T,dT,tt⟩ := (rankread D₁ t).mp d₁t
  obtain rfl := ff.1.2 D₀ V W₀ dV d₀w
  obtain rfl := ff.1.2 D₁ T W₁ dT d₁w
  exact ⟨⟨β,E,wb,rb,eu,ec,ew,cw⟩,lt,tagged_rank_strict z wr wk₀ ((rr V T).mpr ⟨wk₀,wk₁,lt⟩) vs tt⟩
#print axioms canonical_lifts_rank_whole_diagram_below_one_filter

end Goldberg.Internal
