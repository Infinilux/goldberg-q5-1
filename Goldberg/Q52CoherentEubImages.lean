import Goldberg.Q52FixedStratumExactUpper
import Goldberg.Q52RegularStructure

/-! The set-coded family of actual weak-normal images of the fixed
cofinality slices. The image filter, but not a raw representing
function for each slice, is uniformized by uniqueness in ZF. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate EubSeed / eubSeed_m (δ F f) in M :=
  ⟪fn0_sat_l(δ,δ,f) ∧ UnboundedMod(δ,F,f) ∧
    (∀ g, fn0_sat_l(δ,δ,g) → BelowMod(F,g,f) →
      ∃ b ∈ δ, ∃ A ∈ F, ∀ x ∈ A, ∀ y, rd_entry0_sat_l(x,y,g) → y ∈ b) ∧
    ∀ g, fn0_sat_l(δ,δ,g) → UnboundedMod(δ,F,g) →
      ∃ A ∈ F, ∀ x ∈ A, ∀ y v, rd_entry0_sat_l(x,y,f) →
        rd_entry0_sat_l(x,v,g) → v ∉ y⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate CanonicalEubImage / canonicalEubImage_m[𝒞] (δ θ W) in M using I :=
  ⟪∃ S F f, (∀ a, a ∈ S ↔ a ∈ δ ∧ isCof(θ,a)) ∧ Oc_slice_d(δ,S,F) ∧
    EubSeed(δ,F,f) ∧ fi_push_sat_l(δ,f,F,W)⟫
end

private theorem slice_filter {ω δ S F : M.Domain} (hw : M.IsOmega ω)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (st : Oc_stationary_d δ S) (sf : Oc_slice_d δ S F) :
    IsFilter_d (ℳ := M) δ F ∧ Proper_d F := by
  refine ⟨⟨fun B BF => ((sf B).mp BF).1,
      (sf δ).mpr ⟨fun _ h => h,δ,oc_self_club_l reg.isLimitOrdinal,fun _ _ h => h⟩,?_,?_⟩,?_⟩
  · intro B D BF bd dd
    obtain ⟨_,C,cc,sub⟩ := (sf B).mp BF
    exact (sf D).mpr ⟨dd,C,cc,fun x xs xc => bd x (sub x xs xc)⟩
  · intro B D BF DF
    obtain ⟨bd,C,cc,subB⟩ := (sf B).mp BF
    obtain ⟨_,E,ec,subD⟩ := (sf D).mp DF
    obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wd reg cc ec
    obtainₛ X,xr := ⟪x ∈ B | x ∈ D⟫
    exact ⟨X,(sf X).mpr ⟨fun x xx => bd x ((xr x).mp xx).1,L,lc,
      fun x xs xl => (xr x).mpr ⟨subB x xs ((lr x).mp xl).1,subD x xs ((lr x).mp xl).2⟩⟩,
      fun x xx => ((xr x).mp xx).1,fun x xx => ((xr x).mp xx).2⟩
  · intro B BF
    obtain ⟨_,C,cc,sub⟩ := (sf B).mp BF
    obtain ⟨x,xs,xc⟩ := st.2 C cc
    exact ⟨x,sub x xs xc⟩

private theorem push_of_large {δ F f W A B : M.Domain}
    (ff : M.IsSetFunctionFromTo J f δ δ) (fil : IsFilter_d (ℳ := M) δ F)
    (pf : Fi_push_d J δ f F W) (af : M.mem A F) (bd : M.MemberSubset B δ)
    (value : ∀ a t, M.mem a A → M.PairMember J a t f → M.mem t B) : M.mem B W := by
  obtain ⟨T,tr⟩ := fe_pull_exists_l J z ff B
  have sub a (aa : M.mem a A) : M.mem a T := by
    obtain ⟨v,_,av⟩ := ff.2.2 a (fil.1 A af a aa)
    exact (tr a).mpr ⟨v,value a v aa av,av⟩
  exact (pf B).mpr ⟨bd,T,fil.2.2.1 A T af sub (fun a at' => ((tr a).mp at').elim
    (fun _ h => ff.input_mem_of_pairMember h.2)),tr⟩

private theorem eub_push_agree {δ F f g W V T : M.Domain}
    (fil : IsFilter_d (ℳ := M) δ F) (ff : M.IsSetFunctionFromTo J f δ δ)
    (gf : M.IsSetFunctionFromTo J g δ δ) (pf : Fi_push_d J δ f F W)
    (pg : Fi_push_d J δ g F V) (tf : M.mem T F)
    (agree : ∀ a y v, M.mem a T → M.PairMember J a y f → M.PairMember J a v g → y = v) :
    W = V := by
  apply z.1.eq_of_same_members W V
  intro S
  constructor
  · intro sw
    obtain ⟨sd,D,df,dr⟩ := (pf S).mp sw
    obtain ⟨Y,yf,yd,yt⟩ := fil.2.2.2 D T df tf
    apply push_of_large z gf fil pg yf sd
    intro a v ay av
    obtain ⟨w,ws,aw⟩ := (dr a).mp (yd a ay)
    exact agree a w v (yt a ay) aw av ▸ ws
  · intro sv
    obtain ⟨sd,D,df,dr⟩ := (pg S).mp sv
    obtain ⟨Y,yf,yd,yt⟩ := fil.2.2.2 D T df tf
    apply push_of_large z ff fil pf yf sd
    intro a v ay av
    obtain ⟨w,ws,aw⟩ := (dr a).mp (yd a ay)
    exact (agree a v w (yt a ay) av aw).symm ▸ ws

private theorem seed_image_unique {δ F f g W V : M.Domain}
    (od : M.IsOrdinal δ) (fil : IsFilter_d (ℳ := M) δ F)
    (ef : EubSeed (M := M) δ F f) (eg : EubSeed (M := M) δ F g)
    (pf : Fi_push_d J δ f F W) (pg : Fi_push_d J δ g F V) : W = V := by
  let kp := ZF.modelsKP z
  have ff := fn0_function_l kp ef.1
  have gf := fn0_function_l kp eg.1
  obtain ⟨A,af,fg⟩ := ef.2.2.2 g eg.1 eg.2.1
  obtain ⟨B,bf,gf'⟩ := eg.2.2.2 f ef.1 ef.2.1
  obtain ⟨T,tf,ta,tb⟩ := fil.2.2.2 A B af bf
  have agree a y v (at' : M.mem a T) (ay : M.PairMember J a y f) (av : M.PairMember J a v g) : y = v := by
    rcases od.compare_eq_l z.1 (ff.output_mem_of_pairMember ay) (gf.output_mem_of_pairMember av) with eq | lt | gt
    · exact eq
    · exact (gf' a (tb a at') v y av ay lt).elim
    · exact (fg a (ta a at') y v ay av gt).elim
  exact eub_push_agree z fil ff gf pf pg tf agree

/-- Weak normality for the whole (possibly nonmaximal) normalized
slice. The bound holds on a filter member, not just a positive set. -/
private theorem seed_image_weak {δ F f W : M.Domain}
    (fil : IsFilter_d (ℳ := M) δ F) (ef : EubSeed (M := M) δ F f)
    (pf : Fi_push_d J δ f F W) : SeedWeakNormal z δ W := by
  let kp := ZF.modelsKP z
  have ff := fn0_function_l kp ef.1
  intro S g sw gf reg
  obtain ⟨sd,A,af,ar⟩ := (pf S).mp sw
  obtainₛ h,hf,hr := ⟪x ∈ δ ↦ y ∈ δ | ExtendedComp(A,f,g,x,y)⟫ using J
  · intro a ad
    by_cases aa : M.mem a A
    · obtain ⟨v,vs,av⟩ := (ar a).mp aa
      obtain ⟨r,_,vr⟩ := gf.2.2 v vs
      exact ⟨r,.inl ⟨aa,v,av,vr⟩⟩
    · exact ⟨a,.inr ⟨aa,fun _ => Iff.rfl⟩⟩
  · intro a _ v r av ar'
    rcases av with ⟨aa,h,ah,hv⟩ | ⟨na,ev⟩ <;> rcases ar' with ⟨aa',k,ak,kr⟩ | ⟨na',er⟩
    · obtain rfl := ff.1.2 a h k ah ak
      exact gf.1.2 h v r hv kr
    · exact (na' aa).elim
    · exact (na aa').elim
    · exact z.1.eq_of_same_members v r (fun w => (ev w).symm.trans (er w))
  · intro a v ad p
    exact p.elim (fun t => t.2.elim (fun _ x => gf.output_mem_of_pairMember x.2))
      (fun t => (z.1.eq_of_same_members a v t.2) ▸ ad)
  have less : BelowMod (M := M) F h f := by
    refine ⟨A,af,fun a aa => ?_⟩
    obtain ⟨v,vs,av⟩ := (ar a).mp aa
    obtain ⟨r,_,vr⟩ := gf.2.2 v vs
    exact ⟨r,v,(hr a r).mpr ⟨ff.input_mem_of_pairMember av,.inl ⟨aa,v,av,vr⟩⟩,av,reg v r vs vr⟩
  obtain ⟨b,bd,B,bf,br⟩ := ef.2.2.1 h (fn0_of_function_l kp hf) less
  obtainₛ H,hH := ⟪v ∈ S | ∃ r ∈ b, rd_entry0_sat_l(v,r,g)⟫ using J
  obtain ⟨Y,yf,ya,yb⟩ := fil.2.2.2 A B af bf
  have hw' : M.mem H W := by
    apply push_of_large z ff fil pf yf (fun v vh => sd v ((hH v).mp vh).1)
    intro a v aY av
    obtain ⟨v',vs',av'⟩ := (ar a).mp (ya a aY)
    obtain rfl := ff.1.2 a v v' av av'
    obtain ⟨r,_,vr⟩ := gf.2.2 v vs'
    exact (hH v).mpr ⟨vs',r,br a (yb a aY) r ((hr a r).mpr
      ⟨ff.input_mem_of_pairMember av,.inl ⟨ya a aY,v,av,vr⟩⟩),vr⟩
  refine ⟨b,H,bd,hw',fun v vh => ((hH v).mp vh).1,fun v r vh vr => ?_⟩
  obtain ⟨_,t,tb,vt⟩ := (hH v).mp vh
  exact (gf.1.2 v t r vt vr) ▸ tb

set_predicate EubClubCut / eubClubCut_m (C a b) in M :=
  ⟪∀ x, x ∈ b ↔ ∃ c ∈ C, c ∈ a ∧ x ∈ c⟫

/-- The least EUB sees every ordinary club, even when the source is
not maximal: round down to sup(C intersect f(a)) and use leastness. -/
private theorem seed_image_clubs {δ F f W : M.Domain} (od : M.IsOrdinal δ)
    {ω : M.Domain} (wd : M.mem ω δ) (fil : IsFilter_d (ℳ := M) δ F) (ef : EubSeed (M := M) δ F f)
    (pf : Fi_push_d J δ f F W) : ∀ C, Oc_club_d δ C → M.mem C W := by
  let kp := ZF.modelsKP z
  have ff := fn0_function_l kp ef.1
  intro C cc
  obtainₛ (point) k,kf,kr := ⟪a ∈ δ ↦ b ∈ δ | EubClubCut(C,a,b)⟫ using J
  case value =>
    intro a ad
    obtainₛ S,sr := ⟪c ∈ C | c ∈ a⟫
    obtainₛ b,br := ⟪⋃S⟫
    have cut : EubClubCut (M := M) C a b := fun t => (br t).trans ⟨
      fun ⟨c,cs,tc⟩ => ⟨c,((sr c).mp cs).1,((sr c).mp cs).2,tc⟩,
      fun ⟨c,cs,ca,tc⟩ => ⟨c,(sr c).mpr ⟨cs,ca⟩,tc⟩⟩
    have ob := Structure.IsOrdinal.of_union kp br (fun c cs => (od.mem ad).mem ((sr c).mp cs).2)
    have sub : M.MemberSubset b a := fun t tb => by
      obtain ⟨c,_,ca,tc⟩ := (cut t).mp tb
      exact (od.mem ad).transitive c ca t tc
    refine ⟨b,ordinal_down_l kp ob od sub ad,cut,fun b' cut' => ?_⟩
    exact z.1.eq_of_same_members b b' (fun t => (cut t).trans (cut' t).symm)
  obtain ⟨g,gf,gr⟩ := ZF.exists_compositionFunction z J ff kf
  have gu : UnboundedMod (M := M) δ F g := by
    intro b bd
    obtain ⟨c,cc',bc⟩ := cc.2 b bd
    obtain ⟨A,af,ar⟩ := ef.2.1 c (cc.1.1 c cc')
    refine ⟨A,af,fun a aa => ?_⟩
    obtain ⟨v,av,cv⟩ := ar a aa
    obtain ⟨t,_,vt⟩ := kf.2.2 v (ff.output_mem_of_pairMember av)
    exact ⟨t,(gr a t).mpr ⟨ff.input_mem_of_pairMember av,v,av,vt⟩,
      ((((kr v t).mp vt).2) b).mpr ⟨c,cc',cv,bc⟩⟩
  obtain ⟨A,af,least⟩ := ef.2.2.2 g (fn0_of_function_l kp gf) gu
  obtain ⟨c,cC,_⟩ := cc.2 ω wd
  obtain ⟨D,df,dr⟩ := ef.2.1 c (cc.1.1 c cC)
  obtain ⟨Y,yf,ya,yd⟩ := fil.2.2.2 A D af df
  apply push_of_large z ff fil pf yf cc.1.1
  intro a v ay av
  obtain ⟨v',av',cv'⟩ := dr a (yd a ay)
  have cv : M.mem c v := (ff.1.2 a v' v av' av) ▸ cv'
  have vd := ff.output_mem_of_pairMember av
  obtain ⟨t,td,vt⟩ := kf.2.2 v vd
  have cut := ((kr v t).mp vt).2
  have notlt := least a (ya a ay) v t av ((gr a t).mpr ⟨ff.input_mem_of_pairMember av,v,av,vt⟩)
  have sub : M.MemberSubset t v := fun i it => by
    obtain ⟨u,_,uv,iu⟩ := (cut i).mp it
    exact (od.mem vd).transitive u uv i iu
  have eq : t = v := by
    rcases od.compare_eq_l z.1 td vd with e|lt|gt
    · exact e
    · exact (notlt lt).elim
    · exact (KP.mem_irrefl_d kp v (sub v gt)).elim
  subst t
  have dense (i) (iv : M.mem i v) : ∃ u, M.mem u v ∧ M.mem i u ∧ M.mem u C := by
    obtain ⟨u,uc,uv,iu⟩ := (cut i).mp iv
    exact ⟨u,uv,iu,uc⟩
  refine cc.mem_of_limit_subset_l ⟨od.mem vd,⟨c,cv⟩,?_⟩ vd dense
  intro i iv
  obtain ⟨u,uv,iu,_⟩ := dense i iv
  exact ⟨u,uv,iu⟩

/-- The fixed-stratum normalization exists simultaneously as a single
object of the original ZF model, at every sufficiently large regular δ.
No choice of a δ-long row of representing functions is made. -/
theorem eventual_coherent_fixed_stratum_images {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∃ R P G, (∀ θ, M.mem θ R ↔ M.mem θ δ ∧ M.IsRegularCardinal J θ) ∧
        M.IsSetFunctionFromTo J G R P ∧
        (∀ θ W, M.PairMember J θ W G ↔ M.mem θ R ∧ CanonicalEubImage J δ θ W) ∧
        ∀ θ W, M.PairMember J θ W G → IsFilter_d (ℳ := M) δ W ∧ Proper_d W ∧
          SeedWeakNormal z δ W ∧ ∀ C, Oc_club_d δ C → M.mem C W := by
  let kp := ZF.modelsKP z
  obtain ⟨b,ob,lb,all⟩ := eventual_fixed_stratum_exact_upper_of_rankBerkeley z hw rb
  refine ⟨b,ob,lb,fun δ reg bd => ?_⟩
  have od := reg.1.1
  have wd := od.transitive b bd ω (ob.transitive lam lb ω rb.2.1)
  obtainₛ R,readR := ⟪θ ∈ δ | Formula.satisfies_isRegularCardinal_iff(θ)⟫ using J
  obtainₛ P,pP := ⟪𝒫(δ)⟫
  obtainₛ PP,pPP := ⟪𝒫(P)⟫
  have st {θ S : M.Domain} (th : M.mem θ R)
      (rs : ∀ a, M.mem a S ↔ M.mem a δ ∧ M.IsCofinality J θ a) :
      Oc_stationary_d δ S := by
    obtain ⟨td,rt⟩ := (readR θ).mp th
    refine ⟨fun a as' => ((rs a).mp as').1,fun C cc => ?_⟩
    obtain ⟨a,ac,cf⟩ := club_meets_prescribed_cofinality_zf z reg rt td cc
    exact ⟨a,(rs a).mpr ⟨cc.1.1 a ac,cf⟩,ac⟩
  have uniq θ W V (th : M.mem θ R) (w : CanonicalEubImage J δ θ W)
      (v : CanonicalEubImage J δ θ V) : W = V := by
    obtain ⟨S,F,f,rs,sf,ef,pf⟩ := w
    obtain ⟨T,H,g,rt,sh,eg,pg⟩ := v
    have ts : T = S := z.1.eq_of_same_members T S (fun a => (rt a).trans (rs a).symm)
    subst T
    have hh : H = F := z.1.eq_of_same_members H F (fun B => (sh B).trans (sf B).symm)
    subst H
    exact seed_image_unique z od (slice_filter z hw wd reg (st th rs) sf).1 ef eg pf pg
  have row θ (th : M.mem θ R) : ∃ W, CanonicalEubImage J δ θ W ∧
      IsFilter_d (ℳ := M) δ W ∧ Proper_d W ∧ SeedWeakNormal z δ W ∧
      ∀ C, Oc_club_d δ C → M.mem C W := by
    obtainₛ S,rs := ⟪a ∈ δ | isCof(θ,a)⟫ using J
    obtain ⟨F,sf⟩ := oc_slice_exists_l z δ S
    obtain ⟨td,rt⟩ := (readR θ).mp th
    obtain ⟨f,ff,fu,ex,le⟩ := all δ reg bd θ rt td S F (st th rs)
      (fun a as' => (rs a).mp as') sf
    have ef : EubSeed (M := M) δ F f :=
      ⟨fn0_of_function_l kp ff,fu,
       fun g gf lt => by
        obtain ⟨d,A,dd,af,ar⟩ := ex g (fn0_function_l kp gf) lt
        exact ⟨d,dd,A,af,fun x xa y xy => ar x y xa xy⟩,
       fun g gf gu => by
        obtain ⟨A,af,ar⟩ := le g (fn0_function_l kp gf) gu
        exact ⟨A,af,fun x xa y v xy xv => ar x y v xa xy xv⟩⟩
    obtain ⟨fil,proper⟩ := slice_filter z hw wd reg (st th rs) sf
    obtain ⟨W,pf,wfil,wprop⟩ := fi_push_l J z ff fil proper
    exact ⟨W,⟨S,F,f,rs,sf,ef,pf⟩,wfil,wprop,seed_image_weak z fil ef pf,
      seed_image_clubs z od wd fil ef pf⟩
  obtainₛ (point) G,gf,gr := ⟪θ ∈ R ↦ W ∈ PP | CanonicalEubImage(δ,θ,W)⟫ using J
  case bound =>
    intro θ W th w
    obtain ⟨V,v,vf,_⟩ := row θ th
    exact (uniq θ V W th v w) ▸ (pPP V).mpr (fun B bv => (pP B).mpr (vf.1 B bv))
  refine ⟨R,PP,G,readR,gf,gr,fun θ W tw => ?_⟩
  obtain ⟨th,w⟩ := (gr θ W).mp tw
  obtain ⟨V,v,vinfo⟩ := row θ th
  exact (uniq θ V W th v w) ▸ vinfo

/-- A club-preserving replacement h for the canonical slice seed f
agrees with it unless its values on the difference set outrun every
single δ-valued envelope of f. This allows h to depend on the original
index, not just on f(a); no choice of local cofinal sequences occurs. -/
theorem eub_image_difference_escapes_envelopes {ω δ F f h V : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (ef : EubSeed (M := M) δ F f)
    (hf : M.IsSetFunctionFromTo J h δ δ) (ph : Fi_push_d J δ h F V)
    (hc : ∀ C, Oc_club_d δ C → M.mem C V) :
    (∃ A, M.mem A F ∧ ∀ a u v, M.mem a A → M.PairMember J a u f →
      M.PairMember J a v h → ¬ M.mem v u) ∧
    ∀ k, M.IsSetFunctionFromTo J k δ δ → ∃ A, M.mem A F ∧ ∀ a u v w,
       M.mem a A → M.PairMember J a u f → M.PairMember J a v h →
       M.mem u v → M.PairMember J u w k → M.mem w v := by
  have hu : UnboundedMod (M := M) δ F h := by
    intro b bd
    obtain ⟨T,tc,tr⟩ := oc_tail_club_l (ZF.modelsKP z) reg.isLimitOrdinal bd
    obtain ⟨_,A,af,pr⟩ := (ph T).mp (hc T tc)
    exact ⟨A,af,fun a aa => by
      obtain ⟨v,vt,av⟩ := (pr a).mp aa
      exact ⟨v,av,((tr v).mp vt).2⟩⟩
  obtain ⟨A,af,ar⟩ := ef.2.2.2 h (fn0_of_function_l (ZF.modelsKP z) hf) hu
  refine ⟨⟨A,af,fun a u v aa au av => ar a aa u v au av⟩,fun k kf => ?_⟩
  obtain ⟨C,cc,cr⟩ := oc_fn_club_l J z hw wd reg (fn0_of_function_l (ZF.modelsKP z) kf)
  obtain ⟨_,B,bf,pr⟩ := (ph C).mp (hc C cc)
  refine ⟨B,bf,fun a u v w ab _ av uv uw => ?_⟩
  obtain ⟨v',vc,av'⟩ := (pr a).mp ab
  have vc' : M.mem v C := (hf.1.2 a v' v av' av) ▸ vc
  exact ((cr v).mp vc').2.2 u w uv uw

/-- Postprocessing even by a *relation* with bounded outputs over each
original seed value cannot create a new ordinary-club trace. The map
h itself need not factor through f. -/
theorem bounded_repair_preserves_exact_image {ω δ F f h k W V : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : IsFilter_d (ℳ := M) δ F) (ef : EubSeed (M := M) δ F f)
    (hf : M.IsSetFunctionFromTo J h δ δ) (kf : M.IsSetFunctionFromTo J k δ δ)
    (pf : Fi_push_d J δ f F W) (ph : Fi_push_d J δ h F V)
    (hc : ∀ C, Oc_club_d δ C → M.mem C V)
    (bounded : ∃ T, M.mem T F ∧ ∀ a u v w, M.mem a T →
      M.PairMember J a u f → M.PairMember J a v h →
      M.PairMember J u w k → ¬ M.mem w v) : W = V := by
  obtain ⟨⟨A,af,le⟩,esc⟩ := eub_image_difference_escapes_envelopes z hw wd reg ef hf ph hc
  obtain ⟨B,bf,escape⟩ := esc k kf
  obtain ⟨T,tf,bt⟩ := bounded
  obtain ⟨D,df,da,db⟩ := fil.2.2.2 A B af bf
  obtain ⟨L,lf,ld,lt⟩ := fil.2.2.2 D T df tf
  have ff := fn0_function_l (ZF.modelsKP z) ef.1
  apply eub_push_agree z fil ff hf pf ph lf
  intro a u v aL au av
  rcases reg.1.1.compare_eq_l z.1 (ff.output_mem_of_pairMember au)
    (hf.output_mem_of_pairMember av) with eq|uv|vu
  · exact eq
  · obtain ⟨w,_,uw⟩ := kf.2.2 u (ff.output_mem_of_pairMember au)
    exact (bt a u v w (lt a aL) au av uw (escape a u v w (db a (ld a aL)) au av uv uw)).elim
  · exact (le a u v (da a (ld a aL)) au av vu).elim

#print axioms bounded_repair_preserves_exact_image
#print axioms eventual_coherent_fixed_stratum_images
#print axioms eub_image_difference_escapes_envelopes
end Goldberg.Internal
