import Goldberg.Q52RankFamilyIntersection
import Goldberg.Q52MeasureSelection

/-! Choice-free exact upper bounds for ordinal constants along an actual
small disjoint cover by fully well-founded high-complete ultrafilters.
This does not assert the PCF cofinality conclusion. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- A degree strictly exceeding the ASC, rather than the entire
ordinal carrier, is sufficient for the rank-indexed intersections. -/
theorem high_degree_filter_intersection_of_asc_rank_onto
    {ω η μ κ A F S : M.Domain} (hw : M.IsOmega ω)
    (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (om : M.IsOrdinal μ) (ok : M.IsOrdinal κ) (em : M.mem η κ)
    (rankA : V_d J η A) (fil : IsFilter_d (ℳ := M) μ F)
    (complete : OrdComplete z κ F)
    (sub : M.MemberSubset S F) (onto : ModelOnto z A S) :
    ∃ L, M.mem L F ∧ ∀ T, M.mem T S → M.MemberSubset L T := by
  let kp := ZF.modelsKP z
  have lim := asc_threshold_is_limit z oe wη asc
  have wμ := ok.transitive η em ω wη
  have eμ := ok.transitive η em
  obtain ⟨g,gf,gonto⟩ := onto
  have actual (β : M.Domain) (bη : M.mem β η) :
      ∃ B, M.mem B F ∧ RankLayerIntersection J μ S g β B := by
    obtain ⟨V,rankV⟩ := ZF.v_exists_l J z (oe.mem bη)
    have vsub := ZF.v_mono_l J z rankV rankA (oe.transitive β bη)
    obtainₛ T,tr := ⟪C ∈ S | ∃ a ∈ V, rd_entry0_sat_l(a,C,g)⟫ using J
    have tF : M.MemberSubset T F := fun C CT => sub C ((tr C).mp CT).1
    obtainₛ f,ff,fr := ⟪a ∈ V ↦ C ∈ T | rd_entry0_sat_l(a,C,g)⟫ using J
    · intro a aV
      obtain ⟨C,_,ac⟩ := gf.2.2 a (vsub a aV)
      exact ⟨C,ac⟩
    · intro a _ C D ac ad
      exact gf.1.2 a C D ac ad
    · intro a C aV ac
      exact (tr C).mpr ⟨gf.output_mem_of_pairMember ac,a,aV,ac⟩
    have fOnto : M.IsSetSurjectiveOnto J f V T := by
      intro C CT
      obtain ⟨_,a,aV,ac⟩ := (tr C).mp CT
      exact ⟨a,aV,(fr a C).mpr ⟨aV,ac⟩⟩
    obtainₛ P,pP := ⟪𝒫(T)⟫
    obtainₛ σ,ss := ⟪succₛ(β)⟫
    have os := KP.successor_isOrdinal kp (oe.mem bη) ss
    obtain ⟨γ,γη,bγ⟩ := lim.2.2 β bη
    have sη := ordinal_down_l kp os oe (fun x xs => ((ss x).mp xs).elim
      ((oe.mem γη).transitive β bγ x) (fun q => z.1.eq_of_same_members x β q ▸ bγ)) γη
    obtain ⟨R,rankR⟩ := ZF.v_exists_l J z os
    have powR := ZF.v_successor_l J z rankV rankR ss
    have small : ¬ M.CardinalLessOrEqual J κ P := by
      rintro ⟨j,ji⟩
      obtain ⟨k,ki⟩ := power_preimage_injection_of_onto z ff fOnto pP powR
      exact no_large_injection_into_rank_below_asc z hw oe asc sη rankR eμ wμ
        (ZF.exists_compositionInjection z J ji ki)
    obtain ⟨L,LF,under⟩ := ordinal_filter_small_family_intersection z om ok fil complete tF pP small
    obtainₛ B,br := ⟪x ∈ μ | ∀ a ∈ V, ∀ C ∈ S, rd_entry0_sat_l(a,C,g) → x ∈ C⟫ using J
    have bF : M.mem B F := fil.2.2.1 L B LF (fun x xl => (br x).mpr
      ⟨fil.1 L LF x xl,fun a aV C CS ac =>
        under C ((tr C).mpr ⟨CS,a,aV,ac⟩) x xl⟩) (fun x xb => ((br x).mp xb).1)
    exact ⟨B,bF,V,rankV,br⟩
  have unique {β L B : M.Domain}
      (h : RankLayerIntersection J μ S g β L)
      (h' : RankLayerIntersection J μ S g β B) : L = B := by
    obtain ⟨V,rV,lr⟩ := h
    obtain ⟨W,rW,br⟩ := h'
    obtain rfl := ZF.v_unique_l J z rV rW
    exact z.1.eq_of_same_members L B (fun x => (lr x).trans (br x).symm)
  obtainₛ (point) f,ff,fr := ⟪β ∈ η ↦ B ∈ F | RankLayerIntersection(μ,S,g,β,B)⟫ using J
  case bound =>
    intro β B bη h
    obtain ⟨L,LF,h'⟩ := actual β bη
    exact (unique h h').symm ▸ LF
  obtain ⟨L,LF,under⟩ := complete η f em ff
  refine ⟨L,LF,fun T TS x xL => ?_⟩
  obtain ⟨a,aA,aT⟩ := gonto T TS
  obtain ⟨β,V,bη,rV,aV⟩ := (ZF.v_limit_mem_l J z rankA lim.2.2 a).mp aA
  obtain ⟨B,_,bB⟩ := ff.2.2 β bη
  obtain ⟨W,rW,br⟩ := ((fr β B).mp bB).2
  obtain rfl := ZF.v_unique_l J z rV rW
  exact ((br x).mp (under β B bη bB x xL)).2 a aV T TS aT


#print axioms high_degree_filter_intersection_of_asc_rank_onto

set_predicate ExactSeedOption / exactSeedOption_m (μ U f) in M :=
  ⟪fn0_sat_l(μ,μ,f) ∧ UnboundedMod(μ,U,f) ∧
    ∀ g, fn0_sat_l(μ,μ,g) → BelowMod(U,g,f) → ¬ UnboundedMod(μ,U,g)⟫

theorem exact_seed_exists_of_wf
    {μ U : M.Domain} (_om : M.IsOrdinal μ)
    (wf : ReducedWellFoundedOn z μ μ U)
    (hasUnbounded : ∃ f, M.IsSetFunctionFromTo J f μ μ ∧ UnboundedMod μ U f) :
    ∃ f, ExactSeedOption (M := M) μ U f := by
  let kp := ZF.modelsKP z
  obtain ⟨F,fp⟩ := ZF.exists_functionSpace z J μ μ
  obtainₛ S,sr := ⟪f ∈ F | UnboundedMod(μ,U,f)⟫
  obtain ⟨g,gf,gu⟩ := hasUnbounded
  obtain ⟨f,fS,min⟩ := wf S (fun f fs => (fp f).mp ((sr f).mp fs).1)
    ⟨g,(sr g).mpr ⟨(fp g).mpr gf,gu⟩⟩
  refine ⟨f,fn0_of_function_l kp ((fp f).mp ((sr f).mp fS).1),((sr f).mp fS).2,?_⟩
  intro h hf lt hu
  exact min h ((sr h).mpr ⟨(fp h).mpr (fn0_function_l kp hf),hu⟩) lt

set_predicate ExactCoverOptions / exactCoverOptions_m (μ e P i T) in M :=
  ⟪∃ U, rd_entry0_sat_l(i,U,e) ∧
    ∀ f, f ∈ T ↔ f ∈ P ∧ ExactSeedOption(μ,U,f)⟫

set_predicate ExactCoverValue / exactCoverValue_m (μ h W a y) in M :=
  ⟪∃ U A f, rd_entry0_sat_l(U,A,h) ∧ a ∈ A ∧ f ∈ W ∧
    ExactSeedOption(μ,U,f) ∧ rd_entry0_sat_l(a,y,f)⟫

set_predicate ExactCoverMinimum / exactCoverMinimum_m (μ h W d a y) in M :=
  ⟪(ExactCoverValue(μ,h,W,a,y) ∧ ∀ v ∈ y, ¬ ExactCoverValue(μ,h,W,a,v)) ∨
    (y = d ∧ ∀ v ∈ μ, ¬ ExactCoverValue(μ,h,W,a,v))⟫

set_predicate CoverTailSet / coverTailSet_m (μ f b B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ μ ∧ ∃ y, rd_entry0_sat_l(x,y,f) ∧ b ∈ y⟫

/-- All atoms receive minimal unbounded representatives of the *same*
actual function, using a small ordinal enumeration and a single ASC
representative pool. A completeness degree κ strictly above η suffices. -/
theorem exact_seed_amalgamation
    {ω η μ κ τ L e P h : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η) (om : M.IsOrdinal μ) (wm : M.mem ω μ)
    (ok : M.IsOrdinal κ) (ek : M.mem η κ) (te : M.mem τ η)
    (ee : M.IsSetFunctionFromTo J e τ L) (onto : M.IsSetSurjectiveOnto J e τ L)
    (nonempty : ∃ U, M.mem U L)
    (all : ∀ U, M.mem U L → Maximal_d (ℳ := M) μ U ∧ OrdComplete z κ U ∧
      ReducedWellFoundedOn z μ μ U ∧
      ∃ f, M.IsSetFunctionFromTo J f μ μ ∧ UnboundedMod μ U f)
    (hh : M.IsSetFunctionFromTo J h L P)
    (large : ∀ U A, M.PairMember J U A h → M.mem A U)
    (disj : ∀ U U' A A' x, M.PairMember J U A h → M.PairMember J U' A' h →
      M.mem x A → M.mem x A' → U = U') :
    ∃ f, M.IsSetFunctionFromTo J f μ μ ∧
      ∀ U, M.mem U L → UnboundedMod μ U f ∧
        ∀ g, M.IsSetFunctionFromTo J g μ μ → BelowMod U g f → ¬ UnboundedMod μ U g := by
  let kp := ZF.modelsKP z
  obtain ⟨F,fp⟩ := ZF.exists_functionSpace z J μ μ
  obtainₛ H,hp := ⟪𝒫(F)⟫
  obtainₛ t,tf,tr := ⟪i ∈ τ ↦ T ∈ H | ExactCoverOptions(μ,e,F,i,T)⟫ using J
  case total =>
    intro i it
    obtain ⟨U,_,iU⟩ := ee.2.2 i it
    obtainₛ T,hT := ⟪f ∈ F | ExactSeedOption(μ,U,f)⟫
    exact ⟨T,U,iU,hT⟩
  case unique =>
    intro i _ A B ha hb
    obtain ⟨U,iU,ar⟩ := ha
    obtain ⟨V,iV,br⟩ := hb
    obtain rfl := ee.1.2 i U V iU iV
    exact z.1.eq_of_same_members A B (fun x => (ar x).trans (br x).symm)
  case bound =>
    intro i T _ ht
    obtain ⟨_,_,r⟩ := ht
    exact (hp T).mpr (fun f fT => ((r f).mp fT).1)
  have rows i T (it : M.PairMember J i T t) : ∃ f, M.mem f T := by
    obtain ⟨U,iU,rt⟩ := ((tr i T).mp it).2
    have hU := all U (ee.output_mem_of_pairMember iU)
    obtain ⟨f,good⟩ := exact_seed_exists_of_wf z om hU.2.2.1 hU.2.2.2
    exact ⟨f,(rt f).mpr ⟨(fp f).mpr (fn0_function_l kp good.1),good⟩⟩
  obtain ⟨V,rankV⟩ := ZF.v_exists_l J z oe
  obtainₛ PV,pv := ⟪𝒫(V)⟫
  obtain ⟨W,_,covers,yes⟩ := wellordered_collection_bound_of_asc z hw
    (asc_threshold_is_limit z oe wη asc) wη asc rankV te pv H t tf rows
  obtain ⟨U₀,U₀L⟩ := nonempty
  obtain ⟨i₀,i₀t,i₀U⟩ := onto U₀ U₀L
  obtain ⟨T₀,_,i₀T⟩ := tf.2.2 i₀ i₀t
  obtain ⟨f₀,f₀W,_⟩ := covers i₀ T₀ i₀T
  have ontoW := yes.resolve_left (fun h => h f₀ f₀W)
  have hit U (UL : M.mem U L) : ∃ f, M.mem f W ∧ ExactSeedOption (M := M) μ U f := by
    obtain ⟨i,it,iU⟩ := onto U UL
    obtain ⟨T,_,iT⟩ := tf.2.2 i it
    obtain ⟨f,fW,fT⟩ := covers i T iT
    obtain ⟨U',iU',read⟩ := ((tr i T).mp iT).2
    obtain rfl := ee.1.2 i U U' iU iU'
    exact ⟨f,fW,((read f).mp fT).2⟩
  have bound a y (hy : ExactCoverValue (M := M) μ h W a y) : M.mem y μ := by
    obtain ⟨U,A,f,_,_,_,ff,ay⟩ := hy
    exact (fn0_function_l kp ff.1).output_mem_of_pairMember ay
  obtainₛ f,ff,fr := ⟪a ∈ μ ↦ y ∈ μ | ExactCoverMinimum(μ,h,W,ω,a,y)⟫ using J
  case total =>
    intro a am
    by_cases ex : ∃ y, ExactCoverValue (M := M) μ h W a y
    · obtain ⟨y,hy⟩ := ex
      obtainₛ Q,hQ := ⟪v ∈ μ | ExactCoverValue(μ,h,W,a,v)⟫
      obtain ⟨v,vQ,least⟩ := om.least_eq_l z.1 (fun v vQ => ((hQ v).mp vQ).1)
        ⟨y,(hQ y).mpr ⟨bound a y hy,hy⟩⟩
      obtain ⟨vm,hv⟩ := (hQ v).mp vQ
      refine ⟨v,.inl ⟨hv,fun w wv hw' => ?_⟩⟩
      rcases least w ((hQ w).mpr ⟨om.transitive v vm w wv,hw'⟩) with eq | vw
      · exact KP.mem_irrefl_d kp v (eq ▸ wv)
      · exact KP.mem_irrefl_d kp v ((om.mem vm).transitive w wv v vw)
    · exact ⟨ω,.inr ⟨fun _ => Iff.rfl,fun v _ hv => ex ⟨v,hv⟩⟩⟩
  case unique =>
    intro a _ x y hx hy
    rcases hx with ⟨ax,mx⟩ | ⟨ex,nx⟩ <;> rcases hy with ⟨ay,my⟩ | ⟨ey,ny⟩
    · rcases om.compare_eq_l z.1 (bound a x ax) (bound a y ay) with eq | xy | yx
      · exact eq
      · exact (my x xy ax).elim
      · exact (mx y yx ay).elim
    · exact (ny x (bound a x ax) ax).elim
    · exact (nx y (bound a y ay) ay).elim
    · exact z.1.eq_of_same_members x y (fun v => (ex v).trans (ey v).symm)
  case bound =>
    intro a y _ hy
    exact hy.elim (fun h => bound a y h.1) (fun h => (z.1.eq_of_same_members y ω h.1).symm ▸ wm)
  refine ⟨f,ff,fun U UL => ?_⟩
  obtain ⟨ult,complete,_,_⟩ := all U UL
  obtain ⟨A,_,UA⟩ := hh.2.2 U UL
  have AU := large U A UA
  obtain ⟨g,gW,gu⟩ := hit U UL
  let gf := fn0_function_l kp gu.1
  have onSupport (a : M.Domain) (aA : M.mem a A) (y : M.Domain)
      (ay : M.PairMember J a y f) :
      ∃ t, M.mem t W ∧ ExactSeedOption (M := M) μ U t ∧ M.PairMember J a y t := by
    obtain ⟨v,vm,av⟩ := gf.2.2 a (ult.1.1 A AU a aA)
    have act : ExactCoverValue (M := M) μ h W a v := ⟨U,A,g,UA,aA,gW,gu,av⟩
    rcases ((fr a y).mp ay).2 with ⟨⟨U',B,t,U'B,aB,tw,tg,aT⟩,_⟩ | ⟨_,no⟩
    · obtain rfl := disj U U' A B a UA U'B aA aB
      exact ⟨t,tw,tg,aT⟩
    · exact (no v vm act).elim
  have minLe (a : M.Domain) (aA : M.mem a A) (y v : M.Domain)
      (ay : M.PairMember J a y f) (av : M.PairMember J a v g) : ¬ M.mem v y := by
    have act : ExactCoverValue (M := M) μ h W a v := ⟨U,A,g,UA,aA,gW,gu,av⟩
    rcases ((fr a y).mp ay).2 with ⟨_,m⟩ | ⟨_,no⟩
    · exact fun vy => m v vy act
    · exact (no v (gf.output_mem_of_pairMember av) act).elim
  refine ⟨?_,fun k kf klt ku => ?_⟩
  · intro b bm
    obtainₛ WU,wu := ⟪t ∈ W | ExactSeedOption(μ,U,t)⟫
    have ow := modelOnto_nonempty_subset z ontoW (fun t tWU => ((wu t).mp tWU).1)
      ⟨g,(wu g).mpr ⟨gW,gu⟩⟩
    obtainₛ q,qf,qr := ⟪t ∈ WU ↦ B ∈ U | CoverTailSet(μ,t,b,B)⟫ using J
    case total =>
      intro t tw
      obtainₛ B,hB := ⟪x ∈ μ | ∃ y, rd_entry0_sat_l(x,y,t) ∧ b ∈ y⟫ using J
      exact ⟨B,hB⟩
    case unique =>
      intro t _ B C hb hc
      exact z.1.eq_of_same_members B C (fun x => (hb x).trans (hc x).symm)
    case bound =>
      intro t B tw hB
      obtain ⟨D,DU,db⟩ := ((wu t).mp tw).2.2.1 b bm
      exact ult.1.2.2.1 D B DU (fun x xd => (hB x).mpr
        ⟨ult.1.1 D DU x xd,db x xd⟩) (fun x xb => ((hB x).mp xb).1)
    obtainₛ Y,yr := ⟪ranₛ(q)⟫ via qf
    have qY : M.IsSetFunctionFromTo J q WU Y := ⟨qf.1,qf.2.1,fun t tw => by
      obtain ⟨B,_,tb⟩ := qf.2.2 t tw
      exact ⟨B,(yr B).mpr ⟨t,tb⟩,tb⟩⟩
    have qo : M.IsSetSurjectiveOnto J q WU Y := fun B BY => by
      obtain ⟨t,tb⟩ := (yr B).mp BY
      exact ⟨t,qf.input_mem_of_pairMember tb,tb⟩
    have yU : M.MemberSubset Y U := fun B BY => qf.output_mem_of_pairMember ((yr B).mp BY).choose_spec
    obtain ⟨K,KU,meet⟩ := high_degree_filter_intersection_of_asc_rank_onto z hw oe wη asc
      om ok ek rankV ult.1 complete yU (modelOnto_comp z ow ⟨q,qY,qo⟩)
    obtain ⟨B,BU,bA,bK⟩ := ult.1.2.2.2 A K AU KU
    refine ⟨B,BU,fun a aB => ?_⟩
    obtain ⟨y,_,ay⟩ := ff.2.2 a (ult.1.1 B BU a aB)
    obtain ⟨t,tw,tgood,ty⟩ := onSupport a (bA a aB) y ay
    obtain ⟨C,_,tc⟩ := qf.2.2 t ((wu t).mpr ⟨tw,tgood⟩)
    have ac := meet C ((yr C).mpr ⟨t,tc⟩) a (bK a aB)
    obtain ⟨_,w,aw,bw⟩ := (((qr t C).mp tc).2 a).mp ac
    have eq := (fn0_function_l kp tgood.1).1.2 a y w ty aw
    exact ⟨y,ay,eq.symm ▸ bw⟩
  · apply gu.2.2 k (fn0_of_function_l kp kf) ?_ ku
    obtain ⟨B,BU,lt⟩ := klt
    obtain ⟨C,CU,cA,cB⟩ := ult.1.2.2.2 A B AU BU
    refine ⟨C,CU,fun a aC => ?_⟩
    obtain ⟨v,y,av,ay,vy⟩ := lt a (cB a aC)
    obtain ⟨w,wm,aw⟩ := gf.2.2 a (ult.1.1 C CU a aC)
    have ym := ff.output_mem_of_pairMember ay
    have ow := om.mem wm
    have yw : y = w ∨ M.mem y w := by
      rcases om.compare_eq_l z.1 ym wm with eq | yw | wy
      · exact .inl eq
      · exact .inr yw
      · exact (minLe a (cA a aC) y w ay aw wy).elim
    exact ⟨v,w,av,aw,yw.elim (fun eq => eq ▸ vy) (fun yw => ow.transitive y yw v vy)⟩

#print axioms exact_seed_exists_of_wf
#print axioms exact_seed_amalgamation

set_predicate CoverBoundOption / coverBoundOption_m (e g i b) in M :=
  ⟪∃ U, rd_entry0_sat_l(i,U,e) ∧ ∃ A ∈ U,
    ∀ x ∈ A, ∃ y ∈ b, rd_entry0_sat_l(x,y,g)⟫

set_predicate CoverLeastBound / coverLeastBound_m (μ e g i b) in M :=
  ⟪b ∈ μ ∧ CoverBoundOption(e,g,i,b) ∧ ∀ c ∈ b, ¬ CoverBoundOption(e,g,i,c)⟫

/-- The amalgamated seed is an actual exact upper bound of all ordinal
constants modulo the intersection of the given ultrafilters. This
uses the regularity of the carrier and genuinely short atom indexing,
not a simultaneous selection of local cofinal ladders. -/
theorem exact_upper_bound_of_small_atomic_filter_cover
    {ω η μ κ τ L e P h F : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (reg : M.IsRegularCardinal J μ) (wm : M.mem ω μ)
    (ok : M.IsOrdinal κ) (ek : M.mem η κ) (te : M.mem τ η) (tm : M.mem τ μ)
    (ee : M.IsSetFunctionFromTo J e τ L) (onto : M.IsSetSurjectiveOnto J e τ L)
    (nonempty : ∃ U, M.mem U L)
    (all : ∀ U, M.mem U L → Maximal_d (ℳ := M) μ U ∧ OrdComplete z κ U ∧
      ReducedWellFoundedOn z μ μ U ∧
      ∃ f, M.IsSetFunctionFromTo J f μ μ ∧ UnboundedMod μ U f)
    (hh : M.IsSetFunctionFromTo J h L P)
    (large : ∀ U A, M.PairMember J U A h → M.mem A U)
    (disj : ∀ U U' A A' x, M.PairMember J U A h → M.PairMember J U' A' h →
      M.mem x A → M.mem x A' → U = U')
    (intersect : ∀ T, M.mem T F ↔ M.MemberSubset T μ ∧ ∀ U, M.mem U L → M.mem T U) :
    ∃ f, M.IsSetFunctionFromTo J f μ μ ∧ UnboundedMod μ F f ∧
      (∀ g, M.IsSetFunctionFromTo J g μ μ → BelowMod F g f →
        ∃ b A, M.mem b μ ∧ M.mem A F ∧ ∀ x y, M.mem x A → M.PairMember J x y g → M.mem y b) ∧
      (∀ g, M.IsSetFunctionFromTo J g μ μ → UnboundedMod μ F g →
        ∃ A, M.mem A F ∧ ∀ x y v, M.mem x A → M.PairMember J x y f →
          M.PairMember J x v g → ¬ M.mem v y) := by
  let kp := ZF.modelsKP z
  let om := reg.1.1
  obtain ⟨f,ff,localSeed⟩ := exact_seed_amalgamation z hw oe wη asc om wm ok ek te
    ee onto nonempty all hh large disj
  refine ⟨f,ff,?_,?_,?_⟩
  · intro b bm
    obtainₛ B,bB := ⟪x ∈ μ | ∃ y, rd_entry0_sat_l(x,y,f) ∧ b ∈ y⟫ using J
    have subB : M.MemberSubset B μ := fun x xb => ((bB x).mp xb).1
    refine ⟨B,(intersect B).mpr ⟨subB,fun U UL => ?_⟩,fun x xb => ((bB x).mp xb).2⟩
    obtain ⟨A,AU,ar⟩ := (localSeed U UL).1 b bm
    have fil := (all U UL).1.1
    exact fil.2.2.1 A B AU (fun x xa => (bB x).mpr ⟨fil.1 A AU x xa,ar x xa⟩) subB
  · intro g gf lt
    have opt i (it : M.mem i τ) : ∃ b, M.mem b μ ∧ CoverBoundOption (M := M) e g i b := by
      obtain ⟨U,UL,iU⟩ := ee.2.2 i it
      have ult := (all U UL).1
      have localLt : BelowMod U g f := by
        obtain ⟨B,BF,br⟩ := lt
        exact ⟨B,((intersect B).mp BF).2 U UL,br⟩
      obtain ⟨A,b,AU,bm,bd⟩ := not_unboundedMod_bounded z reg ult gf
        ((localSeed U UL).2 g gf localLt)
      refine ⟨b,bm,U,iU,A,AU,fun x xa => ?_⟩
      obtain ⟨y,_,xy⟩ := gf.2.2 x (ult.1.1 A AU x xa)
      exact ⟨y,bd x y xa xy,xy⟩
    obtainₛ q,qf,qr := ⟪i ∈ τ ↦ b ∈ μ | CoverLeastBound(μ,e,g,i,b)⟫ using J
    case total =>
      intro i it
      obtain ⟨b,bm,bo⟩ := opt i it
      obtainₛ H,hH := ⟪v ∈ μ | CoverBoundOption(e,g,i,v)⟫
      obtain ⟨c,cH,least⟩ := om.least_eq_l z.1 (fun c hc => ((hH c).mp hc).1)
        ⟨b,(hH b).mpr ⟨bm,bo⟩⟩
      obtain ⟨cm,co⟩ := (hH c).mp cH
      refine ⟨c,cm,co,fun v vc vo => ?_⟩
      rcases least v ((hH v).mpr ⟨om.transitive c cm v vc,vo⟩) with eq | cv
      · exact KP.mem_irrefl_d kp c (eq ▸ vc)
      · exact KP.mem_irrefl_d kp c ((om.mem cm).transitive v vc c cv)
    case unique =>
      intro i _ a b ha hb
      rcases om.compare_eq_l z.1 ha.1 hb.1 with eq | ab | ba
      · exact eq
      · exact (hb.2.2 a ab ha.2.1).elim
      · exact (ha.2.2 b ba hb.2.1).elim
    case bound =>
      exact fun _ _ _ h => h.1
    obtain ⟨b,bm,under⟩ := ZF.ord_range_bound_l J z reg tm
      (ZF.exists_inclusionInjection z J (fun (_ : M.Domain) h => h : M.MemberSubset τ τ)) qf
    obtainₛ A,aA := ⟪x ∈ μ | ∃ y ∈ b, rd_entry0_sat_l(x,y,g)⟫ using J
    have subA : M.MemberSubset A μ := fun x xa => ((aA x).mp xa).1
    refine ⟨b,A,bm,(intersect A).mpr ⟨subA,fun U UL => ?_⟩,fun x y xa xy => ?_⟩
    · obtain ⟨i,it,iU⟩ := onto U UL
      obtain ⟨c,_,ic⟩ := qf.2.2 i it
      have cb := under.output_mem_of_pairMember ic
      obtain ⟨U',iU',D,DU,dr⟩ := ((qr i c).mp ic).2.2.1
      obtain rfl := ee.1.2 i U U' iU iU'
      have fil := (all U UL).1.1
      refine fil.2.2.1 D A DU (fun x xd => ?_) subA
      obtain ⟨y,yc,xy⟩ := dr x xd
      exact (aA x).mpr ⟨fil.1 D DU x xd,y,(om.mem bm).transitive c cb y yc,xy⟩
    · obtain ⟨_,v,vb,xv⟩ := (aA x).mp xa
      exact (gf.1.2 x y v xy xv).symm ▸ vb
  · intro g gf gu
    obtainₛ A,aA := ⟪x ∈ μ | ∃ y v, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,v,g) ∧ v ∉ y⟫ using J
    have subA : M.MemberSubset A μ := fun x xa => ((aA x).mp xa).1
    refine ⟨A,(intersect A).mpr ⟨subA,fun U UL => ?_⟩,fun x y v xa xy xv => ?_⟩
    · have ult := (all U UL).1
      obtainₛ P,pP := ⟪𝒫(μ)⟫
      obtainₛ B,bB := ⟪x ∈ μ | x ∉ A⟫
      rcases maximal_decides_d kp pP ult subA bB with AU | BU
      · exact AU
      · have guU : UnboundedMod μ U g := by
          intro b bm
          obtain ⟨D,DF,dr⟩ := gu b bm
          exact ⟨D,((intersect D).mp DF).2 U UL,dr⟩
        exfalso
        apply (localSeed U UL).2 g gf ?_ guU
        refine ⟨B,BU,fun x xb => ?_⟩
        obtain ⟨y,_,xy⟩ := ff.2.2 x (((bB x).mp xb).1)
        obtain ⟨v,_,xv⟩ := gf.2.2 x (((bB x).mp xb).1)
        have vy : M.mem v y := Classical.byContradiction fun nv =>
          (((bB x).mp xb).2 ((aA x).mpr ⟨((bB x).mp xb).1,y,v,xy,xv,nv⟩))
        exact ⟨v,y,xv,xy,vy⟩
    · obtain ⟨_,y',v',xy',xv',nv⟩ := (aA x).mp xa
      obtain rfl := ff.1.2 x y y' xy xy'
      obtain rfl := gf.1.2 x v v' xv xv'
      exact nv

#print axioms exact_upper_bound_of_small_atomic_filter_cover
end Goldberg.Internal
