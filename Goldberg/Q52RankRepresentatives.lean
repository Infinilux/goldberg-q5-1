import Goldberg.Q52ReducedPower
import Goldberg.Q52SingularASCCollection
import Goldberg.Q52RankFamilyIntersection

/-! A genuine representative table for any internally indexed family
of ordinal reduced ranks of length strictly less than a singular ASC
successor. The table comes from a low-rank hitting pool and actual
rank-family intersections, not selection of quotient representatives
by a wellorder of the whole function space. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate RankClassOptions / rankClassOptions_m (S r h i T) in M :=
  ⟪∃ a, rd_entry0_sat_l(i,a,h) ∧
    ∀ f, f ∈ T ↔ f ∈ S ∧ rd_entry0_sat_l(f,a,r)⟫

set_predicate RankPoolValue / rankPoolValue_m (W S r a x y) in M :=
  ⟪∃ f ∈ W, f ∈ S ∧ rd_entry0_sat_l(f,a,r) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate RankPoolMinimum / rankPoolMinimum_m (W S r a x y) in M :=
  ⟪RankPoolValue(W,S,r,a,x,y) ∧ ∀ v ∈ y, ¬ RankPoolValue(W,S,r,a,x,v)⟫

set_predicate RankMinFunction / rankMinFunction_m (μ W S r a f) in M :=
  ⟪fn0_sat_l(μ,μ,f) ∧
    ∀ x ∈ μ, ∀ y ∈ μ, rd_entry0_sat_l(x,y,f) ↔ RankPoolMinimum(W,S,r,a,x,y)⟫

set_predicate RankMinRow / rankMinRow_m (μ W S r h i f) in M :=
  ⟪∃ a, rd_entry0_sat_l(i,a,h) ∧ RankMinFunction(μ,W,S,r,a,f)⟫

set_predicate RankEqualitySet / rankEqualitySet_m (μ f g B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ μ ∧ ∃ y ∈ μ, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,y,g)⟫

/-- The minimum of the values of all functions in a nonempty, actual
small pool representing a single rank is still a representative of
that rank. This constructs a literal function graph. -/
theorem rank_minimum_of_small_representative_pool
    {ω η μ U V S R r θ W a : M.Domain}
    (hw : M.IsOmega ω) (wη : M.mem ω η) (oe : M.IsOrdinal η)
    (asc : AlmostSupercompactLimit z ω η) (ημ : M.mem η μ)
    (om : M.IsOrdinal μ) (rankV : V_d J η V)
    (ult : Maximal_d (ℳ := M) μ U) (complete : OrdComplete z μ U)
    (chart : RpReducedChart J μ μ U S R r θ)
    (ontoW : ModelOnto z V W)
    (hit : ∃ g, M.mem g W ∧ M.mem g S ∧ M.PairMember J g a r) :
    ∃ f, RankMinFunction (M := M) μ W S r a f ∧
      M.mem f S ∧ M.PairMember J f a r := by
  let kp := ZF.modelsKP z
  obtain ⟨g,gW,gS,ga⟩ := hit
  have gf := fn0_function_l kp ((chart.1 g).mp gS)
  have bound x y (hy : RankPoolValue (M := M) W S r a x y) : M.mem y μ := by
    obtain ⟨f,_,fS,_,xy⟩ := hy
    exact (fn0_function_l kp ((chart.1 f).mp fS)).output_mem_of_pairMember xy
  obtainₛ f,ff,fr := ⟪x ∈ μ ↦ y ∈ μ | RankPoolMinimum(W,S,r,a,x,y)⟫ using J
  case total =>
    intro x xm
    obtain ⟨y,ym,xy⟩ := gf.2.2 x xm
    obtainₛ B,hB := ⟪v ∈ μ | RankPoolValue(W,S,r,a,x,v)⟫ using J
    obtain ⟨v,vB,least⟩ := om.least_eq_l z.1 (fun _ ht => ((hB _).mp ht).1)
      ⟨y,(hB y).mpr ⟨ym,g,gW,gS,ga,xy⟩⟩
    have vm := ((hB v).mp vB).1
    refine ⟨v,((hB v).mp vB).2,fun t tv tval => ?_⟩
    rcases least t ((hB t).mpr ⟨om.transitive v vm t tv,tval⟩) with eq | vt
    · exact KP.mem_irrefl_d kp v (eq ▸ tv)
    · exact KP.mem_irrefl_d kp v ((om.mem vm).transitive t tv v vt)
  case unique =>
    intro x _ y v hy hv
    rcases om.compare_eq_l z.1 (bound x y hy.1) (bound x v hv.1) with eq | yv | vy
    · exact eq
    · exact (hv.2 y yv hy.1).elim
    · exact (hy.2 v vy hv.1).elim
  case bound =>
    intro x y _ hy
    exact bound x y hy.1
  have minF : RankMinFunction (M := M) μ W S r a f := ⟨fn0_of_function_l kp ff,
    fun x xm y _ => ⟨fun xy => ((fr x y).mp xy).2,fun hy => (fr x y).mpr ⟨xm,hy⟩⟩⟩
  obtainₛ Wa,wa := ⟪t ∈ W | t ∈ S ∧ rd_entry0_sat_l(t,a,r)⟫ using J
  have onto := modelOnto_nonempty_subset z ontoW (fun t ht => ((wa t).mp ht).1)
    ⟨g,(wa g).mpr ⟨gW,gS,ga⟩⟩
  obtainₛ q,qf,qr := ⟪t ∈ Wa ↦ B ∈ U | RankEqualitySet(μ,t,g,B)⟫ using J
  case total =>
    intro t tw
    obtainₛ B,hB := ⟪x ∈ μ | ∃ y ∈ μ, rd_entry0_sat_l(x,y,t) ∧ rd_entry0_sat_l(x,y,g)⟫ using J
    exact ⟨B,hB⟩
  case unique =>
    intro t _ A B ha hb
    exact z.1.eq_of_same_members A B (fun x => (ha x).trans (hb x).symm)
  case bound =>
    intro t B tw hb
    have eq := (rp_chart_rank_eq_iff z chart om ult ((wa t).mp tw).2.2 ga).mp rfl
    obtain ⟨A,AU,same⟩ := eq
    have tf := fn0_function_l kp ((chart.1 t).mp ((wa t).mp tw).2.1)
    exact ult.1.2.2.1 A B AU (fun x xA => by
      obtain ⟨y,xy,xg⟩ := same x xA
      exact (hb x).mpr ⟨ult.1.1 A AU x xA,y,tf.output_mem_of_pairMember xy,xy,xg⟩)
      (fun x xB => ((hb x).mp xB).1)
  obtainₛ Y,yr := ⟪ranₛ(q)⟫ via qf
  have qY : M.IsSetFunctionFromTo J q Wa Y := ⟨qf.1,qf.2.1,fun t tw => by
    obtain ⟨B,_,tb⟩ := qf.2.2 t tw
    exact ⟨B,(yr B).mpr ⟨t,tb⟩,tb⟩⟩
  have qo : M.IsSetSurjectiveOnto J q Wa Y := fun B BY => by
    obtain ⟨t,tb⟩ := (yr B).mp BY
    exact ⟨t,qf.input_mem_of_pairMember tb,tb⟩
  have yU : M.MemberSubset Y U := fun B BY => qf.output_mem_of_pairMember ((yr B).mp BY).choose_spec
  obtain ⟨K,KU,meet⟩ := ordinal_filter_intersection_of_asc_rank_onto z hw oe wη asc
    om ημ rankV ult.1 complete yU (modelOnto_comp z onto ⟨q,qY,qo⟩)
  have fS := (chart.1 f).mpr (fn0_of_function_l kp ff)
  obtain ⟨b,_,fb⟩ := (fn0_function_l kp chart.2.2.2.1).2.2 f fS
  have same : EqualMod (M := M) U f g := by
    refine ⟨K,KU,fun x xK => ?_⟩
    obtain ⟨y,_,xy⟩ := ff.2.2 x (ult.1.1 K KU x xK)
    obtain ⟨t,tw,tS,ta,ty⟩ := ((fr x y).mp xy).2.1
    have twa := (wa t).mpr ⟨tw,tS,ta⟩
    obtain ⟨B,_,tb⟩ := qf.2.2 t twa
    have xb := meet B ((yr B).mpr ⟨t,tb⟩) x xK
    obtain ⟨_,v,_,tv,xg⟩ := (((qr t B).mp tb).2 x).mp xb
    have eq := (fn0_function_l kp ((chart.1 t).mp tS)).1.2 x y v ty tv
    exact ⟨y,xy,eq.symm ▸ xg⟩
  have eq := rp_chart_rank_equal_of_equalMod z chart ult fb ga same
  exact ⟨f,minF,fS,eq ▸ fb⟩

/-- Unlike a raw choice from the quotient, this is a whole actual table
of representatives. Every rank family of length < μ is handled at once
by the true ASC-successor collection theorem. -/
theorem small_rank_family_actual_representative_table
    {ω η μ U S R r θ κ h : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (sing : M.IsSingularCardinal J η)
    (asc : AlmostSupercompactLimit z ω η)
    (succ : M.IsCardinalSuccessor J μ η)
    (ult : Maximal_d (ℳ := M) μ U) (complete : OrdComplete z μ U)
    (chart : RpReducedChart J μ μ U S R r θ)
    (κμ : M.mem κ μ) (hh : M.IsSetFunctionFromTo J h κ θ) :
    ∃ H, M.IsSetFunctionFromTo J H κ S ∧
      ∀ i f a, M.PairMember J i f H → M.PairMember J i a h → M.PairMember J f a r := by
  let kp := ZF.modelsKP z
  have oe := sing.1.1
  have om := succ.1.1
  have ημ := succ.2.1
  obtainₛ P,pow := ⟪𝒫(S)⟫
  obtainₛ opt,ofn,orr := ⟪i ∈ κ ↦ T ∈ P | RankClassOptions(S,r,h,i,T)⟫ using J
  case total =>
    intro i ik
    obtain ⟨a,_,ia⟩ := hh.2.2 i ik
    obtainₛ T,tr := ⟪f ∈ S | rd_entry0_sat_l(f,a,r)⟫ using J
    exact ⟨T,a,ia,tr⟩
  case unique =>
    intro i _ T T' ht ht'
    obtain ⟨a,ia,tr⟩ := ht
    obtain ⟨b,ib,tr'⟩ := ht'
    obtain rfl := hh.1.2 i a b ia ib
    exact z.1.eq_of_same_members T T' (fun x => (tr x).trans (tr' x).symm)
  case bound =>
    intro i T _ ht
    obtain ⟨_,_,tr⟩ := ht
    exact (pow T).mpr (fun x xt => ((tr x).mp xt).1)
  have positive i T (it : M.PairMember J i T opt) : ∃ f, M.mem f T := by
    obtain ⟨a,ia,tr⟩ := ((orr i T).mp it).2
    obtain ⟨f,fS,fa⟩ := chart.2.2.2.2.1 a (hh.output_mem_of_pairMember ia)
    exact ⟨f,(tr f).mpr ⟨fS,fa⟩⟩
  obtain ⟨V,rankV⟩ := ZF.v_exists_l J z oe
  obtainₛ PV,pv := ⟪𝒫(V)⟫
  obtain ⟨W,_,covers,yes⟩ := singular_asc_successor_wellordered_collection z hw wη sing asc succ κμ
    rankV pv P opt ofn positive
  have row i (ik : M.mem i κ) : ∃ f, M.mem f S ∧ RankMinRow (M := M) μ W S r h i f ∧
      ∀ a, M.PairMember J i a h → M.PairMember J f a r := by
    obtain ⟨T,_,it⟩ := ofn.2.2 i ik
    obtain ⟨a,ia,tr⟩ := ((orr i T).mp it).2
    obtain ⟨g,gW,gT⟩ := covers i T it
    have ontoW := yes.resolve_left (fun empty => empty g gW)
    obtain ⟨f,minF,fS,fa⟩ := rank_minimum_of_small_representative_pool z hw wη oe asc ημ om rankV
      ult complete chart ontoW ⟨g,gW,(tr g).mp gT⟩
    exact ⟨f,fS,⟨a,ia,minF⟩,fun b ib => (hh.1.2 i a b ia ib) ▸ fa⟩
  have minUnique i f g (hf : RankMinRow (M := M) μ W S r h i f)
      (hg : RankMinRow (M := M) μ W S r h i g) : f = g := by
    obtain ⟨a,ia,hf⟩ := hf
    obtain ⟨b,ib,hg⟩ := hg
    obtain rfl := hh.1.2 i a b ia ib
    have ff := fn0_function_l kp hf.1
    have gf := fn0_function_l kp hg.1
    apply ff.1.1.eq_of_pairMember_iff z.1 gf.1.1
    intro x y
    exact ⟨fun xy => (hg.2 x (ff.input_mem_of_pairMember xy) y (ff.output_mem_of_pairMember xy)).mpr
      ((hf.2 x (ff.input_mem_of_pairMember xy) y (ff.output_mem_of_pairMember xy)).mp xy),
      fun xy => (hf.2 x (gf.input_mem_of_pairMember xy) y (gf.output_mem_of_pairMember xy)).mpr
      ((hg.2 x (gf.input_mem_of_pairMember xy) y (gf.output_mem_of_pairMember xy)).mp xy)⟩
  obtainₛ H,Hf,Hr := ⟪i ∈ κ ↦ f ∈ S | RankMinRow(μ,W,S,r,h,i,f)⟫ using J
  case bound =>
    intro i f ik hf
    obtain ⟨g,gS,hg,_⟩ := row i ik
    exact (minUnique i f g hf hg).symm ▸ gS
  refine ⟨H,Hf,fun i f a if' ia => ?_⟩
  obtain ⟨g,_,hg,rk⟩ := row i (Hf.input_mem_of_pairMember if')
  exact (minUnique i g f hg ((Hr i f).mp if').2) ▸ rk a ia

#print axioms rank_minimum_of_small_representative_pool
#print axioms small_rank_family_actual_representative_table
end Goldberg.Internal
