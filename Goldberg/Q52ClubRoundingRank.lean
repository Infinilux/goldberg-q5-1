import Goldberg.Q52ReducedPower
import Goldberg.Q52SingularASCCollection
import Goldberg.Q52RankFamilyIntersection
import Goldberg.Q52RegularStructure
import Goldberg.Q52ThinAtomicity

/-! The ranks of actual club-rounding maps at an E_omega atom. A rank
cofinal family of length strictly below the singular ASC successor
cannot approach a limit of club-rounding ranks from below. Neither
the size of the whole rank family nor continuity of the projection
from countable samples is presupposed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate RoundCandidate / roundCandidate_m (μ E C f a y) in M :=
  ⟪y ∈ C ∧ y ∈ E ∧ y ∈ a ∧ ∃ t ∈ μ, rd_entry0_sat_l(a,t,f) ∧ t ∈ y⟫

set_predicate RoundValue / roundValue_m (μ E C f zero a y) in M :=
  ⟪(RoundCandidate(μ,E,C,f,a,y) ∧ ∀ v ∈ y, ¬ RoundCandidate(μ,E,C,f,a,v)) ∨
    (y = zero ∧ ∀ v ∈ μ, ¬ RoundCandidate(μ,E,C,f,a,v))⟫

set_predicate RoundGraph / roundGraph_m (μ E C f zero g) in M :=
  ⟪fn0_sat_l(μ,μ,g) ∧
    ∀ a ∈ μ, ∀ y ∈ μ, rd_entry0_sat_l(a,y,g) ↔ RoundValue(μ,E,C,f,zero,a,y)⟫

set_predicate RoundRank / roundRank_m (μ E C f zero r t) in M :=
  ⟪∃ g, RoundGraph(μ,E,C,f,zero,g) ∧ rd_entry0_sat_l(g,t,r)⟫

include z in
theorem round_graph_exists {μ E C f zero : M.Domain}
    (om : M.IsOrdinal μ) (zm : M.mem zero μ) (Csub : M.MemberSubset C μ) :
    ∃ g, RoundGraph (M := M) μ E C f zero g := by
  let kp := ZF.modelsKP z
  obtainₛ g,gf,gr := ⟪a ∈ μ ↦ y ∈ μ | RoundValue(μ,E,C,f,zero,a,y)⟫ using J
  case total =>
    intro a am
    by_cases ex : ∃ y, RoundCandidate (M := M) μ E C f a y
    · obtain ⟨y,hy⟩ := ex
      obtainₛ D,hD := ⟪v ∈ μ | RoundCandidate(μ,E,C,f,a,v)⟫ using J
      obtain ⟨v,vD,min⟩ := om.least_eq_l z.1 (fun w wD => ((hD w).mp wD).1)
        ⟨y,(hD y).mpr ⟨Csub y hy.1,hy⟩⟩
      have vm := ((hD v).mp vD).1
      refine ⟨v,.inl ⟨((hD v).mp vD).2,fun w wv wh => ?_⟩⟩
      rcases min w ((hD w).mpr ⟨om.transitive v vm w wv,wh⟩) with eq | vw
      · exact KP.mem_irrefl_d kp v (eq ▸ wv)
      · exact KP.mem_irrefl_d kp v ((om.mem vm).transitive w wv v vw)
    · exact ⟨zero,.inr ⟨fun _ => Iff.rfl,fun v _ hv => ex ⟨v,hv⟩⟩⟩
  case unique =>
    intro a _ x y hx hy
    rcases hx with ⟨ax,mx⟩ | ⟨ex,nx⟩ <;> rcases hy with ⟨ay,my⟩ | ⟨ey,ny⟩
    · rcases om.compare_eq_l z.1 (Csub x ax.1) (Csub y ay.1) with eq | xy | yx
      · exact eq
      · exact (my x xy ax).elim
      · exact (mx y yx ay).elim
    · exact (ny x (Csub x ax.1) ax).elim
    · exact (nx y (Csub y ay.1) ay).elim
    · exact z.1.eq_of_same_members x y (fun v => (ex v).trans (ey v).symm)
  case bound =>
    intro a y _ hy
    exact hy.elim (fun k => Csub y k.1.1)
      (fun k => (z.1.eq_of_same_members y zero k.1).symm ▸ zm)
  exact ⟨g,fn0_of_function_l kp gf,fun a am y _ => ⟨fun xy => ((gr a y).mp xy).2,fun hy => (gr a y).mpr ⟨am,hy⟩⟩⟩

include z in
theorem round_graph_unique {μ E C f zero g g' : M.Domain}
    (a : RoundGraph (M := M) μ E C f zero g)
    (b : RoundGraph (M := M) μ E C f zero g') : g = g' := by
  let kp := ZF.modelsKP z
  have gf := fn0_function_l kp a.1
  have hf := fn0_function_l kp b.1
  apply gf.1.1.eq_of_pairMember_iff z.1 hf.1.1
  intro x y
  exact ⟨fun xy => (b.2 x (gf.input_mem_of_pairMember xy) y (gf.output_mem_of_pairMember xy)).mpr
    ((a.2 x (gf.input_mem_of_pairMember xy) y (gf.output_mem_of_pairMember xy)).mp xy),
    fun xy => (a.2 x (hf.input_mem_of_pairMember xy) y (hf.output_mem_of_pairMember xy)).mpr
    ((b.2 x (hf.input_mem_of_pairMember xy) y (hf.output_mem_of_pairMember xy)).mp xy)⟩

/-- Rounding has a uniquely defined actual reduced rank for every club. -/
theorem round_rank_exists {μ E C f zero U S R r θ : M.Domain}
    (om : M.IsOrdinal μ) (zm : M.mem zero μ) (Csub : M.MemberSubset C μ)
    (chart : RpReducedChart J μ μ U S R r θ) :
    ∃ t, M.mem t θ ∧ RoundRank (M := M) μ E C f zero r t := by
  obtain ⟨g,rg⟩ := round_graph_exists z om zm Csub
  obtain ⟨t,tθ,gt⟩ := (fn0_function_l (ZF.modelsKP z) chart.2.2.2.1).2.2 g ((chart.1 g).mpr rg.1)
  exact ⟨t,tθ,g,rg,gt⟩

theorem round_rank_unique {μ E C f zero U S R r θ t t' : M.Domain}
    (chart : RpReducedChart J μ μ U S R r θ)
    (a : RoundRank (M := M) μ E C f zero r t)
    (b : RoundRank (M := M) μ E C f zero r t') : t = t' := by
  obtain ⟨g,rg,gt⟩ := a
  obtain ⟨g',rg',gt'⟩ := b
  obtain rfl := round_graph_unique z rg rg'
  exact (fn0_function_l (ZF.modelsKP z) chart.2.2.2.1).1.2 g t t' gt gt'

/-- On a real club-large set of the countable-cofinality atom, the
ordinary club has E_omega points above the regressive value and below
the argument. The default row is never used there. -/
theorem round_graph_candidates_large
    {ω μ U E C f zero g : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal J μ)
    (ult : Maximal_d (ℳ := M) μ U) (clubs : ∀ D, Oc_club_d μ D → M.mem D U)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a)
    (EU : M.mem E U) (cc : Oc_club_d μ C)
    (ff : M.IsSetFunctionFromTo J f μ μ)
    (rf : ∀ a y, M.mem a E → M.PairMember J a y f → M.mem y a)
    (rg : RoundGraph (M := M) μ E C f zero g) :
    ∃ A, M.mem A U ∧ ∀ a, M.mem a A → ∀ y, M.PairMember J a y g →
      RoundCandidate (M := M) μ E C f a y := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have wreg : M.IsRegularCardinal J ω := by
    let lw := hw.isLimitOrdinal kp
    exact (ZF.cf_omega_countable_l J z hw).mpr
      ⟨ω,⟨lw,fun _ h => h,fun n => ⟨fun nω => lw.2.2 n nω,
        fun ⟨i,iw,ni⟩ => lw.1.transitive i iw n ni⟩⟩,
        ZF.exists_inclusionInjection z J (show M.MemberSubset ω ω from fun _ h => h)⟩
  have small : BoundedIndex J ω μ := by
    intro t tf
    obtain ⟨b,bm,bf⟩ := ZF.ord_range_bound_l J z reg wm
      (ZF.exists_inclusionInjection z J (show M.MemberSubset ω ω from fun _ h => h)) tf
    exact ⟨b,bm,fun i y iy => bf.output_mem_of_pairMember iy⟩
  obtainₛ X,hX := ⟪a ∈ C | a ∈ E⟫
  have xμ : M.MemberSubset X μ := fun a ax => cc.1.1 a ((hX a).mp ax).1
  have un : Oc_unbounded_d μ X := by
    intro a am
    obtain ⟨T,tc,tr⟩ := oc_tail_club_l kp reg.isLimitOrdinal am
    obtain ⟨D,dc,dc',dt⟩ := ordinaryClub_pair_bounded z hw reg.isLimitOrdinal small cc tc
    obtain ⟨b,bd,cf⟩ := club_meets_prescribed_cofinality_zf z reg wreg wm dc
    exact ⟨b,(hX b).mpr ⟨dc' b bd,(Edef b).mpr ⟨dc.1.1 b bd,cf⟩⟩,
      ((tr b).mp (dt b bd)).2⟩
  obtain ⟨D,dc,dr⟩ := accumulation_club_of_unbounded_cf z hw wm reg xμ un
  obtain ⟨A,AU,ad,aE⟩ := ult.1.2.2.2 D E (clubs D dc) EU
  have gf := fn0_function_l kp rg.1
  refine ⟨A,AU,fun a aA y ay => ?_⟩
  have ae := aE a aA
  obtain ⟨t,tm,at'⟩ := ff.2.2 a ((Edef a).mp ae).1
  obtain ⟨v,va,tv,vX⟩ := ((dr a).mp (ad a aA)).2.2 t (rf a t ae at')
  have candidate : RoundCandidate (M := M) μ E C f a v :=
    ⟨((hX v).mp vX).1,((hX v).mp vX).2,va,t,tm,at',tv⟩
  rcases (rg.2 a (gf.input_mem_of_pairMember ay) y (gf.output_mem_of_pairMember ay)).mp ay with ⟨h,_⟩ | ⟨_,no⟩
  · exact h
  · exact (no v (xμ v vX) candidate).elim

/-- Nondecreasing mod-U values imply nondecreasing actual ordinal ranks. -/
theorem rank_le_of_large_pointwise_le {D μ U S R r θ f g a b A : M.Domain}
    (_om : M.IsOrdinal μ) (ult : Maximal_d (ℳ := M) D U)
    (chart : RpReducedChart J D μ U S R r θ)
    (fa : M.PairMember J f a r) (gb : M.PairMember J g b r)
    (AU : M.mem A U)
    (le : ∀ x, M.mem x A → ∃ y v, M.PairMember J x y f ∧
      M.PairMember J x v g ∧ (y = v ∨ M.mem y v)) :
    a = b ∨ M.mem a b := by
  let kp := ZF.modelsKP z
  have fr := fn0_function_l kp chart.2.2.2.1
  have ff := fn0_function_l kp ((chart.1 f).mp (fr.input_mem_of_pairMember fa))
  have gf := fn0_function_l kp ((chart.1 g).mp (fr.input_mem_of_pairMember gb))
  obtainₛ B,hB := ⟪x ∈ D | ∃ y ∈ μ, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,y,g)⟫ using J
  obtainₛ C,hC := ⟪x ∈ D | x ∉ B⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  rcases maximal_decides_d kp pow ult (fun x hx => ((hB x).mp hx).1) hC with BU | CU
  · exact .inl (rp_chart_rank_equal_of_equalMod z chart ult fa gb
      ⟨B,BU,fun x xb => by obtain ⟨_,y,_,yf,yg⟩ := (hB x).mp xb; exact ⟨y,yf,yg⟩⟩)
  obtain ⟨L,LU,lA,lC⟩ := ult.1.2.2.2 A C AU CU
  refine .inr (rp_chart_rank_below z chart fa gb ⟨L,LU,fun x xl => ?_⟩)
  obtain ⟨y,v,yf,vg,cmp⟩ := le x (lA x xl)
  refine ⟨y,v,yf,vg,cmp.resolve_left (fun eq => ?_)⟩
  exact (((hC x).mp (lC x xl)).2 ((hB x).mpr
    ⟨ff.input_mem_of_pairMember yf,y,ff.output_mem_of_pairMember yf,yf,eq.symm ▸ vg⟩))

/-- Shrinking a club can only increase the ordinal class of the first
club E_omega point above the given regressive map. -/
theorem round_rank_monotone {ω μ U E C D f zero S R r θ c d : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal J μ)
    (ult : Maximal_d (ℳ := M) μ U) (clubs : ∀ B, Oc_club_d μ B → M.mem B U)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a)
    (EU : M.mem E U) (_cc : Oc_club_d μ C) (dc : Oc_club_d μ D)
    (sub : M.MemberSubset D C)
    (ff : M.IsSetFunctionFromTo J f μ μ)
    (rf : ∀ a y, M.mem a E → M.PairMember J a y f → M.mem y a)
    (chart : RpReducedChart J μ μ U S R r θ)
    (cr : RoundRank (M := M) μ E C f zero r c)
    (dr : RoundRank (M := M) μ E D f zero r d) : c = d ∨ M.mem c d := by
  obtain ⟨g,rg,gc⟩ := cr
  obtain ⟨h,rh,hd⟩ := dr
  let kp := ZF.modelsKP z
  have gf := fn0_function_l kp rg.1
  have hf := fn0_function_l kp rh.1
  obtain ⟨A,AU,under⟩ := round_graph_candidates_large z hw wm reg ult clubs Edef EU dc ff rf rh
  refine rank_le_of_large_pointwise_le z reg.1.1 ult chart gc hd AU (fun a aA => ?_)
  have am := ult.1.1 A AU a aA
  obtain ⟨y,ym,ay⟩ := gf.2.2 a am
  obtain ⟨v,vm,av⟩ := hf.2.2 a am
  obtain ⟨vd,ve,va,t,tm,at',tv⟩ := under a aA v av
  have vCandidate : RoundCandidate (M := M) μ E C f a v := ⟨sub v vd,ve,va,t,tm,at',tv⟩
  refine ⟨y,v,ay,av,?_⟩
  rcases (rg.2 a am y ym).mp ay with ⟨_,min⟩ | ⟨_,none⟩
  · rcases reg.1.1.compare_eq_l z.1 ym vm with eq | yv | vy
    · exact .inl eq
    · exact .inr yv
    · exact (min v vy vCandidate).elim
  · exact (none v vm vCandidate).elim


set_predicate ClubRankOptions / clubRankOptions_m (μ E f zero r h i T) in M :=
  ⟪∃ v, rd_entry0_sat_l(i,v,h) ∧
    ∀ C, C ∈ T ↔ Oc_club_d(μ,C) ∧ ∃ t, RoundRank(μ,E,C,f,zero,r,t) ∧ v ∈ t⟫

/-- A genuinely nonattained supremum of club-rounding ranks cannot have
cofinality below the singular ASC successor. The cofinal rank sequence h
is an internal graph. Its family of witnessing clubs admits a single
small hitting pool; simultaneous choice of representatives of every
rank is not assumed, even on the cofinal subsequence. -/
theorem club_rounding_rank_no_short_limit_sup
    {ω η μ F U E f zero S R r θ κ h ε : M.Domain}
    (hw : M.IsOmega ω) (wη : M.mem ω η) (sing : M.IsSingularCardinal J η)
    (asc : AlmostSupercompactLimit z ω η) (succ : M.IsCardinalSuccessor J μ η)
    (reg : M.IsRegularCardinal J μ) (zm : M.mem zero μ)
    (ult : Maximal_d (ℳ := M) μ U) (clubs : ∀ C, Oc_club_d μ C → M.mem C U)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a)
    (EU : M.mem E U)
    (ff : M.IsSetFunctionFromTo J f μ μ)
    (rf : ∀ a y, M.mem a E → M.PairMember J a y f → M.mem y a)
    (chart : RpReducedChart J μ μ U S R r θ)
    (read : Oc_club_filter_d μ F) (complete : OrdComplete z μ F)
    (upper : ∀ C t, Oc_club_d μ C → RoundRank (M := M) μ E C f zero r t → M.mem t ε)
    (κμ : M.mem κ μ) (co : M.IsCofinalOrdinalSequence J h κ ε)
    (cofinalRanks : ∀ i v, M.PairMember J i v h →
      ∃ C t, Oc_club_d μ C ∧ RoundRank (M := M) μ E C f zero r t ∧ M.mem v t) :
    False := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have wμ := om.transitive η succ.2.1 ω wη
  have hh := co.isSetFunctionFromTo
  obtainₛ P,pow := ⟪𝒫(μ)⟫
  obtainₛ PP,powP := ⟪𝒫(P)⟫
  obtainₛ opts,ofn,orr := ⟪i ∈ κ ↦ T ∈ PP | ClubRankOptions(μ,E,f,zero,r,h,i,T)⟫ using J
  case total =>
    intro i ik
    obtain ⟨v,_,iv⟩ := hh.2.2 i ik
    obtainₛ T,tr := ⟪C ∈ P | Oc_club_d(μ,C) ∧ ∃ t, RoundRank(μ,E,C,f,zero,r,t) ∧ v ∈ t⟫ using J
    refine ⟨T,v,iv,fun C => ⟨fun CT => ((tr C).mp CT).2,fun ct => (tr C).mpr ⟨?_,ct⟩⟩⟩
    exact (pow C).mpr ct.1.1.1
  case unique =>
    intro i _ T T' hT hT'
    obtain ⟨v,iv,tr⟩ := hT
    obtain ⟨w,iw,tr'⟩ := hT'
    obtain rfl := hh.1.2 i v w iv iw
    exact z.1.eq_of_same_members T T' (fun C => (tr C).trans (tr' C).symm)
  case bound =>
    intro i T _ hT
    obtain ⟨_,_,tr⟩ := hT
    exact (powP T).mpr (fun C CT => (pow C).mpr ((tr C).mp CT).1.1.1)
  have positive : ∀ i T, M.PairMember J i T opts → ∃ C, M.mem C T := by
    intro i T it
    obtain ⟨v,iv,tr⟩ := ((orr i T).mp it).2
    obtain ⟨C,t,cc,cr,vt⟩ := cofinalRanks i v iv
    exact ⟨C,(tr C).mpr ⟨cc,t,cr,vt⟩⟩
  obtain ⟨V,rankV⟩ := ZF.v_exists_l J z sing.1.1
  obtainₛ B,powB := ⟪𝒫(V)⟫
  obtain ⟨W,_,hit,onto⟩ := singular_asc_successor_wellordered_collection z hw wη sing asc succ κμ rankV powB PP opts ofn positive
  obtainₛ K,kr := ⟪C ∈ W | Oc_club_d(μ,C)⟫
  have actualHit i (ik : M.mem i κ) : ∃ C t v, M.mem C K ∧ Oc_club_d μ C ∧
      M.PairMember J i v h ∧ RoundRank (M := M) μ E C f zero r t ∧ M.mem v t := by
    obtain ⟨T,_,it⟩ := ofn.2.2 i ik
    obtain ⟨C,cW,cT⟩ := hit i T it
    obtain ⟨v,iv,tr⟩ := ((orr i T).mp it).2
    obtain ⟨cc,t,cr,vt⟩ := (tr C).mp cT
    exact ⟨C,t,v,(kr C).mpr ⟨cW,cc⟩,cc,iv,cr,vt⟩
  have kn : ∃ C, M.mem C K := by
    obtain ⟨i,ik⟩ := (co.length_isLimitOrdinal z).2.1
    obtain ⟨C,_,_,ck,_⟩ := actualHit i ik
    exact ⟨C,ck⟩
  have ontoW : ModelOnto z V W := onto.resolve_left (fun n => by
    obtain ⟨C,ck⟩ := kn
    exact n C ((kr C).mp ck).1)
  have ontoK := modelOnto_nonempty_subset z ontoW (fun C ck => ((kr C).mp ck).1) kn
  have fil := (exact_ordinary_club_filter_proper z hw wμ reg read).1
  have kF : M.MemberSubset K F := by
    intro C ck
    have cc := ((kr C).mp ck).2
    exact (read C).mpr ⟨cc.1.1,C,cc,fun _ hb => hb⟩
  obtain ⟨L,lF,under⟩ := ordinal_filter_intersection_of_asc_rank_onto z hw sing.1.1 wη asc om succ.2.1 rankV fil complete kF ontoK
  obtain ⟨_,D,dc,dL⟩ := (read L).mp lF
  obtain ⟨d,_,dr⟩ := round_rank_exists z om zm dc.1.1 chart
  have dε := upper D d dc dr
  obtainₛ H,hr := ⟪ranₛ(h)⟫ using J via hh
  obtain ⟨v,vH,dv⟩ := ((co.range_isCofinalSubset z.1 hr).2.2 d).mp dε
  obtain ⟨i,iv⟩ := (hr v).mp vH
  obtain ⟨C,t,v',cK,cc,iv',cr,vt⟩ := actualHit i (hh.input_mem_of_pairMember iv)
  obtain rfl := hh.1.2 i v v' iv iv'
  have cmp := round_rank_monotone z hw wμ reg ult clubs Edef EU cc dc (fun a ad => under C cK a (dL a ad)) ff rf chart cr dr
  have tε := upper C t cc cr
  have dt := (co.1.1.mem tε).transitive v vt d dv
  rcases cmp with eq | td
  · exact KP.mem_irrefl_d kp d (eq ▸ dt)
  · exact KP.mem_irrefl_d kp d ((co.1.1.mem dε).transitive t td d dt)

#print axioms round_graph_exists
#print axioms round_rank_monotone
#print axioms club_rounding_rank_no_short_limit_sup
end Goldberg.Internal
