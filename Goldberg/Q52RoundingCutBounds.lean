import Goldberg.Q52ReducedPower
import Goldberg.Q52WellorderedCollection

/-! Ground-model bounds for a club-rounding cut. We use actual functions
and ordinal rank charts; in particular a cofinal sequence of reduced
ranks is not treated as a simultaneous choice of representatives. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Even the full chart (not merely its cofinality or the rounding
cut in it) is strictly below every higher ASC limit. An ASC strictly
above μ therefore cannot furnish its completeness threshold. -/
private theorem self_function_image_below_higher_asc
    {ω μ τ S θ : M.Domain} (hw : M.IsOmega ω)
    (lm : M.IsLimitOrdinal μ) (ot : M.IsOrdinal τ) (wt : M.mem ω τ)
    (asc : AlmostSupercompactLimit z ω τ) (mt : M.mem μ τ)
    (space : M.IsFunctionSpace J S μ μ) (oth : M.IsOrdinal θ)
    (image : ModelOnto z S θ) :
    M.mem θ τ := by
  let kp := ZF.modelsKP z
  have ltau := asc_threshold_is_limit z ot wt asc
  obtainₛ σ,ss := ⟪succₛ(μ)⟫
  have os := KP.successor_isOrdinal kp lm.1 ss
  obtain ⟨γ,gt,mg⟩ := ltau.2.2 μ mt
  have st := ordinal_down_l kp os ot (fun x xs => ((ss x).mp xs).elim
    ((ot.mem gt).transitive μ mg x) (fun q => z.1.eq_of_same_members x μ q ▸ mg)) gt
  obtain ⟨A,rankA⟩ := ZF.v_exists_l J z lm.1
  obtain ⟨P,rankP⟩ := ZF.v_exists_l J z os
  have power := ZF.v_successor_l J z rankA rankP ss
  have incl : M.MemberSubset S P := by
    intro f fs
    have ff := (space f).mp fs
    apply (power f).mpr
    intro p pf
    obtain ⟨x,y,xy⟩ := ff.1.1 p pf
    have fxy : M.PairMember J x y f := ⟨p,xy,pf⟩
    exact ZF.v_kpair_mem_l z lm rankA
      (ZF.v_ordinal_mem_l J z rankA (ff.input_mem_of_pairMember fxy))
      (ZF.v_ordinal_mem_l J z rankA (ff.output_mem_of_pairMember fxy)) xy
  have absurd (le : M.MemberSubset τ θ) : False := by
    obtain ⟨r,rf,ontoR⟩ := image
    obtain ⟨f,fs,_⟩ := ontoR μ (le μ mt)
    obtain ⟨i,inj⟩ := ZF.exists_inclusionInjection z J incl
    have onto := surjection_of_injection J z Classical.em inj ⟨f,fs⟩
    exact no_onto_of_almostSupercompactLimit z Classical.em hw ot asc st rankP le
      (modelOnto_comp z onto ⟨r,rf,ontoR⟩)
  rcases KP.ordinal_trichotomy_l kp oth ot with eq | lt | gt'
  · exact (absurd (fun _ h => eq.symm ▸ h)).elim
  · exact lt
  · exact (absurd (oth.transitive τ gt')).elim

/-- Direct bound for the chart used by the club-rounding construction.
This bound does not require rank Berkeley or any choice of representatives. -/
theorem ordinal_power_below_each_higher_asc
    {ω μ τ U S R r θ : M.Domain} (hw : M.IsOmega ω)
    (lm : M.IsLimitOrdinal μ) (ot : M.IsOrdinal τ) (wt : M.mem ω τ)
    (asc : AlmostSupercompactLimit z ω τ) (mt : M.mem μ τ)
    (chart : RpReducedChart J μ μ U S R r θ) :
    M.mem θ τ := by
  let kp := ZF.modelsKP z
  exact self_function_image_below_higher_asc z hw lm ot wt asc mt
    (fun f => (chart.1 f).trans ⟨fn0_function_l kp,fn0_of_function_l kp⟩)
    chart.2.2.1 ⟨r,fn0_function_l kp chart.2.2.2.1,chart.2.2.2.2.1⟩

/-- Changing the index of the reduced power to an arbitrarily high
ordinal cannot bypass this bound if the value cardinal is unchanged:
the Adkisson–Ben Neria theorem returns an actual self-function-space
surjection independently of the index and its fully WF ultrafilter. -/
theorem all_ordinal_indices_power_below_each_higher_asc
    {ω lam δ μ τ W : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (od : M.IsOrdinal δ)
    (ig : M.IsInfiniteCardinal J ω μ) (lm : M.IsLimitOrdinal μ)
    (below : M.mem lam μ) (ult : Maximal_d (ℳ := M) δ W)
    (wf : ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ W)
    (ot : M.IsOrdinal τ) (wt : M.mem ω τ)
    (asc : AlmostSupercompactLimit z ω τ) (mt : M.mem μ τ) :
    ∃ S R r θ, RpReducedChart J δ μ W S R r θ ∧ M.mem θ τ := by
  obtain ⟨S,R,r,θ,F,h,chart,space,hf,onto⟩ :=
    rp_ordinal_reduced_power_bound z hw rb od ig below ult wf
  exact ⟨S,R,r,θ,chart,self_function_image_below_higher_asc z hw lm ot wt asc mt
    space chart.2.2.1 ⟨h,hf,onto⟩⟩

set_predicate DiagTableEval / diagTableEval_m (T i a y) in M :=
  ⟪∃ f, rd_entry0_sat_l(i,f,T) ∧ rd_entry0_sat_l(a,y,f)⟫

set_predicate DiagTableBound / diagTableBound_m (μ T a b) in M :=
  ⟪b ∈ μ ∧ ∀ i ∈ a, ∀ y, DiagTableEval(T,i,a,y) → y ∈ b⟫

set_predicate LeastDiagTableBound / leastDiagTableBound_m (μ T a b) in M :=
  ⟪DiagTableBound(μ,T,a,b) ∧ ∀ c ∈ b, ¬ DiagTableBound(μ,T,a,c)⟫

/-- In ZF, every *actual* μ-row table of representatives has bounded
chart ranks; no wellordering or choice of the full function space.
Thus if cf(otp(μ^μ/U)) = μ, any cofinal μ-sequence of ranks has no
simultaneous representative table, though all shorter tables can exist. -/
theorem actual_carrier_length_rep_table_rank_bounded
    {μ U S R r θ T : M.Domain}
    (reg : M.IsRegularCardinal J μ) (fil : IsFilter_d (ℳ := M) μ U)
    (tails : ∀ i, M.mem i μ → ∃ A, M.mem A U ∧ ∀ a, M.mem a A → M.mem i a)
    (chart : RpReducedChart J μ μ U S R r θ)
    (table : M.IsSetFunctionFromTo J T μ S) :
    ∃ b, M.mem b θ ∧ ∀ i f q, M.PairMember J i f T → M.PairMember J f q r → M.mem q b := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have row {i f : M.Domain} (ifT : M.PairMember J i f T) :=
    fn0_function_l kp ((chart.1 f).mp (table.output_mem_of_pairMember ifT))
  have atMost a (am : M.mem a μ) : ∃ b, DiagTableBound (M := M) μ T a b := by
    obtainₛ H,hf,hr := ⟪i ∈ a ↦ y ∈ μ | DiagTableEval(T,i,a,y)⟫ using J
    · intro i ia
      obtain ⟨f,_,ifT⟩ := table.2.2 i (om.transitive a am i ia)
      obtain ⟨v,_,av⟩ := (row ifT).2.2 a am
      exact ⟨v,f,ifT,av⟩
    · rintro i _ y v ⟨f,ifT,ay⟩ ⟨g,igT,av⟩
      obtain rfl := table.1.2 i f g ifT igT
      exact (row ifT).1.2 a y v ay av
    · rintro i y _ ⟨f,ifT,ay⟩
      exact (row ifT).output_mem_of_pairMember ay
    obtain ⟨b,bm,bound⟩ := ZF.ord_range_bound_l J z reg am
      (ZF.exists_inclusionInjection z J (fun (_ : M.Domain) h => h : M.MemberSubset a a)) hf
    exact ⟨b,bm,fun i ia y v => bound.output_mem_of_pairMember ((hr i y).mpr ⟨ia,v⟩)⟩
  obtainₛ g,gf,gr := ⟪a ∈ μ ↦ b ∈ μ | LeastDiagTableBound(μ,T,a,b)⟫ using J
  case total =>
    intro a am
    obtain ⟨b,bound⟩ := atMost a am
    obtainₛ X,xx := ⟪c ∈ μ | DiagTableBound(μ,T,a,c)⟫
    obtain ⟨c,cX,least⟩ := om.least_eq_l z.1 (fun x h => ((xx x).mp h).1)
      ⟨b,(xx b).mpr ⟨bound.1,bound⟩⟩
    refine ⟨c,((xx c).mp cX).2,fun d dc hd => ?_⟩
    rcases least d ((xx d).mpr ⟨hd.1,hd⟩) with eq | cd
    · exact KP.mem_irrefl_d kp c (eq.symm ▸ dc)
    · exact KP.mem_irrefl_d kp d ((om.mem hd.1).transitive c cd d dc)
  case unique =>
    intro a _ c d hc hd
    rcases om.compare_eq_l z.1 hc.1.1 hd.1.1 with eq | cd | dc
    · exact eq
    · exact (hd.2 c cd hc.1).elim
    · exact (hc.2 d dc hd.1).elim
  case bound => exact fun _ _ _ h => h.1.1
  obtain ⟨b,bt,gb⟩ := (fn0_function_l kp chart.2.2.2.1).2.2 g
    ((chart.1 g).mpr (fn0_of_function_l kp gf))
  refine ⟨b,bt,fun i f q ifT fq => rp_chart_rank_below z chart fq gb ?_⟩
  obtain ⟨A,AU,above⟩ := tails i (table.input_mem_of_pairMember ifT)
  refine ⟨A,AU,fun a aA => ?_⟩
  have am := fil.1 A AU a aA
  obtain ⟨v,_,av⟩ := (row ifT).2.2 a am
  obtain ⟨d,_,ad⟩ := gf.2.2 a am
  exact ⟨v,d,av,ad,((gr a d).mp ad).2.1.2 i (above a aA) v ⟨f,ifT,av⟩⟩

/-- If the chart height has cofinality μ, the specific μ-indexed choice
instance which the usual diagonal proof would need is false. -/
theorem carrier_cofinal_rank_sequence_has_no_rep_table
    {μ U S R r θ h : M.Domain}
    (reg : M.IsRegularCardinal J μ) (fil : IsFilter_d (ℳ := M) μ U)
    (tails : ∀ i, M.mem i μ → ∃ A, M.mem A U ∧ ∀ a, M.mem a A → M.mem i a)
    (chart : RpReducedChart J μ μ U S R r θ)
    (co : M.IsCofinalOrdinalSequence J h μ θ) :
    ¬ ∃ T, M.IsSetFunctionFromTo J T μ S ∧
      ∀ i f q, M.PairMember J i f T → M.PairMember J i q h → M.PairMember J f q r := by
  rintro ⟨T,table,rep⟩
  obtain ⟨b,bt,bound⟩ := actual_carrier_length_rep_table_rank_bounded z reg fil tails chart table
  have hf := co.isSetFunctionFromTo
  obtainₛ H,hr := ⟪ranₛ(h)⟫ using J via hf
  obtain ⟨q,qH,bq⟩ := ((co.range_isCofinalSubset z.1 hr).2.2 b).mp bt
  obtain ⟨i,iq⟩ := (hr q).mp qH
  obtain ⟨f,_,ifT⟩ := table.2.2 i (hf.input_mem_of_pairMember iq)
  have qb := bound i f q ifT (rep i f q ifT iq)
  exact KP.mem_irrefl_d (ZF.modelsKP z) b ((chart.2.2.1.mem bt).transitive q qb b bq)

#print axioms carrier_cofinal_rank_sequence_has_no_rep_table
#print axioms ordinal_power_below_each_higher_asc
#print axioms all_ordinal_indices_power_below_each_higher_asc
#print axioms actual_carrier_length_rep_table_rank_bounded
end Goldberg.Internal
