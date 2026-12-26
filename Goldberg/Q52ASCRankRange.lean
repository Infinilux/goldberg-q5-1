import Goldberg.Q52RankFamilyIntersection
import Goldberg.Q52SingularASCCollection
import Goldberg.Q52LocalLos

/-! A full ASC-rank hitting pool cannot hit unboundedly many distinct
cofinality-witness rows at a larger regular cardinal. This obstruction
is derived from genuine low-rank ASC bounds, not a cardinality
assumption on the full rank Vη. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section RankRangeLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate RankRangeBelow / rankRangeBelow_m[𝒞] (μ g β b) in M using I :=
  ⟪∃ V, v_sat_l(β,V) ∧ ∀ x ∈ V, ∀ y ∈ μ, rd_entry0_sat_l(x,y,g) → y ∈ b⟫
set_predicate LeastRankRangeBound / leastRankRangeBound_m[𝒞] (μ g β b) in M using I :=
  ⟪b ∈ μ ∧ RankRangeBelow(μ,g,β,b) ∧ ∀ c ∈ b, ¬ RankRangeBelow(μ,g,β,c)⟫
end RankRangeLanguage

/-- Every actual ordinal-valued function from Vη is bounded in a
regular μ>η. Even though Vη itself need not be low rank, all its
strictly lower rank images are bounded by ASC, and the actual least
bounds form an η-long sequence. -/
theorem asc_full_rank_ordinal_range_bounded
    {ω η μ A g : M.Domain} (hw : M.IsOmega ω)
    (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (reg : M.IsRegularCardinal J μ) (em : M.mem η μ)
    (rankA : V_d J η A) (gf : M.IsSetFunctionFromTo J g A μ) :
    ∃ b, M.mem b μ ∧ M.IsSetFunctionFromTo J g A b := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have lim := asc_threshold_is_limit z oe wη asc
  have lm := reg.isLimitOrdinal
  have wμ := om.transitive η em ω wη
  have eμ := om.transitive η em
  have actual (β : M.Domain) (bη : M.mem β η) :
      ∃ b, M.mem b μ ∧ RankRangeBelow J μ g β b := by
    obtain ⟨V,rankV⟩ := ZF.v_exists_l J z (oe.mem bη)
    have vsub := ZF.v_mono_l J z rankV rankA (oe.transitive β bη)
    obtainₛ R,rr := ⟪y ∈ μ | ∃ x ∈ V, rd_entry0_sat_l(x,y,g)⟫ using J
    have rsub : M.MemberSubset R μ := fun y yr => ((rr y).mp yr).1
    obtainₛ h,hf,hr := ⟪x ∈ V ↦ y ∈ R | rd_entry0_sat_l(x,y,g)⟫ using J
    · intro x xV
      obtain ⟨y,_,xy⟩ := gf.2.2 x (vsub x xV)
      exact ⟨y,xy⟩
    · intro x _ y t xy xt
      exact gf.1.2 x y t xy xt
    · intro x y xV xy
      exact (rr y).mpr ⟨gf.output_mem_of_pairMember xy,x,xV,xy⟩
    have ontoR : M.IsSetSurjectiveOnto J h V R := fun y yR => by
      obtain ⟨_,x,xV,xy⟩ := (rr y).mp yR
      exact ⟨x,xV,(hr x y).mpr ⟨xV,xy⟩⟩
    obtainₛ σ,ss := ⟪succₛ(β)⟫
    have os := KP.successor_isOrdinal kp (oe.mem bη) ss
    obtain ⟨γ,γη,bγ⟩ := lim.2.2 β bη
    have sη := ordinal_down_l kp os oe (fun x xs => ((ss x).mp xs).elim
      ((oe.mem γη).transitive β bγ x) (fun q => z.1.eq_of_same_members x β q ▸ bγ)) γη
    obtain ⟨W,rankW⟩ := ZF.v_exists_l J z os
    have powW := ZF.v_successor_l J z rankV rankW ss
    have noR : ¬ M.IsCofinalSubset R μ := by
      intro co
      obtain ⟨f,fc,read⟩ := ZF.cofinal_subset_sequence_l J z reg co
      have ff := fc.isSetFunctionFromTo
      have fR : M.IsSetFunctionFromTo J f μ R := ⟨ff.1,ff.2.1,fun i im => by
        obtain ⟨y,_,iy⟩ := ff.2.2 i im
        exact ⟨y,read i y iy,iy⟩⟩
      have fi : M.IsSetInjectionFromTo J f μ R := ⟨fR,fun i j y iy jy => by
        rcases om.compare_eq_l z.1 (ff.input_mem_of_pairMember iy)
          (ff.input_mem_of_pairMember jy) with eq | lt | gt
        · exact eq
        · exact (KP.mem_irrefl_d kp y (fc.2.1.2 i (ff.input_mem_of_pairMember iy)
            j (ff.input_mem_of_pairMember jy) lt y y iy jy)).elim
        · exact (KP.mem_irrefl_d kp y (fc.2.1.2 j (ff.input_mem_of_pairMember jy)
            i (ff.input_mem_of_pairMember iy) gt y y jy iy)).elim⟩
      obtain ⟨j,ji⟩ := onto_injects_into_power z hf ontoR powW
      exact no_large_injection_into_rank_below_asc z hw oe asc sη rankW eμ wμ
        (ZF.exists_compositionInjection z J fi ji)
    obtain ⟨b,bm,under⟩ : ∃ b, M.mem b μ ∧ M.MemberSubset R b := by
      apply Classical.byContradiction
      intro fail
      apply noR
      refine ⟨lm,rsub,fun t => ⟨?_,fun ⟨y,yR,ty⟩ => om.transitive y (rsub y yR) t ty⟩⟩
      intro tm
      apply Classical.byContradiction
      intro no
      obtain ⟨b,bm,tb⟩ := lm.2.2 t tm
      apply fail
      refine ⟨b,bm,fun y yR => ?_⟩
      rcases om.compare_eq_l z.1 (rsub y yR) tm with eq | lt | gt
      · exact eq ▸ tb
      · exact (om.mem bm).transitive t tb y lt
      · exact (no ⟨y,yR,gt⟩).elim
    exact ⟨b,bm,V,rankV,fun x xV y ym xy => under y ((rr y).mpr ⟨ym,x,xV,xy⟩)⟩
  have least (β : M.Domain) (bη : M.mem β η) : ∃ b, LeastRankRangeBound J μ g β b := by
    obtainₛ T,tr := ⟪b ∈ μ | RankRangeBelow(μ,g,β,b)⟫ using J
    obtain ⟨b,bm,br⟩ := actual β bη
    obtain ⟨t,tT,low⟩ := om.least_eq_l z.1 (fun x xt => ((tr x).mp xt).1) ⟨b,(tr b).mpr ⟨bm,br⟩⟩
    have tm := ((tr t).mp tT).1
    refine ⟨t,tm,((tr t).mp tT).2,fun c ct cr => ?_⟩
    rcases low c ((tr c).mpr ⟨om.transitive t tm c ct,cr⟩) with eq | tc
    · exact KP.mem_irrefl_d kp t (eq.symm ▸ ct)
    · exact KP.mem_irrefl_d kp t ((om.mem tm).transitive c ct t tc)
  obtainₛ (point) f,ff,fr := ⟪β ∈ η ↦ b ∈ μ | LeastRankRangeBound(μ,g,β,b)⟫ using J
  case unique =>
    intro _ _ b c hb hc
    rcases om.compare_eq_l z.1 hb.1 hc.1 with eq | lt | gt
    · exact eq
    · exact (hc.2.2 b lt hb.2.1).elim
    · exact (hb.2.2 c gt hc.2.1).elim
  case bound =>
    exact fun _ _ _ h => h.1
  obtain ⟨b,bm,under⟩ := ZF.ord_range_bound_l J z reg em
    (ZF.exists_inclusionInjection z J (fun (_ : M.Domain) h => h : M.MemberSubset η η)) ff
  refine ⟨b,bm,gf.1,gf.2.1,fun x xA => ?_⟩
  obtain ⟨β,V,bη,rankV,xV⟩ := (ZF.v_limit_mem_l J z rankA lim.2.2 x).mp xA
  obtain ⟨d,db,βd⟩ := under.2.2 β bη
  obtain ⟨W,rW,bd⟩ := ((fr β d).mp βd).2.2.1
  obtain rfl := ZF.v_unique_l J z rankV rW
  obtain ⟨y,ym,xy⟩ := gf.2.2 x xA
  exact ⟨y,(om.mem bm).transitive d db y (bd x xV y ym xy),xy⟩


section CohortPoolLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate RankPoolCofTarget / rankPoolCofTarget_m[𝒞] (g γ μ x a) in M using I :=
  ⟪a ∈ μ ∧ ∃ f, rd_entry0_sat_l(x,f,g) ∧ cofSeq(f,γ,a)⟫
set_predicate RankPoolCofTargetTotal / rankPoolCofTargetTotal_m[𝒞] (g γ μ d x a) in M using I :=
  ⟪RankPoolCofTarget(g,γ,μ,x,a) ∨
    (Formula.satisfies_extensionalEq_iff_eq(a,d) ∧ ¬ ∃ b, RankPoolCofTarget(g,γ,μ,x,b))⟫
end CohortPoolLanguage

/-- No one full ASC rank image can hit the cofinality-witness rows
of any unbounded subset of a larger regular cardinal. Distinct
cofinal ladders cannot be shared across distinct target ordinals.
This does not forbid a product presentation with a large ordinal
factor, or a sufficiently coherent family of local rank images. -/
theorem no_asc_rank_image_cofinal_pool_on_unbounded_set
    {ω η μ A P S γ : M.Domain} (hw : M.IsOmega ω)
    (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (reg : M.IsRegularCardinal J μ) (em : M.mem η μ)
    (rankA : V_d J η A) (onto : ModelOnto z A P)
    (sub : M.MemberSubset S μ)
    (unb : ∀ b, M.mem b μ → ∃ a, M.mem a S ∧ M.mem b a)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) :
    False := by
  obtain ⟨g,gf,gonto⟩ := onto
  have wμ := reg.1.1.transitive η em ω wη
  have unique {x a b : M.Domain}
      (pa : RankPoolCofTarget J g γ μ x a)
      (pb : RankPoolCofTarget J g γ μ x b) : a = b := by
    obtain ⟨_,f,xf,cf⟩ := pa
    obtain ⟨_,h,xh,ch⟩ := pb
    obtain rfl := gf.1.2 x f h xf xh
    obtain ⟨R,rr,ru⟩ := cf.isLimit.2.2
    obtain ⟨T,tr,tu⟩ := ch.isLimit.2.2
    obtain rfl := z.1.eq_of_same_members R T (fun v => (rr v).trans (tr v).symm)
    exact z.1.eq_of_same_members a b (fun v => (ru v).trans (tu v).symm)
  obtainₛ h,hf,hr := ⟪x ∈ A ↦ a ∈ μ | RankPoolCofTargetTotal(g,γ,μ,ω,x,a)⟫ using J
  · intro x _
    by_cases ex : ∃ a, RankPoolCofTarget J g γ μ x a
    · exact ex.imp fun _ h => .inl h
    · exact ⟨ω,.inr ⟨rfl,ex⟩⟩
  · intro x _ a b pa pb
    rcases pa with pa | ⟨rfl,na⟩ <;> rcases pb with pb | ⟨rfl,nb⟩
    · exact unique pa pb
    · exact (nb ⟨a,pa⟩).elim
    · exact (na ⟨b,pb⟩).elim
    · rfl
  · intro x a _ pa
    exact pa.elim And.left (fun q => q.1.symm ▸ wμ)
  obtain ⟨b,bm,bound⟩ := asc_full_rank_ordinal_range_bounded z hw oe wη asc reg em rankA hf
  obtain ⟨a,aS,ba⟩ := unb b bm
  obtain ⟨f,fP,cf⟩ := hit a aS
  obtain ⟨x,xA,xf⟩ := gonto f fP
  have xa := (hr x a).mpr ⟨xA,.inl ⟨sub a aS,f,xf,cf⟩⟩
  exact KP.mem_irrefl_d (ZF.modelsKP z) b ((reg.1.1.mem bm).transitive a
    (bound.output_mem_of_pairMember xa) b ba)

#print axioms asc_full_rank_ordinal_range_bounded
#print axioms no_asc_rank_image_cofinal_pool_on_unbounded_set
end Goldberg.Internal
