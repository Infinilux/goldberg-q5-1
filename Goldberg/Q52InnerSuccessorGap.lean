import Goldberg.Q52SVC
import Goldberg.Q52SuccessorChoiceObstruction
import Goldberg.Q52SparseSampleCompleteness

/-! Small parameter sets cannot present even a cofinal collection of tagged
injection rows at a fully complete successor sample filter. No inner model,
global choice or uniform witnesses for the rows are assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section GapLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate PoolCodeHit / poolCodeHit_m[𝒞] (p x i a) in M using I :=
  ⟪∃ v, ∃ e, ProductValue(x,i,v,p) ∧ KPair_d(v,a,e)⟫
set_predicate PoolCodeBound / poolCodeBound_m[𝒞] (p θ x μ b) in M using I :=
  ⟪∀ a ∈ μ, (∃ i ∈ θ, PoolCodeHit(p,x,i,a)) → ¬ b ∈ a⟫
set_predicate PoolLeastBound / poolLeastBound_m[𝒞] (p θ x μ b) in M using I :=
  ⟪b ∈ μ ∧ PoolCodeBound(p,θ,x,μ,b) ∧ ∀ c ∈ b, ¬ PoolCodeBound(p,θ,x,μ,c)⟫
set_predicate PoolFirstRow / poolFirstRow_m[𝒞] (p x θ a e) in M using I :=
  ⟪∃ i ∈ θ, (∀ t ∈ i, ¬ PoolCodeHit(p,x,t,a)) ∧
    ∃ v, ProductValue(x,i,v,p) ∧ KPair_d(v,a,e)⟫

end GapLanguage

/-- A product-coded family hitting cofinally many initial segments supplies one
actual unbounded partial table. The smallness condition is just boundedness
of every actual map from P to μ. -/
theorem unbounded_rows_of_small_product_coding {P W μ η : M.Domain}
    (om : M.IsOrdinal μ)
    (small : ∀ h, M.IsSetFunctionFromTo J h P μ →
      ∃ b, M.mem b μ ∧ ∀ x v, M.PairMember J x v h → M.mem v b)
    (pres : ProductPresented z P W)
    (rows : ∀ w a e, M.mem w W → KPair_d M w a e → M.IsSetInjectionFromTo J e a η)
    (hit : ∀ b, M.mem b μ → ∃ a, M.mem a μ ∧ M.mem b a ∧
      ∃ w, M.mem w W ∧ ∃ e, KPair_d M w a e) :
    ∃ D G, UnboundedInitialSegmentInjectionTable z μ η D G := by
  obtain ⟨θ,S,p,ot,prod,fn,onto⟩ := pres
  have fixed : ∃ x, M.mem x P ∧ ∀ b, M.mem b μ →
      ∃ a, M.mem a μ ∧ M.mem b a ∧ ∃ i, M.mem i θ ∧ PoolCodeHit J p x i a := by
    apply Classical.byContradiction
    intro no
    have exb (x : M.Domain) (xp : M.mem x P) :
        ∃ b, M.mem b μ ∧ PoolCodeBound J p θ x μ b := by
      apply Classical.byContradiction
      intro nobound
      apply no
      refine ⟨x,xp,fun b bm => ?_⟩
      apply Classical.byContradiction
      intro fail
      exact nobound ⟨b,bm,fun a am h ba => fail ⟨a,am,ba,h⟩⟩
    obtainₛ h,hf,hr := ⟪x ∈ P ↦ b ∈ μ | PoolLeastBound(p,θ,x,μ,b)⟫ using J
    · intro x xp
      obtain ⟨b,bm,bb⟩ := exb x xp
      obtainₛ K,kk := ⟪b ∈ μ | PoolCodeBound(p,θ,x,μ,b)⟫ using J
      obtain ⟨c,cK,lc⟩ := om.least_eq_l z.1 (fun v vk => ((kk v).mp vk).1)
        ⟨b,(kk b).mpr ⟨bm,bb⟩⟩
      obtain ⟨cm,cb⟩ := (kk c).mp cK
      refine ⟨c,cm,cb,fun d dc bd => ?_⟩
      rcases lc d ((kk d).mpr ⟨om.transitive c cm d dc,bd⟩) with e | cd
      · exact KP.mem_irrefl_d (ZF.modelsKP z) c (e ▸ dc)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) c ((om.mem cm).transitive d dc c cd)
    · intro x _ b c hb hc
      rcases om.compare_eq_l z.1 hb.1 hc.1 with e | bc | cb
      · exact e
      · exact (hc.2.2 b bc hb.2.1).elim
      · exact (hb.2.2 c cb hc.2.1).elim
    · intro x b _ h; exact h.1
    · obtain ⟨b,bm,ub⟩ := small h hf
      obtain ⟨a,am,ba,w,wW,e,we⟩ := hit b bm
      obtain ⟨d,dS,dw⟩ := onto w wW
      obtain ⟨x,xP,i,it,di⟩ := (prod d).mp dS
      obtain ⟨c,_,xc⟩ := hf.2.2 x xP
      exact ((hr x c).mp xc).2.2.1 a am ⟨i,it,w,e,⟨d,di,dw⟩,we⟩
        ((om.mem am).transitive b ba c (ub x c xc))
  obtain ⟨x,_,cx⟩ := fixed
  obtainₛ D,hD := ⟪a ∈ μ | ∃ i ∈ θ, PoolCodeHit(p,x,i,a)⟫ using J
  obtainₛ B,hB := ⟪μ × η⟫ using J
  obtainₛ T,hT := ⟪𝒫(B)⟫
  obtainₛ G,gf,gr := ⟪a ∈ D ↦ e ∈ T | PoolFirstRow(p,x,θ,a,e)⟫ using J
  · intro a aD
    obtainₛ K,kk := ⟪i ∈ θ | PoolCodeHit(p,x,i,a)⟫ using J
    obtain ⟨i,it,hi⟩ := ((hD a).mp aD).2
    obtain ⟨k,kK,lk⟩ := ot.least_eq_l z.1 (fun v vk => ((kk v).mp vk).1)
      ⟨i,(kk i).mpr ⟨it,hi⟩⟩
    obtain ⟨kt,v,e,hitv,ve⟩ := (kk k).mp kK
    refine ⟨e,k,kt,?_,v,hitv,ve⟩
    intro t tk ht
    rcases lk t ((kk t).mpr ⟨ot.transitive k kt t tk,ht⟩) with eq | klt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) k (eq ▸ tk)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) k ((ot.mem kt).transitive t tk k klt)
  · intro a _ e e' he he'
    obtain ⟨i,it,fi,v,hv,ve⟩ := he
    obtain ⟨k,kt,fk,w,hw,we⟩ := he'
    rcases ot.compare_eq_l z.1 it kt with eq | ik | ki
    · subst k
      obtain rfl := productValue_unique z fn hv hw
      exact ((J).injective ve we).2
    · exact (fk i ik ⟨v,e,hv,ve⟩).elim
    · exact (fi k ki ⟨w,e',hw,we⟩).elim
  · intro a e aD he
    obtain ⟨_,_,_,v,⟨_,_,pv⟩,ve⟩ := he
    have ei := rows v a e (fn.output_mem_of_pairMember pv) ve
    apply (hT e).mpr
    intro t te
    obtain ⟨n,k,nk⟩ := ei.1.1.1 t te
    have en : M.PairMember J n k e := ⟨t,nk,te⟩
    exact (hB t).mpr ⟨n,om.transitive a ((hD a).mp aD).1 n (ei.1.input_mem_of_pairMember en),
      k,ei.1.output_mem_of_pairMember en,nk⟩
  · refine ⟨D,G,fun a ha => ((hD a).mp ha).1,?_,T,gf,?_⟩
    · intro b bm
      obtain ⟨a,am,ba,ha⟩ := cx b bm
      exact ⟨a,(hD a).mpr ⟨am,ha⟩,ba⟩
    · intro a e ae
      obtain ⟨_,_,_,v,⟨_,_,pv⟩,ve⟩ := ((gr a e).mp ae).2
      exact rows v a e (fn.output_mem_of_pairMember pv) ve

/-- A fully complete sample successor therefore forbids a small-seed product
presentation, without assuming any model-internal form of Choice. -/
theorem no_small_product_cofinal_injection_pool {ω lam μ η X S F P W : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal J μ) (cardη : M.IsCardinal J η)
    (le : M.MemberSubset lam η) (em : M.mem η μ)
    (p : Presentation J ω μ X S F) (complete : OrdComplete z μ F)
    (small : ∀ h, M.IsSetFunctionFromTo J h P μ →
      ∃ b, M.mem b μ ∧ ∀ x v, M.PairMember J x v h → M.mem v b)
    (pres : ProductPresented z P W)
    (rows : ∀ w a e, M.mem w W → KPair_d M w a e → M.IsSetInjectionFromTo J e a η)
    (hit : ∀ b, M.mem b μ → ∃ a, M.mem a μ ∧ M.mem b a ∧
      ∃ w, M.mem w W ∧ ∃ e, KPair_d M w a e) : False := by
  obtain ⟨D,G,tab⟩ := unbounded_rows_of_small_product_coding z reg.1.1 small pres rows hit
  exact no_unbounded_initial_segment_injections_of_sample_complete z hw rb wm reg cardη le em p complete tab


/-- No sample, filtering, coding or cardinal-correctness hypothesis is an
extra assumption at the sufficiently high singular ASC successors: the
prohibition on every such product presentation follows from rank Berkeley. -/
theorem eventual_singular_asc_successor_no_small_row_pool
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ t, M.IsOrdinal t ∧ M.mem lam t ∧ ∀ η μ, M.mem t η →
      M.IsSingularCardinal J η → AlmostSupercompactLimit z ω η →
      M.IsCardinalSuccessor J μ η → M.IsRegularCardinal J μ ∧
      ∀ P W, (∀ h, M.IsSetFunctionFromTo J h P μ →
          ∃ b, M.mem b μ ∧ ∀ x v, M.PairMember J x v h → M.mem v b) →
        ProductPresented z P W →
        (∀ w a e, M.mem w W → KPair_d M w a e → M.IsSetInjectionFromTo J e a η) →
        ¬ (∀ b, M.mem b μ → ∃ a, M.mem a μ ∧ M.mem b a ∧
          ∃ w, M.mem w W ∧ ∃ e, KPair_d M w a e) := by
  obtain ⟨c,oc,atoms⟩ := eventual_answer_of_rankBerkeley z hw rb
  obtainₛ B,hB := ⟪{lam}⟫
  obtain ⟨t,ot,ct,bd⟩ := ordinal_member_bound z oc B
  have lt := bd lam ((hB lam).mpr rfl) rb.1
  refine ⟨t,ot,lt,fun η μ te sing asc succ => ?_⟩
  have oe := sing.1.1
  have le := oe.transitive t te lam lt
  have we := oe.transitive lam le ω rb.2.1
  have em := succ.2.1
  have om := succ.1.1
  have wm := om.transitive η em ω we
  have noReg : ¬ M.IsRegularCardinal J η := by
    intro h
    obtain ⟨k,ke,cf⟩ := sing.2
    rcases h.2.2 k cf.2.1 with eq | ek
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η (eq ▸ ke)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η (oe.transitive k ke η ek)
  have ie : M.IsInfiniteCardinal J ω η :=
    ⟨sing.1,ZF.exists_inclusionInjection z J (oe.transitive ω we)⟩
  have reg := (asc_regular_or_successor_regular z hw we ie asc succ).resolve_left noReg
  have cm := om.transitive η em c (oe.transitive t te c ct)
  obtain ⟨_,X,S,F,p,_,aat⟩ := atoms μ cm reg
  have ec := sampleFilter_etaComplete_of_asc z hw wm oe asc reg (om.transitive η em) p
  have comp := (atomic_filter_full_complete_of_measurable_gap z we oe om p.filter aat ec
    (fun k W km ek inf ult cc free => by
      have rk := complete_nonprincipal_regular z hw inf ult cc free
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oe rk.1.1 with eq | lt | gt
      · exact noReg (eq.symm ▸ rk)
      · rcases succ.2.2 k rk.1 lt with eq | mk
        · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (eq.symm ▸ km)
        · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (om.transitive k km μ mk)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) k (ek k gt))).2
  exact ⟨reg,fun _ _ small pres rows hit =>
    no_small_product_cofinal_injection_pool z hw rb wm reg sing.1 (oe.transitive lam le) em
      p comp small pres rows hit⟩

#print axioms eventual_singular_asc_successor_no_small_row_pool

#print axioms unbounded_rows_of_small_product_coding
#print axioms no_small_product_cofinal_injection_pool
end Goldberg.Internal
