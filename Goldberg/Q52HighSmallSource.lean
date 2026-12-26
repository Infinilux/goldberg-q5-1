import Goldberg.FailureContradiction
import Goldberg.AscCover

/-! High pointwise-fixed small rank sources. The same least-failure
recursion used for Goldberg 2.4 works with a prescribed ordinal below
the rank Berkeley cardinal fixed pointwise. The threshold may depend
on this ordinal; this is weaker than Lemma 2.7 for every given ASC
cardinal, but suffices for a uniform high fine source construction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate HighSmallRankWitness / highSmallRankWitness_m[𝒞] (ω T θ V γ A) in M using I :=
  ⟪∃ β U c d R H g B, β ∈ θ ∧ v_sat_l(β,U) ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
      smem_sat_l(c,U,R) ∧ smem_sat_l(d,V,H) ∧ smap_sat_l(ω,c,d,U,V,g) ∧
      rd_entry0_sat_l(γ,γ,g) ∧ rd_entry0_sat_l(B,A,g) ∧ rd_entry0_sat_l(T,T,g) ∧
      ∀ t ∈ T, rd_entry0_sat_l(t,t,g)⟫

set_predicate HighJointFailureAt / highJointFailureAt_m[𝒞] (ω T γ θ ν V) in M using I :=
  ⟪θ ∈ ν ∧ Formula.satisfies_isLimitOrdinal_iff(ν) ∧ v_sat_l(ν,V) ∧
    ω ∈ V ∧ γ ∈ V ∧ T ∈ V ∧ ¬ (∀ A ∈ V, HighSmallRankWitness(ω,T,θ,V,γ,A))⟫

set_predicate HighFailureFrom / highFailureFrom_m[𝒞] (ω T γ b) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(γ) ∧ Formula.satisfies_isOrdinal_iff(b) ∧
    ∀ θ, Formula.satisfies_isOrdinal_iff(θ) → b ∈ θ →
      ∃ ν V, HighJointFailureAt(ω,T,γ,θ,ν,V)⟫

set_predicate HighLeastFailureFrom / highLeastFailureFrom_m[𝒞] (ω T γ b) in M using I :=
  ⟪HighFailureFrom(ω,T,γ,b) ∧
    (∀ h ∈ γ, ¬ ∃ t, HighFailureFrom(ω,T,h,t)) ∧
    ∀ a ∈ b, ¬ HighFailureFrom(ω,T,γ,a)⟫

set_predicate HighPriorEligible / highPriorEligible_m[𝒞] (b F x) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(x) ∧ b ∈ x ∧ ∃ i, rd_entry0_sat_l(i,x,F)⟫

set_predicate HighFailureBound / highFailureBound_m[𝒞] (ω T γ b F η) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(η) ∧ b ∈ η ∧
    ∀ x, HighPriorEligible(b,F,x) →
      ∃ ν V, HighJointFailureAt(ω,T,γ,x,ν,V) ∧ ν ∈ η⟫

set_predicate HighFailureStep / highFailureStep_m[𝒞] (ω T γ b F η) in M using I :=
  ⟪HighFailureBound(ω,T,γ,b,F,η) ∧ ∀ t ∈ η, ¬ HighFailureBound(ω,T,γ,b,F,t)⟫

noncomputable def highFailureOperator (𝒞 : OrderedPairConvention) : BinarySchema 4 :=
  {code := closedₛ highFailureStep_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

noncomputable def highFailureEnv (ω T γ b : M.Domain) : Env M 4 :=
  quadruple M b γ T ω

theorem highFailureOperator_denote (hE : Extensional M) (ρ : Env M 4) :
    (highFailureOperator 𝒞).denote ρ = HighFailureStep I (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) := by
  funext F η
  apply propext
  simp only [schema_read,highFailureOperator]
  exact highFailureStep_sat_l I hE ((ρ.push F).push η) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

section
variable (hE : Extensional M)
set_predicate HighFailureRecursion / highFailureRecursion_m[𝒞] (ω T γ b i η) in M using I, hE,
    (highFailureOperator 𝒞), (fun v : Fin 4 → M.Domain => HighFailureStep I (v 3) (v 2) (v 1) (v 0)),
    (highFailureOperator_denote I hE) :=
  ⟪Formula.satisfies_recursion_read_l(rowₛ[b,γ,T,ω], i, η)⟫
end

/-- Existential collection of failure heights, then union of successor
ordinals, gives a strict upper bound for every eligible prior value. -/
theorem highFailureBound_exists {ω T γ b F d : M.Domain}
    (failure : HighFailureFrom J ω T γ b) (fn : M.IsSetFunction J F) (dom : M.IsDomainOf J d F) :
    ∃ η, HighFailureBound J ω T γ b F η := by
  obtainₛ R,hR := ⟪ranₛ(F)⟫ using J via fn,dom
  obtainₛ D,hD := ⟪x ∈ R | Formula.satisfies_isOrdinal_iff(x) ∧ b ∈ x⟫
  have only : ∀ x, M.mem x D →
      ∃ t, M.IsOrdinal t ∧ ∃ ν V, HighJointFailureAt J ω T γ x ν V ∧ M.mem ν t := by
    intro x hx
    obtain ⟨ν,V,hν⟩ := failure.2.2 x ((hD x).mp hx).2.1 ((hD x).mp hx).2.2
    obtainₛ t,ht := ⟪succₛ(ν)⟫
    exact ⟨t,KP.successor_isOrdinal (ZF.modelsKP z) hν.2.1.1 ht,ν,V,hν,ht.predecessor_mem⟩
  obtainₛ (via [only]) L,hL := ⟪∀ x ∈ D, ∃ t ∈ L, Formula.satisfies_isOrdinal_iff(t) ∧
    ∃ ν V, HighJointFailureAt(ω,T,γ,x,ν,V) ∧ ν ∈ t⟫ using J
  obtainₛ E,hE := ⟪t ∈ L | Formula.satisfies_isOrdinal_iff(t)⟫
  obtainₛ e,he := ⟪⋃E⟫
  have oe := Structure.IsOrdinal.of_union (ZF.modelsKP z) he (fun t ht => ((hE t).mp ht).2)
  obtainₛ p,hp := ⟪{b,e}⟫
  obtainₛ u,hu := ⟪⋃p⟫
  have ou := Structure.IsOrdinal.of_union (ZF.modelsKP z) hu (fun t ht =>
    ((hp t).mp ht).elim (fun h => h.symm ▸ failure.2.1) (fun h => h.symm ▸ oe))
  obtainₛ η,hη := ⟪succₛ(u)⟫
  have oη := KP.successor_isOrdinal (ZF.modelsKP z) ou hη
  have lower (x : M.Domain) (ox : M.IsOrdinal x) (sub : M.MemberSubset x u) : M.mem x η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ox ou with eq | lt | gt
    · exact eq.symm ▸ hη.predecessor_mem
    · exact (hη x).mpr (.inl lt)
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) u (sub u gt)).elim
  refine ⟨η,oη,lower b failure.2.1 (fun x hx => (hu x).mpr ⟨b,(hp b).mpr (.inl rfl),hx⟩),?_⟩
  intro x hx
  obtain ⟨ox,bx,i,edge⟩ := hx
  have xD := (hD x).mpr ⟨(hR x).mpr ⟨i,edge⟩,ox,bx⟩
  obtain ⟨t,ht,ot,ν,V,fail,νt⟩ := hL x xD
  have νe := (he ν).mpr ⟨t,(hE t).mpr ⟨ht,ot⟩,νt⟩
  have νu := (hu ν).mpr ⟨e,(hp e).mpr (.inr rfl),νe⟩
  exact ⟨ν,V,fail,(hη ν).mpr (.inl νu)⟩

/-- Leastness makes the failure-step operator a total class function on
all internal transfinite sequences. -/
theorem highFailureStep_total {ω T γ b : M.Domain}
    (failure : HighFailureFrom J ω T γ b) :
    M.IsClassFunctionOnTransfiniteSequences J (HighFailureStep J ω T γ b) := by
  intro F hF
  obtain ⟨d,seq⟩ := hF
  obtain ⟨u,hu⟩ := highFailureBound_exists z (F := F) failure seq.2.1 seq.2.2
  have ou := hu.1
  obtainₛ a,ha := ⟪succₛ(u)⟫
  have oa := KP.successor_isOrdinal (ZF.modelsKP z) ou ha
  obtainₛ D,hD := ⟪t ∈ a | HighFailureBound(ω,T,γ,b,F,t)⟫ using J
  obtain ⟨η,hη,least⟩ := oa.least_eq_l z.1 (fun x hx => ((hD x).mp hx).1)
    ⟨u,(hD u).mpr ⟨ha.predecessor_mem,hu⟩⟩
  have ηa := ((hD η).mp hη).1
  have bη := ((hD η).mp hη).2
  have hleast : ∀ t, M.mem t η → ¬ HighFailureBound J ω T γ b F t := by
    intro t ht h
    rcases least t ((hD t).mpr ⟨oa.transitive η ηa t ht,h⟩) with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η (eq.symm ▸ ht)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η ((oa.mem ηa).transitive t ht η lt)
  refine ⟨η,⟨bη,hleast⟩,?_⟩
  intro other h
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) h.1.1 bη.1 with eq | lt | gt
  · exact eq
  · exact (hleast other lt h.1).elim
  · exact (h.2 η gt bη).elim

theorem highFailureRecursion_exists {ω T γ b i : M.Domain}
    (fail : HighFailureFrom J ω T γ b) (oi : M.IsOrdinal i) :
    ∃ η, HighFailureRecursion J ω T γ b i η := by
  let env := highFailureEnv (M := M) ω T γ b
  have read := highFailureOperator_denote J z.1 env
  have total : M.IsClassFunctionOnTransfiniteSequences J ((highFailureOperator kpair_convention_l).denote env) := by
    rw [read]
    exact highFailureStep_total z fail
  obtain ⟨η,hη⟩ := ZF.recursionValue_exists z J env (highFailureOperator kpair_convention_l) total oi
  rw [read] at hη
  exact ⟨η,hη⟩

/-- If the recursion at a later index has value η', then its bound
contains a genuine failure of the value η at any earlier index. This
uses uniqueness of real internal recursion, not external monotonicity. -/
theorem highFailureRecursion_catches_prior {ω T γ b i i' η η' : M.Domain}
    (fail : HighFailureFrom J ω T γ b) (ii' : M.mem i i')
    (hη : HighFailureRecursion J ω T γ b i η)
    (hη' : HighFailureRecursion J ω T γ b i' η') :
    ∃ ν V, HighJointFailureAt J ω T γ η ν V ∧ M.mem ν η' := by
  let env := highFailureEnv (M := M) ω T γ b
  have read := highFailureOperator_denote J z.1 env
  have total : M.IsClassFunctionOnTransfiniteSequences J ((highFailureOperator kpair_convention_l).denote env) := by
    rw [read]
    exact highFailureStep_total z fail
  obtain ⟨F,seq,current⟩ := hη'
  obtain ⟨v,iv⟩ := (seq.1.2.2 i).mp ii'
  have earlier := seq.recursionValue_of_pairMember ii' iv
  have ea : η = v := ZF.recursionValue_unique z J env (highFailureOperator kpair_convention_l) total
    (by rw [read]; exact hη) (by rw [read]; exact earlier)
  have hstep : HighFailureStep J ω T γ b F η' := current
  obtain ⟨G,_,old⟩ := hη
  exact hstep.1.2.2 η ⟨old.1.1,old.1.2.1,i,ea.symm ▸ iv⟩


noncomputable abbrev highLeastBadFormula : Formula 1 4 :=
  highLeastFailureFrom_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
noncomputable abbrev highFailureRecFormula : Formula 1 6 :=
  highFailureRecursion_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

/-- Lexicographically least bad γ and lower cutoff b, obtained by two
bounded ordinal Separations rather than a class choice. -/
theorem highLeastFailure_exists {ω T : M.Domain}
    (h : ∃ γ b, HighFailureFrom J ω T γ b) :
    ∃ γ b, HighLeastFailureFrom J ω T γ b := by
  obtain ⟨γ₀,b₀,f₀⟩ := h
  obtainₛ a,ha := ⟪succₛ(γ₀)⟫
  have oa := KP.successor_isOrdinal (ZF.modelsKP z) f₀.1 ha
  obtainₛ S,hS := ⟪γ ∈ a | ∃ b, HighFailureFrom(ω,T,γ,b)⟫ using J
  obtain ⟨γ,hγ,gmin⟩ := oa.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨γ₀,(hS γ₀).mpr ⟨ha.predecessor_mem,b₀,f₀⟩⟩
  obtain ⟨γa,b₁,f₁⟩ := (hS γ).mp hγ
  obtainₛ d,hd := ⟪succₛ(b₁)⟫
  have od := KP.successor_isOrdinal (ZF.modelsKP z) f₁.2.1 hd
  obtainₛ D,hD := ⟪b ∈ d | HighFailureFrom(ω,T,γ,b)⟫ using J
  obtain ⟨b,hb,bmin⟩ := od.least_eq_l z.1 (fun x hx => ((hD x).mp hx).1)
    ⟨b₁,(hD b₁).mpr ⟨hd.predecessor_mem,f₁⟩⟩
  have ba := ((hD b).mp hb).1
  refine ⟨γ,b,((hD b).mp hb).2,?_ ,?_⟩
  · intro x hx ⟨t,ft⟩
    rcases gmin x ((hS x).mpr ⟨oa.transitive γ γa x hx,t,ft⟩) with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) γ (eq.symm ▸ hx)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) γ ((oa.mem γa).transitive x hx γ lt)
  · intro x hx fx
    rcases bmin x ((hD x).mpr ⟨od.transitive b ba x hx,fx⟩) with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ hx)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((od.mem ba).transitive x hx b lt)

theorem highLeastFailure_unique {ω T γ b γ' b' : M.Domain}
    (f : HighLeastFailureFrom J ω T γ b) (f' : HighLeastFailureFrom J ω T γ' b') :
    γ = γ' ∧ b = b' := by
  have eq : γ = γ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) f.1.1 f'.1.1 with eq | lt | gt
    · exact eq
    · exact (f'.2.1 γ lt ⟨b,f.1⟩).elim
    · exact (f.2.1 γ' gt ⟨b',f'.1⟩).elim
  subst γ'
  refine ⟨rfl,?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) f.1.2.1 f'.1.2.1 with eq | lt | gt
  · exact eq
  · exact (f'.2.2 b lt f.1).elim
  · exact (f.2.2 b' gt f'.1).elim


noncomputable abbrev highSmallWitnessFormula : Formula 1 6 :=
  highSmallRankWitness_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

/-- The actual high map produces the pointwise-fixed small source in
the higher target, then reflects it back to the original target. -/
theorem high_small_good_from_high
    {ω α H c R e k k' T γ θ θ' ν V : M.Domain}
    (hw : M.IsOmega ω) (hH : V_d J α H) (hl : M.IsLimitOrdinal α)
    (src : Smem_d J c H R) (map : Smap_d J ω c c H H e)
    (crit : Rd_entry_d k k' e) (klim : M.IsLimitOrdinal k)
    (ωk : M.mem ω k) (Tk : M.mem T k) (fixed : ∀ x, M.mem x k → Rd_entry_d x x e)
    (hV : V_d J ν V) (vl : M.IsLimitOrdinal ν) (να : M.mem ν α)
    (γV : M.mem γ V) (TV : M.mem T V) (ωV : M.mem ω V)
    (θedge : Rd_entry_d θ θ' e) (rise : M.mem ν θ')
    (γedge : Rd_entry_d γ γ e)
    (rs : Lr_reflect_d (satFormula : Formula 1 4) H)
    (rm : Lr_reflect_d (smemFormula : Formula 1 3) H)
    (rr : Lr_reflect_d (rankFormula : Formula 1 2) H)
    (rd : Lr_reflect_d (highSmallWitnessFormula : Formula 1 6) H) :
    ∀ A, M.mem A V → HighSmallRankWitness J ω T θ V γ A := by
  have tr := v_transitive_l J hH
  have tv := v_transitive_l J hV
  obtain ⟨ν',_,nedge⟩ := map.1.1.2.2 ν (ZF.v_ordinal_mem_l J z hH να)
  obtain ⟨W,_,vedge⟩ := map.1.1.2.2 V (ZF.v_mem_l J z hV hH να)
  obtain ⟨c₀,d₀,R₀,T₀,j,hW,m₀,m₁,jmap,read⟩ := restrict_rank_of_reflected_satisfaction z hw hH hl
    src map crit klim ωk fixed hV ⟨ω,ωV⟩ nedge vedge rs rm rr
  have jγ := (read γ γ).mpr ⟨γV,γedge⟩
  have jT := (read T T).mpr ⟨TV,fixed T Tk⟩
  intro A hA
  obtain ⟨A',_,aedge⟩ := map.1.1.2.2 A (tr V (map.1.1.input_mem_of_pairMember vedge) A hA)
  have witness : HighSmallRankWitness J ω T θ' W γ A' :=
    ⟨ν,V,c₀,d₀,R₀,T₀,j,A,rise,hV,vl,m₀,m₁,jmap,jγ,(read A A').mpr ⟨hA,aedge⟩,jT,
      fun t tT => (read t t).mpr ⟨tv T TV t tT,fixed t (klim.1.transitive T Tk t tT)⟩⟩
  let env (th X p : M.Domain) : Env M 6 :=
    ⟨Fin.cases ω (Fin.cases T (Fin.cases th (Fin.cases X (Fin.cases γ (fun _ => p))))),fun _ => ω⟩
  have transfer := graph_reflected_transfer z hw tr src map highSmallWitnessFormula (by decide) rd
    (env θ V A) (env θ' W A')
    (Fin.cases (fixed ω ωk) (Fin.cases (fixed T Tk)
      (Fin.cases θedge (Fin.cases vedge (Fin.cases γedge (fun _ => aedge))))))
  rw [highSmallRankWitness_sat_l J z.1,highSmallRankWitness_sat_l J z.1] at transfer
  exact transfer.mpr witness

/-- No unbounded failure of high pointwise-fixed small sources is
possible for any prescribed T below the rank Berkeley cardinal.
The critical point is chosen above T and the least bad parameters
are fixed by genuine finite-formula reflection. -/
theorem no_highFailure_of_rankBerkeley
    {ω lam T : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (Tl : M.mem T lam) : ¬ ∃ γ b, HighFailureFrom J ω T γ b := by
  intro h
  obtain ⟨γ,b,least⟩ := highLeastFailure_exists z h
  have fail := least.1
  have vals : ∀ i, M.mem i lam → ∃ η, HighFailureRecursion J ω T γ b i η :=
    fun i hi => highFailureRecursion_exists z fail (rb.1.mem hi)
  obtainₛ (via [vals]) D,hD := ⟪∀ i ∈ lam, ∃ η ∈ D, HighFailureRecursion(ω,T,γ,b,i,η)⟫ using J
  obtainₛ U₁,hU₁ := ⟪{lam,T}⟫
  obtainₛ U₂,hU₂ := ⟪{ω,D}⟫
  obtainₛ U₃,hU₃ := ⟪{γ,b}⟫
  obtainₛ U₄,hU₄ := ⟪{U₁,U₂}⟫
  obtainₛ P,hP := ⟪{U₃,U₄}⟫
  let ps : Lr_formula := ⟨4,satFormula,by decide⟩
  let pm : Lr_formula := ⟨3,smemFormula,by decide⟩
  let pr : Lr_formula := ⟨2,rankFormula,by decide⟩
  let pd : Lr_formula := ⟨6,highSmallWitnessFormula,by decide⟩
  have badClosed : highLeastBadFormula.FreeClosed := highLeastFailureFrom_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) rfl rfl rfl rfl
  let pb : Lr_formula := ⟨4,highLeastBadFormula,badClosed⟩
  have recClosed : highFailureRecFormula.FreeClosed := highFailureRecursion_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) rfl rfl rfl rfl rfl rfl
  let pf : Lr_formula := ⟨6,highFailureRecFormula,recClosed⟩
  obtain ⟨α,H,hH,hl,pH,ref⟩ := ZF.lr_finite_l J z [ps,pm,pr,pd,pb,pf] P
  have tr := v_transitive_l J hH
  have u3H := tr P pH U₃ ((hP U₃).mpr (.inl rfl))
  have u4H := tr P pH U₄ ((hP U₄).mpr (.inr rfl))
  have u1H := tr U₄ u4H U₁ ((hU₄ U₁).mpr (.inl rfl))
  have u2H := tr U₄ u4H U₂ ((hU₄ U₂).mpr (.inr rfl))
  have lH := tr U₁ u1H lam ((hU₁ lam).mpr (.inl rfl))
  have dH := tr U₂ u2H D ((hU₂ D).mpr (.inr rfl))
  have γH := tr U₃ u3H γ ((hU₃ γ).mpr (.inl rfl))
  have bH := tr U₃ u3H b ((hU₃ b).mpr (.inr rfl))
  have mx : ∃ i, M.mem i lam ∧ (ω = i ∨ M.mem ω i) ∧ (T = i ∨ M.mem T i) := by
    rcases rb.1.compare_eq_l z.1 rb.2.1 Tl with eq | lt | gt
    · exact ⟨T,Tl,.inl eq,.inl rfl⟩
    · exact ⟨T,Tl,.inr lt,.inl rfl⟩
    · exact ⟨ω,rb.2.1,.inl rfl,.inr gt⟩
  obtain ⟨i,il,wi,Ti⟩ := mx
  obtain ⟨c,R,e,k,k',src,map,ik,klam,crit,moved,ok,fixed⟩ := rb.2.2 i il α H
    (ZF.v_ordinal_height_l z hH rb.1 lH) hH
  have ωk := wi.elim (fun eq => eq.symm ▸ ik) (fun h => ok.transitive i ik ω h)
  have Tk := Ti.elim (fun eq => eq.symm ▸ ik) (fun h => ok.transitive i ik T h)
  have klim := critical_limit z hw tr src map ok ⟨ω,ωk⟩ crit moved fixed
  obtain ⟨γ',_,gγ⟩ := map.1.1.2.2 γ γH
  obtain ⟨b',_,gb⟩ := map.1.1.2.2 b bH
  have badmove := graph_reflected_transfer z hw tr src map highLeastBadFormula badClosed (ref pb (by simp))
    (quadruple M ω T γ b) (quadruple M ω T γ' b')
    (Fin.cases (fixed ω ωk) (Fin.cases (fixed T Tk) (Fin.cases gγ (Fin.cases gb (fun i => Fin.elim0 i)))))
  rw [highLeastFailureFrom_sat_l J z.1,highLeastFailureFrom_sat_l J z.1] at badmove
  obtain ⟨eg,eb⟩ := highLeastFailure_unique z least (badmove.mp least)
  have γfix : Rd_entry_d γ γ e := eg.symm ▸ gγ
  have bfix : Rd_entry_d b b e := eb.symm ▸ gb
  obtain ⟨θ,hθD,hθ⟩ := hD k klam
  obtain ⟨θ',_,θedge⟩ := map.1.1.2.2 θ (tr D dH θ hθD)
  let env (i th : M.Domain) : Env M 6 :=
    ⟨Fin.cases ω (Fin.cases T (Fin.cases γ (Fin.cases b (Fin.cases i (fun _ => th))))),fun _ => ω⟩
  have recmove := graph_reflected_transfer z hw tr src map highFailureRecFormula recClosed (ref pf (by simp))
    (env k θ) (env k' θ')
    (Fin.cases (fixed ω ωk) (Fin.cases (fixed T Tk) (Fin.cases γfix (Fin.cases bfix (Fin.cases crit (fun _ => θedge))))))
  rw [highFailureRecursion_sat_l J z.1,highFailureRecursion_sat_l J z.1] at recmove
  obtain ⟨ν,V,bad,rise⟩ := highFailureRecursion_catches_prior z fail moved hθ (recmove.mp hθ)
  have νH := tr θ' (map.1.1.output_mem_of_pairMember θedge) ν rise
  have να := ZF.v_ordinal_height_l z hH bad.2.1.1 νH
  exact bad.2.2.2.2.2.2 (high_small_good_from_high z hw hH hl src map crit klim ωk Tk fixed
    bad.2.2.1 bad.2.1 να bad.2.2.2.2.1 bad.2.2.2.2.2.1 bad.2.2.2.1
    θedge rise γfix (ref ps (by simp)) (ref pm (by simp)) (ref pr (by simp)) (ref pd (by simp)))

#print axioms no_highFailure_of_rankBerkeley

set_predicate HighSmallSourceBound / highSmallSourceBound_m[𝒞] (ω T θ) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ T ∈ θ ∧ ω ∈ θ ∧
    ∀ α V, θ ∈ α → Formula.satisfies_isLimitOrdinal_iff(α) → v_sat_l(α,V) →
      ∀ A ∈ V, HighSmallRankWitness(ω,T,θ,V,ω,A)⟫

/-- A uniform small-source threshold for every prescribed T<λ.
Unlike a full strengthening of every ASC cardinal, this is precisely
the simultaneous ordinal-bound statement needed to use one fixed
Hartogs cutoff for all higher completeness degrees below λ. -/
theorem uniform_highSmallSourceBound
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧ ∀ T, M.mem T lam →
      ∃ θ, M.mem θ b ∧ HighSmallSourceBound J ω T θ := by
  have each (T : M.Domain) (Tl : M.mem T lam) : ∃ θ, HighSmallSourceBound J ω T θ := by
    apply Classical.byContradiction
    intro no
    apply no_highFailure_of_rankBerkeley z hw rb Tl
    refine ⟨ω,lam,hw.isOrdinal (ZF.modelsKP z),rb.1,fun θ ot lt => ?_⟩
    apply Classical.byContradiction
    intro nofail
    apply no
    have Tθ := ot.transitive lam lt T Tl
    have wθ := ot.transitive lam lt ω rb.2.1
    refine ⟨θ,ot,Tθ,wθ,fun α V θa lv rv => ?_⟩
    apply Classical.byContradiction
    intro h
    apply nofail
    have wV := ZF.v_ordinal_mem_l J z rv (lv.1.transitive θ θa ω wθ)
    have TV := ZF.v_ordinal_mem_l J z rv (lv.1.transitive θ θa T Tθ)
    exact ⟨α,V,θa,lv,rv,wV,wV,TV,h⟩
  obtainₛ (via [each]) D,hD := ⟪∀ T ∈ lam, ∃ θ ∈ D, HighSmallSourceBound(ω,T,θ)⟫ using J
  obtainₛ E,hE := ⟪θ ∈ D | Formula.satisfies_isOrdinal_iff(θ)⟫
  obtain ⟨b,ob,lb,upper⟩ := ordinal_member_bound z rb.1 E
  exact ⟨b,ob,lb,fun T Tl => by
    obtain ⟨θ,θD,hθ⟩ := hD T Tl
    exact ⟨θ,upper θ ((hE θ).mpr ⟨θD,hθ.1⟩) hθ.1,hθ⟩⟩

#print axioms uniform_highSmallSourceBound
end Goldberg.Internal
