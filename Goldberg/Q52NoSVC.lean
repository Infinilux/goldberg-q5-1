import Goldberg.Q52InnerSuccessorGap
import Goldberg.Q52SingularSpectrumBarrier
import Goldberg.Q52SingularASCCollection

/-! Rank Berkeley is incompatible with the small violation of choice
principle. This derives the incompatibility inside the original ZF
model from the checked sample-filter obstruction, without invoking
an outer forcing that restores Choice. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate TaggedInitialInjection / taggedInitialInjection_m (μ η P w) in M :=
  ⟪∃ a ∈ μ, ∃ e ∈ P, KPair_d(w,a,e) ∧ fn0_sat_l(a,η,e) ∧
      ∀ i ∈ a, ∀ j ∈ a, ∀ x ∈ η,
        rd_entry0_sat_l(i,x,e) → rd_entry0_sat_l(j,x,e) →
        Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

/-- The exact global incompatibility. In particular, a ZF inner
model constructible from a single set base, which satisfies SVC,
cannot be a rank-Berkeley inner model just by adjoining that base
or a rank-truncated set of parameters. -/
theorem rankBerkeley_no_small_violation_of_choice
    {ω lam X : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) : ¬ SmallViolationOfChoice z X := by
  classical
  intro svc
  let kp := ZF.modelsKP z
  obtain ⟨c,oc,_,noRows⟩ := eventual_singular_asc_successor_no_small_row_pool z hw rb
  obtainₛ PX,px := ⟪𝒫(X)⟫
  obtain ⟨k,hk⟩ := ZF.exists_hartogsNumber z J PX
  obtainₛ B,br := ⟪{k,k}⟫
  obtain ⟨b,ob,cb,up⟩ := ordinal_member_bound z oc B
  have kb := up k ((br k).mpr (.inl rfl)) hk.1
  obtain ⟨γ,_,rγ⟩ := unbounded_regulars_of_rankBerkeley z hw rb b ob
  obtain ⟨η,μ,_,_,_,be,_,_,sing,asc,_,_,_,_,succ,reg,_,_⟩ :=
    singular_spectrum_fixed_points_at_every_regular_cofinality z hw rb rγ ob
  have ce := sing.1.1.transitive b be c cb
  have ke := sing.1.1.transitive b be k kb
  have km := reg.1.1.transitive η succ.2.1 k ke
  obtain ⟨_,reject⟩ := noRows η μ ce sing asc succ
  have small := boundedIndex_of_no_onto z Classical.em reg
    (no_onto_above_hartogs z px hk reg.1.1 km)
  obtainₛ D,dd := ⟪μ × η⟫ using J
  obtainₛ P,pP := ⟪𝒫(D)⟫
  obtainₛ T,tT := ⟪μ × P⟫ using J
  obtainₛ W,wr := ⟪w ∈ T | TaggedInitialInjection(μ,η,P,w)⟫
  have rows (w a e : M.Domain) (wW : M.mem w W) (we : KPair_d M w a e) :
      M.IsSetInjectionFromTo J e a η := by
    obtain ⟨_,a',am,e',eP,pr,fn,inj⟩ := (wr w).mp wW
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M we pr
    have ff := fn0_function_l kp fn
    exact ⟨ff,fun i j x ix jx => inj i (ff.input_mem_of_pairMember ix)
      j (ff.input_mem_of_pairMember jx) x (ff.output_mem_of_pairMember ix) ix jx⟩
  have hit (b : M.Domain) (bm : M.mem b μ) :
      ∃ a, M.mem a μ ∧ M.mem b a ∧
        ∃ w, M.mem w W ∧ ∃ e, KPair_d M w a e := by
    obtain ⟨a,am,ba⟩ := reg.isLimitOrdinal.2.2 b bm
    obtain ⟨e,ei⟩ := below_cardinal_successor_injects_predecessor z sing.1.1 succ am
    have eP := (pP e).mpr (fun p pe => by
      obtain ⟨i,x,ix⟩ := ei.1.1.1 p pe
      have ie : M.PairMember J i x e := ⟨p,ix,pe⟩
      exact (dd p).mpr ⟨i,reg.1.1.transitive a am i (ei.1.input_mem_of_pairMember ie),
        x,ei.1.output_mem_of_pairMember ie,ix⟩)
    obtain ⟨w,we⟩ := (J).total a e
    exact ⟨a,am,ba,w,(wr w).mpr ⟨(tT w).mpr ⟨a,am,e,eP,we⟩,a,am,e,eP,we,
      fn0_of_function_l kp ei.1,fun i _ j _ x _ ix jx => ei.2 i j x ix jx⟩,e,we⟩
  exact reject X W small (svc W) rows hit

#print axioms rankBerkeley_no_small_violation_of_choice
end Goldberg.Internal
