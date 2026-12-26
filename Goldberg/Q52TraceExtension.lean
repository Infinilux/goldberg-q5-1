import Goldberg.Q52TraceFilter
import Goldberg.Q52WellorderedUltrafilters

/-! Fully well-founded ultrafilter extensions of the actual
ordinary-club/cofinality-tail filter. This preserves both requirements
on the *same* ordinal, but does not claim weak normality. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- At every sufficiently high regular δ, if the exact trace filter
is proper, it is actually epsilon-complete for one uniform threshold.
The canonical minimum thresholds from the individual basis
witnesses are bounded using regularity; no individual clubs are
chosen. -/
theorem trace_filter_complete_at_asc
    {ω ε δ F : M.Domain} (hw : M.IsOmega ω) (oe : M.IsOrdinal ε)
    (wε : M.mem ω ε) (asc : AlmostSupercompactLimit z ω ε)
    (reg : M.IsRegularCardinal J δ) (εδ : M.mem ε δ)
    (read : ∀ A, M.mem A F ↔ Q52TraceFilter J δ A) : OrdComplete z ε F := by
  intro γ g γε gg
  have γδ := reg.1.1.transitive ε εδ γ γε
  apply trace_filter_meet z reg γδ read _ gg
  intro W H clubW HH
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  have Hp : M.IsSetFunctionFromTo J H γ P := HH.mono_target_l J
    (fun B BW => (hP B).mpr ((clubW B).mp BW).1)
  exact ordinaryClub_etaComplete_of_asc z hw oe wε asc reg
    (reg.1.1.transitive ε εδ) hP γε Hp (fun i A iA =>
      ((clubW A).mp (HH.output_mem_of_pairMember iA)).2)

/-- Every sufficiently high proper actual trace filter has an
actual fully ordinal-well-founded countably complete ultrafilter
extension containing every ordinary club and all cofinality tails.
This is a uniform threshold obtained from rank Berkeley alone.
No hidden "normal" property is used. -/
theorem trace_filter_full_extension_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧ ∀ δ F,
      M.IsRegularCardinal J δ → M.mem ε δ →
      IsFilter_d (ℳ := M) δ F → Proper_d F →
      (∀ A, M.mem A F ↔ Q52TraceFilter J δ A) →
      ∃ U ν, M.SuccessorOf ν ω ∧ Maximal_d (ℳ := M) δ U ∧
        OrdComplete z ν U ∧ (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U) ∧
        M.MemberSubset F U ∧ (∀ C, Oc_club_d δ C → M.mem C U) ∧
        ∀ b, M.mem b δ → ∃ T, M.mem T U ∧
          ∀ a, M.mem a T ↔ M.mem a δ ∧ Q52TraceTail J b a := by
  obtain ⟨b,ob,lb,extensions⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,bε,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  have lε := oe.transitive b bε lam lb
  have wε := oe.transitive lam lε ω rb.2.1
  refine ⟨ε,oe,lε,fun δ F reg εδ fil proper read => ?_⟩
  have od := reg.1.1
  have wδ := od.transitive ε εδ ω wε
  have compl := trace_filter_complete_at_asc z hw oe wε asc reg εδ read
  obtain ⟨L,r,τ,ν,ord,oτ,equi,succ,all,ext⟩ := extensions δ ε od wδ oe bε
  obtain ⟨U,UL,FU⟩ := ext F fil proper compl
  obtain ⟨ult,uc,wf⟩ := all U UL
  obtain ⟨clubs,tails⟩ := trace_filter_contains z wδ reg read
  exact ⟨U,ν,succ,ult,uc,wf,FU,fun C cc => FU C (clubs C cc),
    fun b bδ => by
      obtain ⟨T,TF,hT⟩ := tails b bδ
      exact ⟨T,FU T TF,hT⟩⟩

#print axioms trace_filter_complete_at_asc
#print axioms trace_filter_full_extension_of_rankBerkeley
end Goldberg.Internal
