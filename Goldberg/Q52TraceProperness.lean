import Goldberg.Q52InvariantTraceExtension

/-! Exact domain-of-applicability audit for the trace extension:
properness is precisely unboundedness of the actual regular
cardinals below the regular carrier. In particular, a regular
successor cardinal cannot carry this proper trace. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The cofinality tails force true regular cardinals unbounded
below the carrier, whether or not an ultrafilter extension exists. -/
theorem proper_trace_regulars_unbounded {ω δ F : M.Domain}
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (proper : Proper_d F) (read : Q52ExactTraceFilter J δ F) :
    ∀ b, M.mem b δ → ∃ k, M.mem k δ ∧ M.mem b k ∧ M.IsRegularCardinal J k := by
  obtain ⟨_,tails⟩ := trace_filter_contains z wd reg read
  intro b bd
  obtain ⟨T,tf,tr⟩ := tails b bd
  obtain ⟨a,aT⟩ := proper T tf
  obtain ⟨ad,k,bk,cf⟩ := (tr a).mp aT
  obtain ⟨f,hf⟩ := cf.hasCofinalSequence
  have kd := (cf.minimal (hf.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq.symm ▸ ad) (fun ka => reg.1.1.transitive a ad k ka)
  exact ⟨k,kd,bk,cf.isRegularCardinal z J⟩

/-- Necessary and sufficient condition for the trace extension
theorem to apply on a fixed regular ordinal. -/
theorem proper_trace_iff_unbounded_regulars {ω δ : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ) :
    (∃ F, IsFilter_d (ℳ := M) δ F ∧ Proper_d F ∧ Q52ExactTraceFilter J δ F) ↔
      ∀ b, M.mem b δ → ∃ k, M.mem k δ ∧ M.mem b k ∧ M.IsRegularCardinal J k := by
  exact ⟨fun ⟨F,_,proper,read⟩ => proper_trace_regulars_unbounded z wd reg proper read,
    fun unbd => trace_filter_exists z hw wd reg unbd⟩

/-- No regular successor cardinal is a legitimate carrier of a
proper cofinality-tail trace filter. -/
theorem regular_successor_no_proper_trace {ω δ η F : M.Domain}
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (succ : M.IsCardinalSuccessor J δ η)
    (read : Q52ExactTraceFilter J δ F) :
    ¬ Proper_d F := by
  intro proper
  obtain ⟨k,kδ,ηk,rk⟩ := proper_trace_regulars_unbounded z wd reg proper read η succ.2.1
  rcases succ.2.2 k rk.isCardinal ηk with eq | lt
  · exact KP.mem_irrefl_d (ZF.modelsKP z) δ (eq ▸ kδ)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) δ (reg.1.1.transitive k kδ δ lt)

#print axioms proper_trace_iff_unbounded_regulars
#print axioms regular_successor_no_proper_trace
end Goldberg.Internal
