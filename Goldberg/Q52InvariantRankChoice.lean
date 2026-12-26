import Goldberg.Q52InvariantSeed

/-! The least inner trace-reflecting rank is first-order definable
from its carrier and the internal ω. This allows a higher map that
fixes the carrier to fix the actual chosen inner rank as well. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

noncomputable abbrev traceRelativeFormulaFor (𝒞 : OrderedPairConvention) : Formula 1 3 :=
  lr_rel_m (q52ExactTraceFilter_m (𝒞 := 𝒞) (.bound 0) (.bound 1)) .newest (fun i => .bound i.succ)

theorem traceRelativeFormulaFor_closed (𝒞 : OrderedPairConvention) : (traceRelativeFormulaFor 𝒞).FreeClosed :=
  lr_rel_closed_l _ (q52ExactTraceFilter_m_freeClosed 𝒞 (.bound 0) (.bound 1) rfl rfl)
    .newest (fun i => .bound i.succ) rfl (fun _ => rfl)

noncomputable abbrev traceRelativeFormula := traceRelativeFormulaFor kpair_convention_l
theorem traceRelativeFormula_closed : traceRelativeFormula.FreeClosed :=
  traceRelativeFormulaFor_closed kpair_convention_l

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52TraceReflects / q52TraceReflects_m[𝒞] (V) in M using I,
    (3 : Nat), (traceRelativeFormulaFor 𝒞), (traceRelativeFormulaFor_closed 𝒞) :=
  ⟪∀ δ ∈ V, ∀ F ∈ V, Q52ExactTraceFilter(δ,F) ↔
    Formula.satisfies_bind_closed_l[⟨traceRelativeFormulaFor 𝒞,traceRelativeFormulaFor_closed 𝒞⟩] (V,rowₛ[V,δ,F])⟫
end

theorem traceReflects_iff {V : M.Domain} :
    Q52TraceReflects J V ↔ Lr_reflect_d q52TraceFormula V := by
  constructor
  · intro h ρ hv
    have H := h (ρ.bound 0) (hv 0) (ρ.bound 1) (hv 1)
    have left : Formula.satisfies ρ q52TraceFormula ↔ Q52ExactTraceFilter J (ρ.bound 0) (ρ.bound 1) :=
      q52ExactTraceFilter_sat_l J z.1 ρ (.bound 0) (.bound 1)
    refine left.trans (H.trans ?_)
    apply Formula.closed_env_l traceRelativeFormula traceRelativeFormula_closed
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
  · intro h δ dv F fv
    let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => F),fun _ => V⟩
    have H := h ρ (Fin.cases dv (Fin.cases fv (fun i => Fin.elim0 i)))
    have left : Formula.satisfies ρ q52TraceFormula ↔ Q52ExactTraceFilter J δ F :=
      q52ExactTraceFilter_sat_l J z.1 ρ (.bound 0) (.bound 1)
    refine left.symm.trans (H.trans ?_)
    apply Formula.closed_env_l traceRelativeFormula traceRelativeFormula_closed
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

set_predicate Q52WFTest / q52WFTest_m (δ ξ) in M :=
  ⟪∀ W, (∀ A ∈ W, A ⊆ δ) → KetReducedWf(δ,ξ,W) →
    ∀ η, Formula.satisfies_isOrdinal_iff(η) → KetReducedWf(δ,η,W)⟫

theorem q52WFTest_iff {δ ξ : M.Domain} :
    Q52WFTest (M := M) δ ξ ↔
      ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) → ReducedWellFoundedOn z δ ξ W →
        ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W := by
  exact ⟨fun h W s wf η oη => (ketReducedWf_iff z).mp (h W s ((ketReducedWf_iff z).mpr wf) η oη),
    fun h W s wf η oη => (ketReducedWf_iff z).mpr (h W s ((ketReducedWf_iff z).mp wf) η oη)⟩

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52GoodInnerRank / q52GoodInnerRank_m[𝒞] (ω δ α V) in M using I :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(α) ∧ v_sat_l(α,V) ∧ ω ∈ V ∧ δ ∈ V ∧
    Q52TraceReflects(V) ∧ ∃ ξ ∈ V, Formula.satisfies_isOrdinal_iff(ξ) ∧ Q52WFTest(δ,ξ)⟫
set_predicate Q52LeastInnerRank / q52LeastInnerRank_m[𝒞] (ω δ α V) in M using I :=
  ⟪Q52GoodInnerRank(ω,δ,α,V) ∧ ∀ a ∈ α, ¬ ∃ W, Q52GoodInnerRank(ω,δ,a,W)⟫
end
noncomputable abbrev q52LeastInnerRankFormula : Formula 1 4 :=
  q52LeastInnerRank_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)

/-- An actual least limit rank containing the carrier and a true
global well-foundedness test bound, and reflecting the exact trace
definition. The leastness is expressed by a fixed first-order formula. -/
theorem least_inner_trace_rank_exists {ω δ : M.Domain} (od : M.IsOrdinal δ) :
    ∃ α V, Q52LeastInnerRank J ω δ α V := by
  obtain ⟨ξ,oξ,_,test⟩ := uniform_reduced_wellfounded_test_bound z od
  obtainₛ P,pP := ⟪{ω,δ}⟫
  obtainₛ Q,qQ := ⟪{P,ξ}⟫
  obtain ⟨β,W,rW,lW,qW,ref⟩ := ZF.lr_reflect_l J z q52TraceFormula (by decide) Q
  have tr := v_transitive_l J rW
  have pW := tr Q qW P ((qQ P).mpr (.inl rfl))
  have good : Q52GoodInnerRank J ω δ β W :=
    ⟨lW,rW,tr P pW ω ((pP ω).mpr (.inl rfl)),tr P pW δ ((pP δ).mpr (.inr rfl)),
      (traceReflects_iff z).mpr ref,ξ,tr Q qW ξ ((qQ ξ).mpr (.inr rfl)),oξ,(q52WFTest_iff z).mpr test⟩
  obtainₛ a,hA := ⟪succₛ(β)⟫
  have oa := KP.successor_isOrdinal (ZF.modelsKP z) lW.1 hA
  obtainₛ S,hS := ⟪t ∈ a | ∃ V, Q52GoodInnerRank(ω,δ,t,V)⟫ using J
  obtain ⟨α,αS,min⟩ := oa.least_eq_l z.1 (fun t ts => ((hS t).mp ts).1)
    ⟨β,(hS β).mpr ⟨hA.predecessor_mem,W,good⟩⟩
  obtain ⟨αa,V,g⟩ := (hS α).mp αS
  refine ⟨α,V,g,fun t ta ⟨U,u⟩ => ?_⟩
  rcases min t ((hS t).mpr ⟨oa.transitive α αa t ta,U,u⟩) with eq | lt
  · exact KP.mem_irrefl_d (ZF.modelsKP z) α (eq.symm ▸ ta)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) α ((oa.mem αa).transitive t ta α lt)

theorem least_inner_trace_rank_unique {ω δ α β V W : M.Domain}
    (a : Q52LeastInnerRank J ω δ α V) (b : Q52LeastInnerRank J ω δ β W) :
    α = β ∧ V = W := by
  have eq : α = β := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) a.1.1.1 b.1.1.1 with eq | lt | gt
    · exact eq
    · exact (b.2 α lt ⟨V,a.1⟩).elim
    · exact (a.2 β gt ⟨W,b.1⟩).elim
  subst β
  exact ⟨rfl,ZF.v_unique_l J z a.1.2.1 b.1.2.1⟩

#print axioms traceReflects_iff
#print axioms least_inner_trace_rank_exists
#print axioms least_inner_trace_rank_unique
end Goldberg.Internal
