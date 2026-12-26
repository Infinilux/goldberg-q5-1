import Goldberg.Q52SparseClubCompleteness
import Goldberg.Q52ClosureJump

/-! Exact location of the sparse regular endpoints. This does not
force the first alternative (a regular ASC); it isolates the surviving
successor-of-singular alternative. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The genuine low rank-reflection property and the existence of
unbounded regular cardinals imply that its marker is a limit cardinal,
not merely a limit ordinal. No regularity of the marker is assumed. -/
theorem asc_marker_is_limit_cardinal_of_rankBerkeley
    {ω lam η : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (oe : M.IsOrdinal η)
    (asc : AlmostSupercompactLimit z ω η) :
    M.IsLimitCardinal J η := by
  have unbd := regulars_unbounded_below_asc_marker z hw rb oe asc
  refine ⟨⟨oe,?_⟩,fun a ae => ?_⟩
  · intro b be eq
    obtain ⟨r,br,re,rr⟩ := unbd b be
    obtain ⟨i,inj⟩ := ZF.exists_inclusionInjection z J (oe.transitive r re)
    obtain ⟨f,fb⟩ := eq.symm z J
    exact ZF.cardinal_not_le_member_l J z rr.1 br (ZF.exists_compositionInjection z J inj fb.1)
  · obtain ⟨r,ar,re,rr⟩ := unbd a ae
    exact ⟨r,re,rr.1,ar⟩

/-- The first regular at or above a sufficiently marked ASC is the
marker if regular, and its immediate cardinal successor otherwise.
The entire interval, not merely the measurable points, must be empty
of regular cardinals. -/
theorem first_regular_at_asc_exact_dichotomy
    {ω lam η μ : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (oe : M.IsOrdinal η)
    (we : M.mem ω η) (asc : AlmostSupercompactLimit z ω η)
    (reg : M.IsRegularCardinal J μ) (em : M.MemberSubset η μ)
    (gap : ∀ r, M.mem r μ → M.MemberSubset η r → ¬ M.IsRegularCardinal J r) :
    M.IsLimitCardinal J η ∧
      ((M.IsRegularCardinal J η ∧ μ = η) ∨
       (M.IsSingularCardinal J η ∧ M.IsCardinalSuccessor J μ η)) := by
  let kp := ZF.modelsKP z
  have limit := asc_marker_is_limit_cardinal_of_rankBerkeley z hw rb oe asc
  refine ⟨limit,?_⟩
  by_cases re : M.IsRegularCardinal J η
  · left
    refine ⟨re,?_⟩
    rcases KP.ordinal_trichotomy_l kp oe reg.1.1 with eq | lt | gt
    · exact eq.symm
    · exact (gap η lt (fun _ h => h) re).elim
    · exact (KP.mem_irrefl_d kp μ (em μ gt)).elim
  · right
    have inf : M.IsInfiniteCardinal J ω η :=
      ⟨limit.1,ZF.exists_inclusionInjection z J (oe.transitive ω we)⟩
    have lim := ZF.infiniteCardinal_isLimitOrdinal z J hw (ZF.omega_cardinal_l J z hw) inf
    obtain ⟨k,co⟩ := ZF.cofinality_exists_l J z lim
    obtain ⟨f,fc⟩ := lim.hasCofinalOrdinalSequence_self z J
    have ke : M.mem k η := by
      rcases co.2.2 η ⟨f,fc⟩ with eq | lt
      · exact (re (eq ▸ co)).elim
      · exact lt
    refine ⟨⟨limit.1,k,ke,co⟩,?_⟩
    obtain ⟨s,succ,_⟩ := ZF.cardinalSuccessor_existsUnique z J oe
    have sr := (asc_regular_or_successor_regular z hw we inf asc succ).resolve_left re
    have eμ : M.mem η μ := by
      rcases KP.ordinal_trichotomy_l kp oe reg.1.1 with eq | lt | gt
      · exact (re (eq.symm ▸ reg)).elim
      · exact lt
      · exact (KP.mem_irrefl_d kp μ (em μ gt)).elim
    rcases succ.2.2 μ reg.1 eμ with eq | lt
    · exact eq ▸ succ
    · exact (gap s lt (succ.1.1.transitive η succ.2.1) sr).elim

/-- Actual unbounded dichotomy under ordinary rank Berkeley, using
the independently established full ordinary-club completeness and
sparse-regular theorem. In the singular case the carrier really is
the immediate cardinal successor of that ASC, not an unspecified
larger regular cardinal. -/
theorem rankBerkeley_unbounded_complete_club_exact_dichotomy
    {ω lam b : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ η μ, M.mem b η ∧ M.IsLimitCardinal J η ∧ AlmostSupercompactLimit z ω η ∧
      M.MemberSubset η μ ∧ M.IsRegularCardinal J μ ∧
      (∃ D, StratumNormalMeasure J μ D) ∧
      ((M.IsRegularCardinal J η ∧ μ = η) ∨
       (M.IsSingularCardinal J η ∧ M.IsCardinalSuccessor J μ η)) ∧
      (∀ F, Oc_club_filter_d μ F → OrdComplete z μ F) := by
  obtainₛ S,s := ⟪{ω,ω}⟫
  obtain ⟨q,oq,bq,up⟩ := ordinal_member_bound z ob S
  have wq := up ω ((s ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  obtain ⟨η,μ,qe,oe,asc,em,reg,nm,gap,comp⟩ :=
    rankBerkeley_unbounded_complete_ordinary_club_filter z hw rb oq
  have we := oe.transitive q qe ω wq
  obtain ⟨limit,loc⟩ := first_regular_at_asc_exact_dichotomy z hw rb oe we asc reg em gap
  exact ⟨η,μ,oe.transitive q qe b bq,limit,asc,em,reg,nm,loc,comp⟩

/-- If the high regular-limit alternative is absent, the construction
does not break down: it supplies unboundedly many immediate successors
of singular ASC limit cardinals, all with full ordinary-club completeness
and a normal measure. No weak Mahloness follows just from this split. -/
theorem rankBerkeley_regular_limit_or_complete_singular_successors
    {ω lam : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) :
    (∀ b, M.IsOrdinal b → ∃ η, M.mem b η ∧ M.IsRegularCardinal J η ∧ M.IsLimitCardinal J η) ∨
    (∀ b, M.IsOrdinal b →
      ∃ η μ, M.mem b η ∧ M.IsLimitCardinal J η ∧ M.IsSingularCardinal J η ∧
        AlmostSupercompactLimit z ω η ∧ M.IsCardinalSuccessor J μ η ∧
        M.IsRegularCardinal J μ ∧ (∃ D, StratumNormalMeasure J μ D) ∧
        (∀ F, Oc_club_filter_d μ F → OrdComplete z μ F)) := by
  classical
  by_cases yes : ∀ b, M.IsOrdinal b → ∃ η, M.mem b η ∧ M.IsRegularCardinal J η ∧ M.IsLimitCardinal J η
  · exact .inl yes
  right
  obtain ⟨c,oc,bad⟩ : ∃ c, M.IsOrdinal c ∧
    ¬ ∃ η, M.mem c η ∧ M.IsRegularCardinal J η ∧ M.IsLimitCardinal J η := by
    apply Classical.byContradiction
    intro no
    apply yes
    intro c oc
    apply Classical.byContradiction
    intro bad
    exact no ⟨c,oc,bad⟩
  intro b ob
  obtainₛ S,s := ⟪{c,c}⟫
  obtain ⟨q,oq,bq,up⟩ := ordinal_member_bound z ob S
  have cq := up c ((s c).mpr (.inl rfl)) oc
  obtain ⟨η,μ,qe,limit,asc,_,reg,nm,loc,comp⟩ :=
    rankBerkeley_unbounded_complete_club_exact_dichotomy z hw rb oq
  rcases loc with ⟨re,_⟩ | ⟨sing,succ⟩
  · exact (bad ⟨η,limit.1.1.transitive q qe c cq,re,limit⟩).elim
  · exact ⟨η,μ,limit.1.1.transitive q qe b bq,limit,sing,asc,succ,reg,nm,comp⟩

#print axioms rankBerkeley_regular_limit_or_complete_singular_successors
#print axioms asc_marker_is_limit_cardinal_of_rankBerkeley
#print axioms first_regular_at_asc_exact_dichotomy
#print axioms rankBerkeley_unbounded_complete_club_exact_dichotomy
end Goldberg.Internal
