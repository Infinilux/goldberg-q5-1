import Goldberg.Q52SampleMeasure

/-! The exact smaller completeness degree of a genuinely incomplete
arbitrary-carrier ultrafilter. This is the proper-range refinement of the minimum
nonconstant-map argument; it does not require the original ultrafilter
to be normal or well-founded. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate DegreeNonconstantMap / degreeNonconstantMap_m (D U k) in M :=
  ⟪∃ f, fn0_sat_l(D,k,f) ∧ ¬ LargeConstant(U,f)⟫

/-- A failure of completeness at an actual ordinal `δ` yields a
strictly smaller true measurable degree `κ` at least the given `η`.
Moreover `κ` is the exact original degree, witnessed by a nonconstant
map of that range, not merely a bound on a projected measure. -/
theorem incomplete_ultra_has_proper_degree
    {ω η δ D U : M.Domain} (wη : M.mem ω η) (oη : M.IsOrdinal η)
    (oδ : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D U)
    (compl : OrdComplete z η U) (fail : ¬ OrdComplete z δ U) :
    ∃ κ W, M.mem κ δ ∧ M.MemberSubset η κ ∧ M.IsInfiniteCardinal J ω κ ∧
      OrdComplete z κ U ∧
      (∃ f, M.IsSetFunctionFromTo J f D κ ∧ ¬ LargeConstant (M := M) U f) ∧
      Maximal_d (ℳ := M) κ W ∧ OrdComplete z κ W ∧ Nonprincipal κ W := by
  let K := ZF.modelsKP z
  have witness : ∃ γ f, M.mem γ δ ∧ M.IsSetFunctionFromTo J f D γ ∧
      ¬ LargeConstant (M := M) U f := by
    apply Classical.byContradiction
    intro no
    apply fail
    refine ordinal_complete_of_large_constants z oδ ult (fun γ f γδ ff => ?_)
    apply Classical.byContradiction
    exact fun bad => no ⟨γ,f,γδ,ff,bad⟩
  obtain ⟨γ,g,γδ,gg,bad⟩ := witness
  obtainₛ B,hB := ⟪k ∈ δ | DegreeNonconstantMap(D,U,k)⟫ using J
  have γB := (hB γ).mpr ⟨γδ,g,fn0_of_function_l K gg,bad⟩
  obtain ⟨κ,κB,least⟩ := oδ.least_eq_l z.1 (fun i iB => ((hB i).mp iB).1) ⟨γ,γB⟩
  obtain ⟨κδ,f,f0,fnc⟩ := (hB κ).mp κB
  have oκ := oδ.mem κδ
  have ff := fn0_function_l K f0
  have sub : M.MemberSubset η κ := by
    rcases KP.ordinal_trichotomy_l K oη oκ with eq | lt | gt
    · exact eq ▸ (fun _ h => h)
    · exact oκ.transitive η lt
    · exact (fnc (large_constant_of_ordinal_complete z ult compl gt ff)).elim
  have smaller (ν : M.Domain) (νκ : M.mem ν κ) :
      ∀ h, M.IsSetFunctionFromTo J h D ν → LargeConstant (M := M) U h := by
    intro h hh
    apply Classical.byContradiction
    intro no
    have νB := (hB ν).mpr ⟨oδ.transitive κ κδ ν νκ,h,fn0_of_function_l K hh,no⟩
    rcases least ν νB with eq | lt
    · exact KP.mem_irrefl_d K κ (eq ▸ νκ)
    · exact KP.mem_irrefl_d K κ (oκ.transitive ν νκ κ lt)
  have κcard : M.IsCardinal J κ := by
    refine ⟨oκ,fun ν νκ ⟨h,hh⟩ => ?_⟩
    obtain ⟨l,ll,lr⟩ := ZF.exists_inverseBijectionWithPairs z J hh
    obtain ⟨g,gg,gr⟩ := ZF.exists_compositionFunction z J ff ll.1.1
    obtain ⟨A,AU,i,read⟩ := smaller ν νκ g gg
    obtain ⟨x,xA⟩ := ult.2.1 A AU
    obtain ⟨_,a,xa,ai⟩ := (gr x i).mp (read x xA)
    apply fnc
    refine ⟨A,AU,a,fun y yA => ?_⟩
    obtain ⟨_,b,yb,bi⟩ := (gr y i).mp (read y yA)
    exact (ll.1.2 b a i bi ai) ▸ yb
  have inf : M.IsInfiniteCardinal J ω κ :=
    ⟨κcard,ZF.exists_inclusionInjection z J (oκ.transitive ω (sub ω wη))⟩
  have compκ := ordinal_complete_of_large_constants z oκ ult (fun ν h hν hh => smaller ν hν h hh)
  obtain ⟨W,push,wult⟩ := fi_push_ultra_l J z ff ult
  refine ⟨κ,W,κδ,sub,inf,compκ,⟨f,ff,fnc⟩,wult,
    push_ordinal_complete z ff push ult.1 compκ,fun A b AW _ one => ?_⟩
  obtain ⟨_,L,LU,pre⟩ := (push A).mp AW
  exact fnc ⟨L,LU,b,fun x hx => by
    obtain ⟨y,yA,xy⟩ := (pre x).mp hx
    exact one y yA ▸ xy⟩

/-- The ordinal-carrier specialization retained for the sparse normal atom route. -/
theorem ordinal_incomplete_ultra_has_proper_degree
    {ω η δ U : M.Domain} (wη : M.mem ω η) (oη : M.IsOrdinal η)
    (oδ : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) δ U)
    (compl : OrdComplete z η U) (fail : ¬ OrdComplete z δ U) :
    ∃ κ W, M.mem κ δ ∧ M.MemberSubset η κ ∧ M.IsInfiniteCardinal J ω κ ∧
      OrdComplete z κ U ∧
      (∃ f, M.IsSetFunctionFromTo J f δ κ ∧ ¬ LargeConstant (M := M) U f) ∧
      Maximal_d (ℳ := M) κ W ∧ OrdComplete z κ W ∧ Nonprincipal κ W :=
  incomplete_ultra_has_proper_degree z wη oη oδ ult compl fail

/-- Full ordinal completeness upgrades weak bounded-value normality
to actual constant-value normality. We form a total internal function
on the original carrier, extending by a value of its bounded range. -/
theorem full_complete_weak_normal_is_normal
    {δ U : M.Domain} (ult : Maximal_d (ℳ := M) δ U)
    (comp : OrdComplete z δ U)
    (weak : ∀ S f, M.mem S U → M.IsSetFunctionFromTo J f S δ →
      (∀ a b, M.mem a S → M.PairMember J a b f → M.mem b a) →
      ∃ b H, M.mem b δ ∧ M.mem H U ∧ M.MemberSubset H S ∧
        ∀ x y, M.mem x H → M.PairMember J x y f → M.mem y b) :
    OrdNormal z δ U := by
  intro S f SU ff reg
  obtain ⟨b,H,bδ,HU,HS,bound⟩ := weak S f SU ff reg
  obtain ⟨x,xH⟩ := ult.2.1 H HU
  obtain ⟨i,_,xi⟩ := ff.2.2 x (HS x xH)
  have ib := bound x i xH xi
  obtainₛ g,gg,hg := ⟪x ∈ δ ↦ y ∈ b |
    (x ∈ H ∧ rd_entry0_sat_l(x,y,f)) ∨ (x ∉ H ∧ y = i)⟫ using J
  · intro y _
    rcases Classical.em (M.mem y H) with yH | nyH
    · obtain ⟨v,_,yv⟩ := ff.2.2 y (HS y yH)
      exact ⟨v,.inl ⟨yH,yv⟩⟩
    · exact ⟨i,.inr ⟨nyH,rfl⟩⟩
  · intro y _ a c ha hc
    rcases ha with ⟨yH,ya⟩ | ⟨nyH,ha⟩ <;> rcases hc with ⟨yH',yc⟩ | ⟨nyH',hc⟩
    · exact ff.1.2 y a c ya yc
    · exact (nyH' yH).elim
    · exact (nyH yH').elim
    · exact ha.trans hc.symm
  · intro y v _ h
    exact h.elim (fun h => bound y v h.1 h.2) (fun h => h.2.symm ▸ ib)
  obtain ⟨A,AU,v,read⟩ := large_constant_of_ordinal_complete z ult comp bδ gg
  obtain ⟨L,LU,lA,lH⟩ := ult.1.2.2.2 A H AU HU
  have fconst : ∀ t, M.mem t L → M.PairMember J t v f := by
    intro t tL
    exact ((((hg t v).mp (read t (lA t tL))).2).resolve_right (fun h => h.1 (lH t tL))).2
  obtain ⟨t,tL⟩ := ult.2.1 L LU
  exact ⟨v,L,ff.output_mem_of_pairMember (fconst t tL),LU,
    fun t tL => ⟨HS t (lH t tL),fconst t tL⟩⟩

#print axioms incomplete_ultra_has_proper_degree
#print axioms ordinal_incomplete_ultra_has_proper_degree
#print axioms full_complete_weak_normal_is_normal

end Goldberg.Internal
