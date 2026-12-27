import Goldberg.Q52HighFineSource
import Goldberg.Q52ReducedPower
import Goldberg.Q52StratumColor

/-! Goldberg's fine source does not satisfy the small weak-class bound for
ordinal ultrafilters.  The projections on all coordinates are canonical
in the same internal ZF model. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate CutBdd / cutBdd_m (s μ b) in M :=
  ⟪∀ a ∈ μ, a ∈ s → a ∈ b⟫

private set_predicate CutValue / cutValue_m (C e μ s b) in M :=
  ⟪(s ∈ C ∧ b ∈ μ ∧ CutBdd(s,μ,b) ∧ ∀ t ∈ b, ¬ CutBdd(s,μ,t)) ∨
    (s ∉ C ∧ b = e)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate CutRow / cutRow_m[𝒞] (D C e μ f) in M using I :=
  ⟪fn0_sat_l(D,μ,f) ∧ ∀ s ∈ D, ∀ b, rd_entry0_sat_l(s,b,f) → CutValue(C,e,μ,s,b)⟫
end

/-- The ordinal used to test full ordinal WF works on every set, including
a nonwellorderable one: the candidate filters lie in P(P(D)). -/
theorem fine_source_wf_test_on_set (D : M.Domain) {t : M.Domain} (ot : M.IsOrdinal t) :
    ∃ ξ, M.IsOrdinal ξ ∧ ∀ U, (∀ A, M.mem A U → M.MemberSubset A D) →
      ReducedWellFoundedOn z D ξ U → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z D η U := by
  obtainₛ P,hP := ⟪𝒫(D)⟫
  obtainₛ Q,hQ := ⟪𝒫(P)⟫
  obtainₛ B,hB := ⟪U ∈ Q | ∃ η, Formula.satisfies_isOrdinal_iff(η) ∧ ¬ KetReducedWf(D,η,U)⟫ using J
  have vals (U : M.Domain) (UB : M.mem U B) :
      ∃ η, M.IsOrdinal η ∧ ¬ KetReducedWf (M := M) D η U := ((hB U).mp UB).2
  obtainₛ (via [vals]) C,hC := ⟪∀ U ∈ B, ∃ η ∈ C,
    Formula.satisfies_isOrdinal_iff(η) ∧ ¬ KetReducedWf(D,η,U)⟫ using J
  obtain ⟨ξ,oξ,_,upper⟩ := ordinal_member_bound z ot C
  refine ⟨ξ,oξ,fun U sub wf η oη => ?_⟩
  apply Classical.byContradiction
  intro no
  have UQ := (hQ U).mpr (fun A AU => (hP A).mpr (sub A AU))
  have UB := (hB U).mpr ⟨UQ,η,oη,fun h => no ((ketReducedWf_iff z).mp h)⟩
  obtain ⟨γ,γC,oγ,bad⟩ := hC U UB
  have γξ := upper γ γC oγ
  apply bad
  apply (ketReducedWf_iff z).mpr
  intro S sf ne
  exact wf S (fun f fs => (sf f fs).mono_target_l J (oξ.transitive γ γξ)) ne

private theorem fine_small_cut_bounded {s μ e P : M.Domain}
    (reg : M.IsRegularCardinal J μ) (em : M.mem e μ) (pow : M.IsPowerSetOf P s)
    (small : ¬ M.CardinalLessOrEqual J e P) :
    ∃ b, M.mem b μ ∧ CutBdd (M:=M) s μ b := by
  let kp := ZF.modelsKP z
  let om := reg.1.1
  let lm := reg.isLimitOrdinal
  obtainₛ L,hL := ⟪a ∈ μ | a ∈ s⟫
  apply Classical.byContradiction
  intro no
  have co : M.IsCofinalSubset L μ := by
    refine ⟨lm,fun a ha => ((hL a).mp ha).1,fun t => ⟨?_,fun ⟨v,hv,tv⟩ =>
      om.transitive v ((hL v).mp hv).1 t tv⟩⟩
    intro tm
    apply Classical.byContradiction
    intro fail
    obtain ⟨b,bm,tb⟩ := lm.2.2 t tm
    apply no
    refine ⟨b,bm,fun a am as' => ?_⟩
    rcases om.compare_eq_l z.1 am tm with eq|at'|ta
    · exact eq ▸ tb
    · exact (om.mem bm).transitive t tb a at'
    · exact (fail ⟨a,(hL a).mpr ⟨am,as'⟩,ta⟩).elim
  obtain ⟨f,cf,range⟩ := ZF.cofinal_subset_sequence_l J z reg co
  have ff := cf.isSetFunctionFromTo
  have fS : M.IsSetFunctionFromTo J f μ s := ⟨ff.1,ff.2.1,fun i im => by
    obtain ⟨a,_,ia⟩ := ff.2.2 i im
    exact ⟨a,((hL a).mp (range i a ia)).2,ia⟩⟩
  have fi : M.IsSetInjectionFromTo J f μ s := ⟨fS,fun i j a ia ja => by
    rcases om.compare_eq_l z.1 (ff.input_mem_of_pairMember ia) (ff.input_mem_of_pairMember ja) with eq|ij|ji
    · exact eq
    · exact (KP.mem_irrefl_d kp a (cf.2.1.2 i (ff.input_mem_of_pairMember ia)
        j (ff.input_mem_of_pairMember ja) ij a a ia ja)).elim
    · exact (KP.mem_irrefl_d kp a (cf.2.1.2 j (ff.input_mem_of_pairMember ja)
        i (ff.input_mem_of_pairMember ia) ji a a ja ia)).elim⟩
  obtainₛ k,kf,kr := ⟪a ∈ s ↦ A ∈ P | ∀ b, b ∈ A ↔ b = a⟫
  case total =>
    intro a _
    obtainₛ A,hA := ⟪{a,a}⟫
    exact ⟨A,fun b => (hA b).trans ⟨fun h => h.elim id id,Or.inl⟩⟩
  case unique => exact fun _ _ A B hA hB => z.1.eq_of_same_members A B (fun b => (hA b).trans (hB b).symm)
  case bound => exact fun a A aS hA => (pow A).mpr (fun b bA => (hA b).mp bA ▸ aS)
  have ki : M.IsSetInjectionFromTo J k s P := ⟨kf,fun a b A ea eb => by
    have ha := ((kr a A).mp ea).2
    have hb := ((kr b A).mp eb).2
    exact (hb a).mp ((ha a).mpr rfl)⟩
  obtain ⟨m,mi⟩ := ZF.exists_inclusionInjection z J (om.transitive e em)
  obtain ⟨n,ni⟩ := ZF.exists_compositionInjection z J mi fi
  exact small (ZF.exists_compositionInjection z J ni ki)

include z in
private theorem cut_value_unique {C e μ s a b : M.Domain}
    (om : M.IsOrdinal μ) (ha : CutValue (M:=M) C e μ s a)
    (hb : CutValue (M:=M) C e μ s b) : a = b := by
  rcases ha with ⟨hs,am,up,low⟩ | ⟨hs,ae⟩
  · rcases hb with ⟨_,bm,up',low'⟩ | ⟨ns,_⟩
    · rcases om.compare_eq_l z.1 am bm with eq|lt|gt
      · exact eq
      · exact (low' a lt up).elim
      · exact (low b gt up').elim
    · exact (ns hs).elim
  · rcases hb with ⟨h,_⟩ | ⟨_,eq⟩
    · exact (hs h).elim
    · exact (z.1.eq_of_same_members a e ae).trans (z.1.eq_of_same_members b e eq).symm

private theorem cut_row_exists {D C e μ : M.Domain}
    (reg : M.IsRegularCardinal J μ) (em : M.mem e μ)
    (small : ∀ s, M.mem s C → ∃ P, M.IsPowerSetOf P s ∧ ¬ M.CardinalLessOrEqual J e P) :
    ∃ f, CutRow (M:=M) D C e μ f := by
  have om := reg.1.1
  obtainₛ f,ff,fr := ⟪s ∈ D ↦ b ∈ μ | CutValue(C,e,μ,s,b)⟫ using J
  case total =>
    intro s _
    by_cases sc : M.mem s C
    · obtain ⟨P,pow,sm⟩ := small s sc
      obtain ⟨b,bm,up⟩ := fine_small_cut_bounded z reg em pow sm
      obtainₛ B,br := ⟪b ∈ μ | CutBdd(s,μ,b)⟫
      obtain ⟨a,aB,low⟩ := om.least_eq_l z.1 (fun x hx => ((br x).mp hx).1) ⟨b,(br b).mpr ⟨bm,up⟩⟩
      have am := ((br a).mp aB).1
      exact ⟨a,.inl ⟨sc,am,((br a).mp aB).2,fun t ta tu => by
        rcases low t ((br t).mpr ⟨om.transitive a am t ta,tu⟩) with eq|at'
        · exact KP.mem_irrefl_d (ZF.modelsKP z) a (eq.symm ▸ ta)
        · exact KP.mem_irrefl_d (ZF.modelsKP z) a ((om.mem am).transitive t ta a at')⟩⟩
    · exact ⟨e,.inr ⟨sc,fun _ => Iff.rfl⟩⟩
  case unique => exact fun _ _ _ _ a b => cut_value_unique z om a b
  case bound => exact fun _ b _ h => h.elim (fun p => p.2.1) (fun p => (z.1.eq_of_same_members b e p.2) ▸ em)
  exact ⟨f,fn0_of_function_l (ZF.modelsKP z) ff,fun s _ b sb => ((fr s b).mp sb).2⟩

include z in
private theorem cut_row_unique {D C e μ f g : M.Domain}
    (om : M.IsOrdinal μ) (hf : CutRow (M:=M) D C e μ f) (hg : CutRow (M:=M) D C e μ g) : f = g := by
  have ff := fn0_function_l (ZF.modelsKP z) hf.1
  have gf := fn0_function_l (ZF.modelsKP z) hg.1
  have cross {x y v : M.Domain} (xy : M.PairMember J x y f) (xv : M.PairMember J x v g) :
      y = v :=
    cut_value_unique z om (hf.2 x (ff.input_mem_of_pairMember xy) y xy)
      (hg.2 x (gf.input_mem_of_pairMember xv) v xv)
  apply ff.1.1.eq_of_pairMember_iff z.1 gf.1.1
  intro x y
  constructor
  · intro xy
    obtain ⟨v,_,xv⟩ := gf.2.2 x (ff.input_mem_of_pairMember xy)
    exact (cross xy xv).symm ▸ xv
  · intro xy
    obtain ⟨v,_,xv⟩ := ff.2.2 x (gf.input_mem_of_pairMember xy)
    exact (cross xv xy) ▸ xv

/-- A fine large cone forces the cut above any previously prescribed
ordinal; this does not require a simultaneous selection of cones. -/
private theorem cut_row_unbounded {δ D Y W C e μ f : M.Domain} (od : M.IsOrdinal δ)
    (mδ : M.mem μ δ) (pow : M.IsPowerSetOf Y δ)
    (ult : Maximal_d (ℳ := M) D W) (CW : M.mem C W)
    (fine : ∀ t, M.mem t Y → ∃ A, M.mem A W ∧ ∀ s, M.mem s A → M.mem t s)
    (row : CutRow (M:=M) D C e μ f) :
    ∀ t, M.mem t μ → ∃ A, M.mem A W ∧
      ∀ s, M.mem s A → ∀ b, M.PairMember J s b f → M.mem t b := by
  intro t tm
  have tδ := od.transitive μ mδ t tm
  obtain ⟨A,AW,cone⟩ := fine t ((pow t).mpr (od.transitive t tδ))
  obtain ⟨B,BW,bc,ba⟩ := ult.1.2.2.2 C A CW AW
  refine ⟨B,BW,fun s sB b sb => ?_⟩
  rcases row.2 s (ult.1.1 B BW s sB) b sb with h|h
  · exact h.2.2.1 t tm (cone s (ba s sB))
  · exact (h.1 (bc s sB)).elim

/-- Distinct regular uniform images force distinct weak classes on
the *same* carrier, even though that carrier need not be wellorderable. -/
theorem unequal_regular_targets_separate_weak_classes {D W μ τ f g : M.Domain}
    (reg : M.IsRegularCardinal J τ) (mt : M.mem μ τ)
    (ult : Maximal_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D μ) (gf : M.IsSetFunctionFromTo J g D τ)
    (unb : ∀ t, M.mem t τ → ∃ A, M.mem A W ∧
      ∀ s, M.mem s A → ∀ b, M.PairMember J s b g → M.mem t b) :
    ¬ RpWeakEq (M:=M) W f g := by
  rintro ⟨A,AW,eq⟩
  obtainₛ k,kf,kr := ⟪u ∈ μ ↦ v ∈ τ |
    (∃ s ∈ A, rd_entry0_sat_l(s,u,f) ∧ rd_entry0_sat_l(s,v,g)) ∨
    (v = μ ∧ ∀ s ∈ A, ¬ rd_entry0_sat_l(s,u,f))⟫ using J
  case total =>
    intro u _
    by_cases h : ∃ s, M.mem s A ∧ Rd_entry_d s u f
    · obtain ⟨s,sA,su⟩ := h
      obtain ⟨v,_,sv⟩ := gf.2.2 s (ult.1.1 A AW s sA)
      exact ⟨v,.inl ⟨s,sA,su,sv⟩⟩
    · exact ⟨μ,.inr ⟨rfl,fun s sa su => h ⟨s,sa,su⟩⟩⟩
  case unique =>
    intro u _ v w hv hw
    rcases hv with ⟨s,sA,su,sv⟩|⟨rfl,hn⟩
    · rcases hw with ⟨t,tA,tu,tw⟩|⟨_,hn⟩
      · obtain ⟨b,sb,tb⟩ := (eq s sA t tA).mp ⟨u,su,tu⟩
        exact (gf.1.2 s v b sv sb).trans (gf.1.2 t w b tw tb).symm
      · exact (hn s sA su).elim
    · rcases hw with ⟨s,sA,su,_⟩|⟨rfl,_⟩
      · exact (hn s sA su).elim
      · rfl
  case bound =>
    exact fun _ _ _ h => h.elim (fun ⟨_,_,_,sv⟩ => gf.output_mem_of_pairMember sv) (fun h => h.1 ▸ mt)
  obtainₛ R,hR := ⟪ranₛ(k)⟫ using J
  obtain ⟨b,bτ,bound⟩ := (reg.range_bounded_of_domain_mem z J mt kf hR).exists_bound
  obtain ⟨B,BW,large⟩ := unb b bτ
  obtain ⟨V,VW,va,vb⟩ := ult.1.2.2.2 A B AW BW
  obtain ⟨s,sV⟩ := ult.2.1 V VW
  have sd := ult.1.1 V VW s sV
  obtain ⟨u,um,su⟩ := ff.2.2 s sd
  obtain ⟨v,_,sv⟩ := gf.2.2 s sd
  have bv := large s (vb s sV) v sv
  have vr := (hR v).mpr ⟨u,(kr u v).mpr ⟨um,.inl ⟨s,va s sV,su,sv⟩⟩⟩
  rcases bound v vr with eq'|lt
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq' ▸ bv)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((reg.1.1.mem bτ).transitive v lt b bv)

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate BlockCutRow / blockCutRow_m[𝒞] (D C e block i f) in M using I :=
  ⟪∃ μ, rd_entry0_sat_l(i,μ,block) ∧ CutRow(D,C,e,μ,f)⟫
end

/-- For every internal ordinal K there is *one* ν-complete, fully
ordinal-well-founded fine ultrafilter on P(P(δ)) together with an actual
K-indexed family of mutually inequivalent functions, all valued in the
same ordinal δ. Thus the ordinal/sample weak-class bound cannot simply
be extended to Goldberg's small-support fine sources. -/
theorem rankBerkeley_fine_source_arbitrarily_many_weak_classes
    {ω lam ν K : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (νl : M.mem ν lam) (oK : M.IsOrdinal K) :
    ∃ δ Y D W S F, M.IsOrdinal δ ∧ M.IsPowerSetOf Y δ ∧ M.IsPowerSetOf D Y ∧
      Maximal_d (ℳ := M) D W ∧ OrdComplete z ν W ∧
      (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z D ξ W) ∧
      (∀ t, M.mem t Y → ∃ A, M.mem A W ∧ ∀ s, M.mem s A → M.mem t s) ∧
      (∀ f, M.mem f S ↔ M.IsSetFunctionFromTo J f D δ) ∧
      M.IsSetFunctionFromTo J F K S ∧
      ∀ i j f g, M.PairMember J i f F → M.PairMember J j g F → M.mem i j →
        ¬ RpWeakEq (M:=M) W f g := by
  let kp := ZF.modelsKP z
  obtain ⟨_,_,_,src⟩ := uniform_highSmallSourceBound z hw rb
  obtain ⟨θ,_,high⟩ := src ν νl
  obtain ⟨Z,rankZ⟩ := ZF.v_exists_l J z high.1
  obtainₛ PZ,pZ := ⟪𝒫(Z)⟫
  obtain ⟨e,he⟩ := ZF.exists_hartogsNumber z J PZ
  obtain ⟨block,bl,_⟩ := sparse_block_exists_unique z hw rb he.1 oK
  obtain ⟨out,inc⟩ := sparse_block_outputs z bl
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction z J bl.1.2.1 bl.1.2.2
  obtain ⟨δ,od,_,bd⟩ := ordinal_member_bound z he.1 R
  have mδ i μ (im : M.PairMember J i μ block) : M.mem μ δ :=
    bd μ ((rr μ).mpr ⟨i,im⟩) (out i μ im).2.1.1.1
  obtainₛ Y,pY := ⟪𝒫(δ)⟫
  obtainₛ D,pD := ⟪𝒫(Y)⟫
  obtain ⟨ξ,oξ,test⟩ := fine_source_wf_test_on_set z D od
  obtain ⟨Y',D',W,C,pY',pD',ul,complete,wf,CW,small,fine⟩ :=
    fine_complete_wellfounded_source_of_high_bound z hw high rankZ pZ (he.not_cardinalLessOrEqual kp) oξ (δ:=δ)
  obtain rfl : Y' = Y := z.1.eq_of_same_members Y' Y (fun t => (pY' t).trans (pY t).symm)
  obtain rfl : D' = D := z.1.eq_of_same_members D' D (fun t => (pD' t).trans (pD t).symm)
  obtain ⟨S,space⟩ := ZF.exists_functionSpace z J D' δ
  obtainₛ F,ff,fr := ⟪i ∈ K ↦ f ∈ S | BlockCutRow(D',C,e,block,i,f)⟫ using J
  case total =>
    intro i iK
    obtain ⟨μ,im⟩ := (bl.1.2.2 i).mp iK
    obtain ⟨f,row⟩ := cut_row_exists z (out i μ im).2.1 (out i μ im).1 small
    exact ⟨f,μ,im,row⟩
  case unique =>
    rintro i _ f g ⟨μ,im,row⟩ ⟨τ,it,row'⟩
    obtain rfl := bl.1.2.1.2 i μ τ im it
    exact cut_row_unique z (out i μ im).2.1.1.1 row row'
  case bound =>
    rintro i f _ ⟨μ,im,row⟩
    exact (space f).mpr ((fn0_function_l kp row.1).mono_target_l J (od.transitive μ (mδ i μ im)))
  refine ⟨δ,Y',D',W,S,F,od,pY',pD',ul,complete,test W ul.1.1 wf,fine,space,ff,?_⟩
  intro i j f g fi gj ij
  obtain ⟨μ,im,row⟩ := ((fr i f).mp fi).2
  obtain ⟨τ,jt,row'⟩ := ((fr j g).mp gj).2
  exact unequal_regular_targets_separate_weak_classes z (out j τ jt).2.1
    (inc i j μ τ im jt ij) ul (fn0_function_l kp row.1) (fn0_function_l kp row'.1)
    (cut_row_unbounded z od (mδ j τ jt) pY' ul CW fine row')

#print axioms unequal_regular_targets_separate_weak_classes
#print axioms rankBerkeley_fine_source_arbitrarily_many_weak_classes
end Goldberg.Internal

