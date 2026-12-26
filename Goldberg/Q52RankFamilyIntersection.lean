import Goldberg.Q52NonstationaryCompleteness
import Goldberg.Q52WellorderedCollection

/-! Full ordinary filter intersection of families presented by one
rank Vη, where η is an ASC below the completeness degree μ. All layers
are handled via the exact, canonically defined intersections; no
sequence of selected large subsets is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate RankInjectionInverse / rankInjectionInverse_m (g a d i) in M :=
  ⟪rd_entry0_sat_l(i,a,g) ∨
    (i = d ∧ ¬ ∃ j, rd_entry0_sat_l(j,a,g))⟫

/-- An actual injection into a low rank would yield an actual
surjection in the opposite direction, by its unique inverse on its
image and a fixed default point. -/
theorem no_large_injection_into_rank_below_asc
    {ω η β V μ : M.Domain} (hw : M.IsOmega ω)
    (oe : M.IsOrdinal η) (asc : AlmostSupercompactLimit z ω η)
    (bη : M.mem β η) (rank : V_d J β V)
    (em : M.MemberSubset η μ) (wμ : M.mem ω μ) :
    ¬ M.CardinalLessOrEqual J μ V := by
  classical
  rintro ⟨g,gi⟩
  obtainₛ h,hf,hr := ⟪a ∈ V ↦ i ∈ μ | RankInjectionInverse(g,a,ω,i)⟫ using J
  · intro a _
    by_cases ex : ∃ i, M.PairMember J i a g
    · exact ex.imp fun _ ia => .inl ia
    · exact ⟨ω,.inr ⟨fun _ => Iff.rfl,ex⟩⟩
  · intro a _ i j hi hj
    rcases hi with ia | ⟨ie,inone⟩ <;> rcases hj with ja | ⟨je,jnone⟩
    · exact gi.2 i j a ia ja
    · exact (jnone ⟨i,ia⟩).elim
    · exact (inone ⟨j,ja⟩).elim
    · exact z.1.eq_of_same_members i j (fun x => (ie x).trans (je x).symm)
  · intro a i _ hi
    rcases hi with ia | ⟨ie,_⟩
    · exact gi.1.input_mem_of_pairMember ia
    · exact z.1.eq_of_same_members i ω ie ▸ wμ
  apply no_onto_of_almostSupercompactLimit z Classical.em hw oe asc bη rank em
  refine ⟨h,hf,fun i iμ => ?_⟩
  obtain ⟨a,aV,ia⟩ := gi.1.2.2 i iμ
  exact ⟨a,aV,(hr a i).mpr ⟨aV,.inl ia⟩⟩

section RankPred
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate RankLayerIntersection / rankLayerIntersection_m[𝒞] (μ S g β B) in M using I :=
  ⟪∃ V, v_sat_l(β,V) ∧ ∀ x, x ∈ B ↔
      x ∈ μ ∧ ∀ a ∈ V, ∀ T ∈ S, rd_entry0_sat_l(a,T,g) → x ∈ T⟫
end RankPred

/-- The filter is closed under intersections indexed by the image of
Vη, despite the absence of a wellorder of that image. Each strictly
lower rank is small by ASC; the exact intersections of its image are
collected into one actual η-long sequence. -/
theorem ordinal_filter_intersection_of_asc_rank_onto
    {ω η μ A F S : M.Domain} (hw : M.IsOmega ω)
    (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (om : M.IsOrdinal μ) (em : M.mem η μ)
    (rankA : V_d J η A) (fil : IsFilter_d (ℳ := M) μ F)
    (complete : OrdComplete z μ F)
    (sub : M.MemberSubset S F) (onto : ModelOnto z A S) :
    ∃ L, M.mem L F ∧ ∀ T, M.mem T S → M.MemberSubset L T := by
  let kp := ZF.modelsKP z
  have lim := asc_threshold_is_limit z oe wη asc
  have wμ := om.transitive η em ω wη
  have eμ := om.transitive η em
  obtain ⟨g,gf,gonto⟩ := onto
  have actual (β : M.Domain) (bη : M.mem β η) :
      ∃ B, M.mem B F ∧ RankLayerIntersection J μ S g β B := by
    obtain ⟨V,rankV⟩ := ZF.v_exists_l J z (oe.mem bη)
    have vsub := ZF.v_mono_l J z rankV rankA (oe.transitive β bη)
    obtainₛ T,tr := ⟪C ∈ S | ∃ a ∈ V, rd_entry0_sat_l(a,C,g)⟫ using J
    have tF : M.MemberSubset T F := fun C CT => sub C ((tr C).mp CT).1
    obtainₛ f,ff,fr := ⟪a ∈ V ↦ C ∈ T | rd_entry0_sat_l(a,C,g)⟫ using J
    · intro a aV
      obtain ⟨C,_,ac⟩ := gf.2.2 a (vsub a aV)
      exact ⟨C,ac⟩
    · intro a _ C D ac ad
      exact gf.1.2 a C D ac ad
    · intro a C aV ac
      exact (tr C).mpr ⟨gf.output_mem_of_pairMember ac,a,aV,ac⟩
    have fOnto : M.IsSetSurjectiveOnto J f V T := by
      intro C CT
      obtain ⟨_,a,aV,ac⟩ := (tr C).mp CT
      exact ⟨a,aV,(fr a C).mpr ⟨aV,ac⟩⟩
    obtainₛ P,pP := ⟪𝒫(T)⟫
    obtainₛ σ,ss := ⟪succₛ(β)⟫
    have os := KP.successor_isOrdinal kp (oe.mem bη) ss
    obtain ⟨γ,γη,bγ⟩ := lim.2.2 β bη
    have sη := ordinal_down_l kp os oe (fun x xs => ((ss x).mp xs).elim
      ((oe.mem γη).transitive β bγ x) (fun q => z.1.eq_of_same_members x β q ▸ bγ)) γη
    obtain ⟨R,rankR⟩ := ZF.v_exists_l J z os
    have powR := ZF.v_successor_l J z rankV rankR ss
    have small : ¬ M.CardinalLessOrEqual J μ P := by
      rintro ⟨j,ji⟩
      obtain ⟨k,ki⟩ := power_preimage_injection_of_onto z ff fOnto pP powR
      exact no_large_injection_into_rank_below_asc z hw oe asc sη rankR eμ wμ
        (ZF.exists_compositionInjection z J ji ki)
    obtain ⟨L,LF,under⟩ := ordinal_filter_small_family_intersection z om om fil complete tF pP small
    obtainₛ B,br := ⟪x ∈ μ | ∀ a ∈ V, ∀ C ∈ S, rd_entry0_sat_l(a,C,g) → x ∈ C⟫ using J
    have bF : M.mem B F := fil.2.2.1 L B LF (fun x xl => (br x).mpr
      ⟨fil.1 L LF x xl,fun a aV C CS ac =>
        under C ((tr C).mpr ⟨CS,a,aV,ac⟩) x xl⟩) (fun x xb => ((br x).mp xb).1)
    exact ⟨B,bF,V,rankV,br⟩
  have unique {β L B : M.Domain}
      (h : RankLayerIntersection J μ S g β L)
      (h' : RankLayerIntersection J μ S g β B) : L = B := by
    obtain ⟨V,rV,lr⟩ := h
    obtain ⟨W,rW,br⟩ := h'
    obtain rfl := ZF.v_unique_l J z rV rW
    exact z.1.eq_of_same_members L B (fun x => (lr x).trans (br x).symm)
  obtainₛ (point) f,ff,fr := ⟪β ∈ η ↦ B ∈ F | RankLayerIntersection(μ,S,g,β,B)⟫ using J
  case bound =>
    intro β B bη h
    obtain ⟨L,LF,h'⟩ := actual β bη
    exact (unique h h').symm ▸ LF
  obtain ⟨L,LF,under⟩ := complete η f em ff
  refine ⟨L,LF,fun T TS x xL => ?_⟩
  obtain ⟨a,aA,aT⟩ := gonto T TS
  obtain ⟨β,V,bη,rV,aV⟩ := (ZF.v_limit_mem_l J z rankA lim.2.2 a).mp aA
  obtain ⟨B,_,bB⟩ := ff.2.2 β bη
  obtain ⟨W,rW,br⟩ := ((fr β B).mp bB).2
  obtain rfl := ZF.v_unique_l J z rV rW
  exact ((br x).mp (under β B bη bB x xL)).2 a aV T TS aT


set_predicate SurjectionRestrictedRow / surjectionRestrictedRow_m (g S d a y) in M :=
  ⟪(y ∈ S ∧ rd_entry0_sat_l(a,y,g)) ∨
    (y = d ∧ ¬ ∃ v ∈ S, rd_entry0_sat_l(a,v,g))⟫

/-- An onto image of a given domain has all its nonempty subsets as
onto images of exactly the same domain. The discarded values are all
sent to one fixed member. -/
theorem modelOnto_nonempty_subset
    {A S T : M.Domain} (onto : ModelOnto z A S)
    (sub : M.MemberSubset T S) (ne : ∃ d, M.mem d T) :
    ModelOnto z A T := by
  obtain ⟨g,gf,gonto⟩ := onto
  obtain ⟨d,dT⟩ := ne
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ y ∈ T | SurjectionRestrictedRow(g,T,d,a,y)⟫ using J
  · intro a _
    by_cases ex : ∃ v, M.mem v T ∧ M.PairMember J a v g
    · exact ex.imp fun _ h => .inl h
    · exact ⟨d,.inr ⟨fun _ => Iff.rfl,fun h => ex h⟩⟩
  · intro a _ i j hi hj
    rcases hi with ⟨iT,ai⟩ | ⟨ie,inone⟩ <;> rcases hj with ⟨jT,aj⟩ | ⟨je,jnone⟩
    · exact gf.1.2 a i j ai aj
    · exact (jnone ⟨i,iT,ai⟩).elim
    · exact (inone ⟨j,jT,aj⟩).elim
    · exact z.1.eq_of_same_members i j (fun x => (ie x).trans (je x).symm)
  · intro a y _ hy
    rcases hy with ⟨yT,_⟩ | ⟨ye,_⟩
    · exact yT
    · exact (z.1.eq_of_same_members y d ye).symm ▸ dT
  exact ⟨h,hf,fun y yT => by
    obtain ⟨a,aA,ay⟩ := gonto y (sub y yT)
    exact ⟨a,aA,(hr a y).mpr ⟨aA,.inl ⟨yT,ay⟩⟩⟩⟩

/-- The genuine NS ideal is closed under *all actual families* that
are images of Vη (not only ordinal-length families). Complement
graphs are unique, and the filter-side result applies to their
actual range. -/
theorem nonstationary_family_cover_of_asc_rank_onto
    {ω η μ A F S : M.Domain} (hw : M.IsOmega ω)
    (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (om : M.IsOrdinal μ) (em : M.mem η μ)
    (rankA : V_d J η A) (fil : IsFilter_d (ℳ := M) μ F)
    (read : Oc_club_filter_d μ F)
    (complete : OrdComplete z μ F)
    (onto : ModelOnto z A S)
    (sub : ∀ T, M.mem T S → M.MemberSubset T μ)
    (null : ∀ T, M.mem T S → ¬ Oc_stationary_d μ T) :
    ∃ C, Oc_club_d μ C ∧
      ∀ T, M.mem T S → ∀ x, M.mem x C → ¬ M.mem x T := by
  obtain ⟨g,gf,gonto⟩ := onto
  have comp (a : M.Domain) (aA : M.mem a A) :
      ∃ C, M.mem C F ∧ NullRowComplement (M := M) μ g a C := by
    obtain ⟨T,TS,aT⟩ := gf.2.2 a aA
    obtainₛ C,cr := ⟪x ∈ μ | x ∉ T⟫
    have ex : ∃ D, Oc_club_d μ D ∧ M.MemberSubset D C := by
      classical
      apply Classical.byContradiction
      intro no
      apply null T TS
      refine ⟨sub T TS,fun D dc => ?_⟩
      apply Classical.byContradiction
      intro bad
      exact no ⟨D,dc,fun x xd => (cr x).mpr ⟨dc.1.1 x xd,fun xt => bad ⟨x,xt,xd⟩⟩⟩
    obtain ⟨D,dc,sc⟩ := ex
    exact ⟨C,(read C).mpr ⟨fun x xc => ((cr x).mp xc).1,D,dc,sc⟩,T,aT,cr⟩
  have unique {a C D : M.Domain}
      (hc : NullRowComplement (M := M) μ g a C)
      (hd : NullRowComplement (M := M) μ g a D) : C = D := by
    obtain ⟨T,aT,cr⟩ := hc
    obtain ⟨W,aW,dr⟩ := hd
    obtain rfl := gf.1.2 a T W aT aW
    exact z.1.eq_of_same_members C D (fun x => (cr x).trans (dr x).symm)
  obtainₛ (point) h,hf,hr := ⟪a ∈ A ↦ C ∈ F | NullRowComplement(μ,g,a,C)⟫ using J
  case bound =>
    intro a C aA hc
    obtain ⟨D,DF,hd⟩ := comp a aA
    exact (unique hc hd).symm ▸ DF
  obtainₛ H,rr := ⟪ranₛ(h)⟫ using J
  have hH : M.IsSetFunctionFromTo J h A H := ⟨hf.1,hf.2.1,fun a aA => by
    obtain ⟨D,_,ad⟩ := hf.2.2 a aA
    exact ⟨D,(rr D).mpr ⟨a,ad⟩,ad⟩⟩
  have hOnto : M.IsSetSurjectiveOnto J h A H := fun D DH => by
    obtain ⟨a,ad⟩ := (rr D).mp DH
    exact ⟨a,hf.input_mem_of_pairMember ad,ad⟩
  have hsub : M.MemberSubset H F := fun D DH => by
    obtain ⟨a,ad⟩ := (rr D).mp DH
    exact hf.output_mem_of_pairMember ad
  obtain ⟨L,LF,under⟩ := ordinal_filter_intersection_of_asc_rank_onto z hw oe wη asc om em rankA fil complete hsub ⟨h,hH,hOnto⟩
  obtain ⟨_,C,cl,cL⟩ := (read L).mp LF
  refine ⟨C,cl,fun T TS x xc xt => ?_⟩
  obtain ⟨a,aA,aT⟩ := gonto T TS
  obtain ⟨D,_,ad⟩ := hf.2.2 a aA
  obtain ⟨W,aW,dr⟩ := ((hr a D).mp ad).2
  obtain rfl := gf.1.2 a T W aT aW
  exact ((dr x).mp (under D ((rr D).mpr ⟨a,ad⟩) x (cL x xc))).2 xt

#print axioms no_large_injection_into_rank_below_asc
#print axioms ordinal_filter_intersection_of_asc_rank_onto
#print axioms modelOnto_nonempty_subset
#print axioms nonstationary_family_cover_of_asc_rank_onto
end Goldberg.Internal
