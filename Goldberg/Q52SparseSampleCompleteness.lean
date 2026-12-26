import Goldberg.Q52CompletenessSpectrum
import Goldberg.Q52SparseNormalStratum
import Goldberg.Q52OmegaJonsson
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! On the sparse measured regulars furnished by rank Berkeley, the
original Q5.1 sample filter and every one of its atom ultrafilters are
fully cardinal-complete, not merely complete to the lower ASC bound.
The proof uses the exact proper degree on an arbitrary carrier. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- No measurable in the actual half-open interval `[η,δ)` makes every
η-complete ultrafilter on any actual set fully δ-complete. -/
theorem full_complete_ultra_of_measurable_gap
    {ω η δ D U : M.Domain} (wη : M.mem ω η) (oη : M.IsOrdinal η)
    (oδ : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D U)
    (compl : OrdComplete z η U)
    (gap : ∀ κ W, M.mem κ δ → M.MemberSubset η κ → M.IsInfiniteCardinal J ω κ →
      Maximal_d (ℳ := M) κ W → OrdComplete z κ W → Nonprincipal κ W → False) :
    OrdComplete z δ U := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨κ,W,kδ,eκ,inf,_,_,wu,wc,free⟩ := incomplete_ultra_has_proper_degree z wη oη oδ ult compl fail
  exact gap κ W kδ eκ inf wu wc free

/-- Atomicity upgrades completeness of all atom extensions to completeness
of the original filter. A failed intersection would have a positive
complement and hence an atom below it. -/
theorem atomic_filter_complete_of_complete_atoms
    {δ D F : M.Domain} (fil : IsFilter_d (ℳ := M) D F) (aat : Atomic M D F)
    (all : ∀ B U, Maximal_d (ℳ := M) D U →
      (∀ A, M.mem A U ↔ M.MemberSubset A D ∧ ∃ C, M.mem C F ∧
        ∀ x, M.mem x C → M.mem x B → M.mem x A) → OrdComplete z δ U) :
    OrdComplete z δ F := by
  intro γ g γδ gg
  obtainₛ A,hA := ⟪x ∈ D | ∀ i ∈ γ, ∀ T ∈ F, rd_entry0_sat_l(i,T,g) → x ∈ T⟫ using J
  by_cases AF : M.mem A F
  · exact ⟨A,AF,fun i T iγ iT x xA => ((hA x).mp xA).2 i iγ T (gg.output_mem_of_pairMember iT) iT⟩
  obtainₛ B,hB := ⟪x ∈ D | x ∉ A⟫
  have pos : Pos M F B := by
    intro C CF
    apply Classical.byContradiction
    intro no
    have sub : M.MemberSubset C A := by
      intro x xC
      apply Classical.byContradiction
      exact fun nx => no ⟨x,xC,(hB x).mpr ⟨fil.1 C CF x xC,nx⟩⟩
    exact AF (fil.2.2.1 C A CF sub (fun x hx => ((hA x).mp hx).1))
  obtain ⟨Y,yB,_,U,ult,ext⟩ := aat B (fun x hx => ((hB x).mp hx).1) pos
  have YU := (ext Y).mpr ⟨fun x hx => ((hB x).mp (yB x hx)).1,D,fil.2.1,fun _ _ hx => hx⟩
  have FU : M.MemberSubset F U := fun T TF => (ext T).mpr
    ⟨fil.1 T TF,T,TF,fun _ hx _ => hx⟩
  have ggU : M.IsSetFunctionFromTo J g γ U :=
    ⟨gg.1,gg.2.1,fun i hi => (gg.2.2 i hi).imp fun T h => ⟨FU T h.1,h.2⟩⟩
  obtain ⟨K,KU,kall⟩ := all Y U ult ext γ g γδ ggU
  obtain ⟨L,LU,lK,lY⟩ := ult.1.2.2.2 K Y KU YU
  obtain ⟨x,xL⟩ := ult.2.1 L LU
  have xB := yB x (lY x xL)
  have xA : M.mem x A := (hA x).mpr
    ⟨((hB x).mp xB).1,fun i iγ T _ iT => kall i T iγ iT x (lK x xL)⟩
  exact (((hB x).mp xB).2 xA).elim

/-- Every atom of a sparse sample filter, and the entire filter itself,
are fully complete. The carrier need not be well-orderable. -/
theorem atomic_filter_full_complete_of_measurable_gap
    {ω η δ D F : M.Domain} (wη : M.mem ω η) (oη : M.IsOrdinal η)
    (oδ : M.IsOrdinal δ) (fil : IsFilter_d (ℳ := M) D F)
    (aat : Atomic M D F) (compl : OrdComplete z η F)
    (gap : ∀ κ W, M.mem κ δ → M.MemberSubset η κ → M.IsInfiniteCardinal J ω κ →
      Maximal_d (ℳ := M) κ W → OrdComplete z κ W → Nonprincipal κ W → False) :
    (∀ B U, Maximal_d (ℳ := M) D U →
      (∀ A, M.mem A U ↔ M.MemberSubset A D ∧ ∃ C, M.mem C F ∧
        ∀ x, M.mem x C → M.mem x B → M.mem x A) → OrdComplete z δ U) ∧
    OrdComplete z δ F := by
  have each B U (ult : Maximal_d (ℳ := M) D U)
      (ext : ∀ A, M.mem A U ↔ M.MemberSubset A D ∧ ∃ C, M.mem C F ∧
        ∀ x, M.mem x C → M.mem x B → M.mem x A) : OrdComplete z δ U :=
    full_complete_ultra_of_measurable_gap z wη oη oδ ult
      (atom_extension_complete z fil compl ext) gap
  exact ⟨each,atomic_filter_complete_of_complete_atoms z fil aat each⟩

/-- Above every bound, a regular cardinal with the stronger sample-filter
property. This selects one sparse cardinal, not an external collection
of representatives, measures, or witnesses. -/
theorem rankBerkeley_unbounded_complete_sample_filter
    {ω lam b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) :
    ∃ μ X S F, M.mem b μ ∧ M.mem lam μ ∧ M.mem ω μ ∧ M.IsRegularCardinal J μ ∧
      Presentation J ω μ X S F ∧ Proper_d (ℳ := M) F ∧ Atomic M X F ∧
      (∀ B U, Maximal_d (ℳ := M) X U →
        (∀ A, M.mem A U ↔ M.MemberSubset A X ∧ ∃ C, M.mem C F ∧
          ∀ x, M.mem x C → M.mem x B → M.mem x A) → OrdComplete z μ U) ∧
      OrdComplete z μ F := by
  obtain ⟨c,oc,lc,norm⟩ := eventual_normal_measure_of_rankBerkeley z hw rb
  obtain ⟨a,oa,atomic⟩ := eventual_answer_of_rankBerkeley z hw rb
  obtainₛ B,hB := ⟪{b,a}⟫
  obtain ⟨q,oq,cq,up⟩ := ordinal_member_bound z oc B
  have bq := up b ((hB b).mpr (.inl rfl)) ob
  have aq := up a ((hB a).mpr (.inr rfl)) oa
  obtain ⟨γ,η,μ,T,U,D,qγ,γη,oη,ημ,γμ,rg,rm,_,_,_,_,_,_,asc,gap⟩ :=
    rankBerkeley_unbounded_normal_measured_stratum_with_ASC z hw rb oq
  have cγ := rg.1.1.transitive q qγ c cq
  have cη := oη.transitive γ γη c cγ
  have wη := oη.transitive c cη ω (oc.transitive lam lc ω rb.2.1)
  have qμ := rm.1.1.transitive γ γμ q qγ
  have aμ := rm.1.1.transitive q qμ a aq
  obtain ⟨wμ,X,S,F,p,proper,aat⟩ := atomic μ aμ rm
  have ecomp := sampleFilter_etaComplete_of_asc z hw wμ oη asc rm ημ p
  have ⟨each,complete⟩ := atomic_filter_full_complete_of_measurable_gap z wη oη rm.1.1 p.filter aat ecomp
    (fun κ W kμ eκ inf wu wc free => by
      obtain ⟨rk,V,vu,vn,vc⟩ := norm κ W (eκ c cη) inf wu wc free
      exact gap κ kμ eκ rk ⟨V,vu.1,vu.2.1,vu.2.2,vn,vc⟩)
  exact ⟨μ,X,S,F,rm.1.1.transitive q qμ b bq,rm.1.1.transitive γ γμ lam
    (rg.1.1.transitive c cγ lam lc),wμ,rm,p,proper,aat,each,complete⟩

/-- Every point of an actual ω-club belongs to an actual countably infinite
sample from it. This construction uses one sample and a singleton, not a
family of externally chosen enumerations. -/
theorem omegaClub_sample_cover_point {ω δ C y : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (oδ : M.IsOrdinal δ)
    (hc : OmegaClub J ω δ C) (yC : M.mem y C) :
    ∃ A, M.mem y A ∧ M.MemberSubset A C ∧ M.Equinumerous J A ω := by
  obtain ⟨R,rC,⟨f,fb⟩⟩ := omegaClub_sample J z hw wd oδ hc
  obtainₛ T,hT := ⟪{y}⟫
  obtain ⟨n,nω⟩ := (hw.isLimitOrdinal (ZF.modelsKP z)).2.1
  obtainₛ g,gg,hg := ⟪x ∈ T ↦ v ∈ ω | v = n⟫ using J
  have tω : M.CardinalLessOrEqual J T ω := ⟨g,gg,fun a b v av bv =>
    ((hT a).mp (gg.input_mem_of_pairMember av)).trans ((hT b).mp (gg.input_mem_of_pairMember bv)).symm⟩
  obtainₛ A,hA := ⟪x ∈ C | x ∈ R ∨ x ∈ T⟫
  have union : M.IsUnionOfTwo A R T := fun x =>
    ⟨fun hx => ((hA x).mp hx).2,fun ht => (hA x).mpr
      ⟨ht.elim (rC x) (fun xt => ((hT x).mp xt).symm ▸ yC),ht⟩⟩
  have aω := ZF.countable_union_two_l J z hw ⟨f,fb.1⟩ tω union
  obtain ⟨k,kb⟩ := ZF.exists_inverseBijection z J fb
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection z J (source := R) (target := A)
    (fun x xr => (union x).mpr (.inl xr))
  exact ⟨A,(union y).mpr (.inr ((hT y).mpr rfl)),fun x xa => ((hA x).mp xa).1,
    ZF.equinumerous_of_cardinalLessOrEqual z J aω (ZF.exists_compositionInjection z J kb.1 li)⟩

private set_predicate CompleteClubSampleRow / completeClubSampleRow_m (X g i B) in M :=
  ⟪∃ C, rd_entry0_sat_l(i,C,g) ∧ ∀ x, x ∈ B ↔ x ∈ X ∧ x ⊆ C⟫

/-- If the generated sample filter is δ-complete, then the actual
ω-club basis on δ is closed under intersections of every ordinal-indexed
family of length below δ. No selection of one club for each filter-set
is taken; only the already supplied internal club family is used. -/
theorem full_complete_omegaClub_intersection_of_sample_complete
    {ω δ X S F γ D g : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (full : OrdComplete z δ F)
    (γδ : M.mem γ δ) (gf : M.IsSetFunctionFromTo J g γ D)
    (clubs : ∀ i C, M.mem i γ → M.PairMember J i C g → OmegaClub J ω δ C) :
    ∃ C, OmegaClub J ω δ C ∧
      ∀ i K, M.mem i γ → M.PairMember J i K g → M.MemberSubset C K := by
  obtainₛ h,hf,hr := ⟪i ∈ γ ↦ B ∈ F | B ∈ F ∧ CompleteClubSampleRow(X,g,i,B)⟫ using J
  · intro i iγ
    obtain ⟨C,_,iC⟩ := gf.2.2 i iγ
    obtainₛ B,hB := ⟪x ∈ X | x ⊆ C⟫
    exact ⟨B,p.contains B ((p.base B).mpr ⟨C,clubs i C iγ iC,hB⟩),C,iC,hB⟩
  · intro i _ A B hA hB
    obtain ⟨_,C,iC,hC⟩ := hA
    obtain ⟨_,E,iE,hE⟩ := hB
    obtain rfl := gf.1.2 i C E iC iE
    exact z.1.eq_of_same_members A B (fun x => (hC x).trans (hE x).symm)
  obtain ⟨L,LF,all⟩ := full γ h γδ hf
  obtain ⟨C,hc,into⟩ := presentation_basis_cofinal z hw wd reg p LF
  refine ⟨C,hc,fun i K iγ iK y yC => ?_⟩
  obtain ⟨A,_,iA⟩ := hf.2.2 i iγ
  obtain ⟨_,C',iC',hC'⟩ := ((hr i A).mp iA).2
  obtain rfl := gf.1.2 i K C' iK iC'
  obtain ⟨B,yB,bC,eq⟩ := omegaClub_sample_cover_point z hw wd reg.1.1 hc yC
  have BX := (p.space B).mpr ⟨fun x bx => hc.1 x (bC x bx),eq⟩
  have BA := all i A iγ iA B (into B BX bC)
  exact ((hC' B).mp BA).2 y yB

/-- Bare rank Berkeley supplies arbitrarily high regular μ for which the
actual ω-club filter is μ-complete in the sense of genuine intersections.
This stronger statement does not assert that these regulars are Mahlo. -/
theorem rankBerkeley_unbounded_fully_complete_omegaClubs
    {ω lam b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) :
    ∃ μ, M.mem b μ ∧ M.mem lam μ ∧ M.IsRegularCardinal J μ ∧
      ∀ γ D g, M.mem γ μ → M.IsSetFunctionFromTo J g γ D →
        (∀ i C, M.mem i γ → M.PairMember J i C g → OmegaClub J ω μ C) →
        ∃ C, OmegaClub J ω μ C ∧
          ∀ i K, M.mem i γ → M.PairMember J i K g → M.MemberSubset C K := by
  obtain ⟨μ,X,S,F,bμ,lμ,wμ,reg,p,_,_,_,full⟩ := rankBerkeley_unbounded_complete_sample_filter z hw rb ob
  exact ⟨μ,bμ,lμ,reg,fun γ D g h gf clubs =>
    full_complete_omegaClub_intersection_of_sample_complete z hw wμ reg p full h gf clubs⟩

#print axioms omegaClub_sample_cover_point
#print axioms full_complete_omegaClub_intersection_of_sample_complete
#print axioms rankBerkeley_unbounded_fully_complete_omegaClubs

#print axioms full_complete_ultra_of_measurable_gap
#print axioms atomic_filter_complete_of_complete_atoms
#print axioms atomic_filter_full_complete_of_measurable_gap
#print axioms rankBerkeley_unbounded_complete_sample_filter

end Goldberg.Internal
