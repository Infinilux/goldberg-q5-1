import Goldberg.UnboundedRegulars
import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! First reductions toward Goldberg Question 5.2. The final question is
not proved here: unbounded regulars do not establish stationarity. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Exact question 5.2 target: a regular cardinal above λ meeting every
internal club in a regular cardinal, all in the original ZF model. -/
def WeaklyMahlo (ω κ : M.Domain) : Prop :=
  M.mem ω κ ∧ M.IsRegularCardinal J κ ∧
    ∀ C, Oc_club_d κ C → ∃ α, M.mem α C ∧ M.IsRegularCardinal J α

def Question52 (ω lam : M.Domain) : Prop :=
  ∃ κ, M.mem lam κ ∧ WeaklyMahlo z ω κ

/-- Strengthen the existing successor-cofinality bound to its precise
adjacent-cardinal dichotomy (when the ASC threshold is a cardinal).
This is the choice-free argument in Goldberg, Corollaries 2.18–2.19. -/
theorem asc_regular_or_successor_regular {ω η μ : M.Domain}
    (hw : M.IsOmega ω) (wη : M.mem ω η) (ca : M.IsInfiniteCardinal J ω η)
    (asc : AlmostSupercompactLimit z ω η) (succ : M.IsCardinalSuccessor J μ η) :
    M.IsRegularCardinal J η ∨ M.IsRegularCardinal J μ := by
  have wμ := succ.1.1.transitive η succ.2.1 ω wη
  have infμ : M.IsInfiniteCardinal J ω μ := ⟨succ.1,
    ZF.exists_inclusionInjection z J (succ.1.1.transitive ω wμ)⟩
  have lm := ZF.infiniteCardinal_isLimitOrdinal z J hw (ZF.omega_cardinal_l J z hw) infμ
  obtain ⟨γ, cf⟩ := ZF.cofinality_exists_l J z lm
  have eg := asc_successor_cofinality_bound z hw ca.1.1 asc ca (fun _ h => h) succ cf
  have ge : γ = η ∨ M.mem η γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cf.1.1 ca.1.1 with eq | lt | gt
    · exact .inl eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) γ (eg γ lt)).elim
    · exact .inr gt
  rcases ge with rfl | h
  · exact .inl (cf.isRegularCardinal z J)
  · have mγ := succ.2.2 γ cf.1 h
    obtain ⟨f, hf⟩ := lm.hasCofinalOrdinalSequence_self z J
    rcases cf.2.2 μ ⟨f,hf⟩ with eq | lt
    · exact .inr (eq ▸ cf.isRegularCardinal z J)
    · rcases mγ with eq | gt
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) γ (eq ▸ lt)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) γ (cf.1.1.transitive μ gt γ lt)).elim

section NormalFilter
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate TableFiber / tableFiber_m[𝒞] (S i b T A) in M using I :=
  ⟪∀ a, a ∈ A ↔ a ∈ S ∧ ProductValue(a,i,b,T)⟫

set_predicate LargeTableFiber / largeTableFiber_m[𝒞] (S i b T U) in M using I :=
  ⟪∃ A ∈ U, TableFiber(S,i,b,T,A)⟫

end NormalFilter

/-- Normality for actual internal regressive functions, not external functions. -/
def OrdNormal (δ U : M.Domain) : Prop :=
  ∀ S f, M.mem S U → M.IsSetFunctionFromTo J f S δ →
    (∀ a b, M.mem a S → M.PairMember J a b f → M.mem b a) →
    ∃ b A, M.mem b δ ∧ M.mem A U ∧
      (∀ a, M.mem a A → M.mem a S ∧ M.PairMember J a b f)

/-- Completeness is formulated only for a sequence actually in the model. -/
def OrdComplete (δ U : M.Domain) : Prop :=
  ∀ γ g, M.mem γ δ → M.IsSetFunctionFromTo J g γ U →
    ∃ X, M.mem X U ∧ ∀ i A, M.mem i γ → M.PairMember J i A g → M.MemberSubset X A

/-- No internal choice of cofinal rows of the same short length can exist
on a large set of a proper uniform normal δ-complete filter. This is the
actual choice obstruction in the usual normal-measure-to-Mahlo argument. -/
theorem no_uniform_cofinal_table {δ U γ S D T : M.Domain}
    (reg : M.IsRegularCardinal J δ) (short : M.mem γ δ)
    (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (normal : OrdNormal z δ U) (complete : OrdComplete z δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (large : M.mem S U) (prod : M.IsCartesianProduct J D S γ)
    (table : M.IsSetFunctionFromTo J T D δ)
    (below : ∀ a i b, M.mem a S → M.mem i γ → ProductValue J a i b T → M.mem b a)
    (cofinal : ∀ a b, M.mem a S → M.mem b a →
      ∃ i v, M.mem i γ ∧ M.mem b v ∧ ProductValue J a i v T) : False := by
  have row {i : M.Domain} (hi : M.mem i γ) :
      ∃ b, M.mem b δ ∧ LargeTableFiber J S i b T U := by
    obtainₛ f,ff,hf := ⟪a ∈ S ↦ y ∈ δ | ProductValue(a,i,y,T)⟫ using J
    · intro a ha
      obtain ⟨y,_,h⟩ := productValue_of_pair z prod table ha hi
      exact ⟨y,h⟩
    · intro a _ y v hy hv
      exact productValue_unique z table hy hv
    · intro a y _ h
      obtain ⟨p,_,hy⟩ := h
      exact table.output_mem_of_pairMember hy
    obtain ⟨b,A,bδ,AU,read⟩ := normal S f large ff
      (fun a y ha ay => below a i y ha hi ((hf a y).mp ay).2)
    obtainₛ B,hB := ⟪a ∈ S | ProductValue(a,i,b,T)⟫ using J
    exact ⟨b,bδ,B,fil.2.2.1 A B AU
      (fun a ha => (hB a).mpr ⟨(read a ha).1,((hf a b).mp (read a ha).2).2⟩)
      (fun a ha => fil.1 S large a ((hB a).mp ha).1),hB⟩
  have unique {i b c : M.Domain} (h : LargeTableFiber J S i b T U)
      (h' : LargeTableFiber J S i c T U) : b = c := by
    obtain ⟨A,AU,ar⟩ := h
    obtain ⟨B,BU,br⟩ := h'
    obtain ⟨X,XU,xa,xb⟩ := fil.2.2.2 A B AU BU
    obtain ⟨a,ax⟩ := proper X XU
    exact productValue_unique z table ((ar a).mp (xa a ax)).2 ((br a).mp (xb a ax)).2
  obtainₛ f,ff,hf := ⟪i ∈ γ ↦ b ∈ δ | LargeTableFiber(S,i,b,T,U)⟫ using J
  · intro i b hi h
    obtain ⟨c,cδ,hc⟩ := row hi
    exact (unique h hc).symm ▸ cδ
  obtain ⟨b,bδ,fb⟩ := ZF.ord_range_bound_l J z reg short
    (ZF.exists_inclusionInjection z J (fun _ h => h)) ff
  obtainₛ g,gg,hg := ⟪i ∈ γ ↦ A ∈ U | ∃ v, rd_entry0_sat_l(i,v,f) ∧ TableFiber(S,i,v,T,A) ∧ A ∈ U⟫ using J
  · intro i hi
    obtain ⟨v,_,iv⟩ := ff.2.2 i hi
    obtain ⟨A,AU,ar⟩ := ((hf i v).mp iv).2
    exact ⟨A,v,iv,ar,AU⟩
  · intro i _ A B h h'
    obtain ⟨v,iv,ar,_⟩ := h
    obtain ⟨w,iw,br,_⟩ := h'
    obtain rfl := ff.1.2 i v w iv iw
    exact z.1.eq_of_same_members A B (fun a => (ar a).trans (br a).symm)
  · intro i A _ h
    obtain ⟨_,_,_,AU⟩ := h
    exact AU
  obtain ⟨X,XU,all⟩ := complete γ g short gg
  obtain ⟨Y,YU,yx,ys⟩ := fil.2.2.2 X S XU large
  obtain ⟨a,aY,ba⟩ := uniform Y b YU bδ
  obtain ⟨i,v,hi,bv,av⟩ := cofinal a b (ys a aY) ba
  obtain ⟨A,_,iA⟩ := gg.2.2 i hi
  obtain ⟨w,iw,ar,_⟩ := ((hg i A).mp iA).2
  have aw := ((ar a).mp (all i A hi iA a (yx a aY))).2
  have vw := productValue_unique z table av aw
  have wb := fb.output_mem_of_pairMember iw
  exact KP.mem_irrefl_d (ZF.modelsKP z) b ((reg.isCardinal.1.mem bδ).transitive w wb b (vw ▸ bv))

/-- The accumulation points of a club form a club in every internal
uncountable regular cardinal. The ω-iteration is internal. -/
theorem club_accumulation {ω δ C : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (club : Oc_club_d δ C) :
    ∃ L, Oc_club_d δ L ∧ M.MemberSubset L C ∧
      ∀ a, M.mem a L → M.IsLimitOrdinal a := by
  obtainₛ L,hL := ⟪a ∈ δ | Oc_acc_d(C,a)⟫
  have sub : M.MemberSubset L δ := fun a ha => ((hL a).mp ha).1
  have acc : ∀ a, M.mem a L → Oc_acc_d C a := fun a ha => ((hL a).mp ha).2
  refine ⟨L,⟨⟨sub,?_⟩,?_⟩,fun a ha => club.1.2 a (sub a ha) (acc a ha),
    fun a ha => (acc a ha).limit_l (reg.1.1.mem (sub a ha))⟩
  · intro a aδ h
    have oa := reg.1.1.mem aδ
    have co : ∀ b, M.mem b a → ∃ v, M.mem v a ∧ M.mem b v ∧ M.mem v C := by
      intro b ba
      obtain ⟨t,ta,bt,tL⟩ := h.2 b ba
      obtain ⟨v,vt,bv,vC⟩ := (acc t tL).2 b bt
      exact ⟨v,oa.transitive t ta v vt,bv,vC⟩
    obtain ⟨b,ba,_⟩ := h.1
    obtain ⟨v,va,_,vC⟩ := co b ba
    exact (hL a).mpr ⟨aδ,⟨⟨v,va,vC⟩,co⟩⟩
  · intro b bδ
    obtain ⟨a,aδ,ba,ac,_⟩ := oc_common_acc_l J z hw wδ reg club.1.1 club.1.1 club.2 club.2 bδ
    exact ⟨a,(hL a).mpr ⟨aδ,ac⟩,ba⟩

/-- If a club avoids all regular cardinals, a normal filter containing the
clubs concentrates on a single *strictly smaller* cofinality there.  The
cofinality function is obtained by uniqueness and internal replacement,
without selecting a family of cofinal sequences. -/
theorem constant_cofinality_on_bad_club {ω δ C U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (normal : OrdNormal z δ U)
    (contains : ∀ L, Oc_club_d δ L → M.mem L U)
    (club : Oc_club_d δ C)
    (bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a) :
    ∃ γ S, M.mem γ δ ∧ M.mem S U ∧ M.MemberSubset S C ∧
      ∀ a, M.mem a S → M.mem γ a ∧ M.IsCofinality J γ a := by
  obtain ⟨L,lc,lC,ll⟩ := club_accumulation z hw wδ reg club
  have lδ : M.MemberSubset L δ := lc.1.1
  have small {a γ : M.Domain} (ha : M.mem a L) (hc : M.IsCofinality J γ a) : M.mem γ a := by
    obtain ⟨f,hf⟩ := (ll a ha).hasCofinalOrdinalSequence_self z J
    exact (hc.minimal ⟨f,hf⟩).elim (fun eq => (bad a (lC a ha) (eq ▸ hc)).elim) id
  obtainₛ g,gg,hg := ⟪a ∈ L ↦ c ∈ δ | isCof(c,a)⟫ using J
  · intro a ha
    exact ZF.cofinality_exists_l J z (ll a ha)
  · intro a _ c c' hc hc'
    exact hc.eq hc'
  · intro a c ha hc
    exact reg.1.1.transitive a (lδ a ha) c (small ha hc)
  obtain ⟨γ,S,γδ,SU,read⟩ := normal L g (contains L lc) gg
    (fun a c ha ac => small ha ((hg a c).mp ac).2)
  exact ⟨γ,S,γδ,SU,fun a ha => lC a (read a ha).1,fun a ha =>
    ⟨small (read a ha).1 ((hg a γ).mp (read a ha).2).2,((hg a γ).mp (read a ha).2).2⟩⟩

/-- Sufficient no-choice route to weak Mahloness.  Only the final explicit
uniformization condition and existence of the filter remain to be derived
from rank Berkeley; this theorem does NOT prove that they hold. -/
theorem weaklyMahlo_of_cofinality_uniformization {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (normal : OrdNormal z δ U) (complete : OrdComplete z δ U)
    (contains : ∀ C, Oc_club_d δ C → M.mem C U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (chooseRows : ∀ γ S, M.mem γ δ → M.mem S U →
      (∀ a, M.mem a S → M.mem γ a ∧ M.IsCofinality J γ a) →
      ∃ S' D T, M.mem S' U ∧ M.MemberSubset S' S ∧
        M.IsCartesianProduct J D S' γ ∧ M.IsSetFunctionFromTo J T D δ ∧
        (∀ a i b, M.mem a S' → M.mem i γ → ProductValue J a i b T → M.mem b a) ∧
        (∀ a b, M.mem a S' → M.mem b a →
          ∃ i v, M.mem i γ ∧ M.mem b v ∧ ProductValue J a i v T)) :
    WeaklyMahlo z ω δ := by
  refine ⟨wδ,reg,fun C c => ?_⟩
  apply Classical.byContradiction
  intro notHit
  have bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a :=
    fun a ha h => notHit ⟨a,ha,h⟩
  obtain ⟨γ,S,γδ,SU,_,cf⟩ := constant_cofinality_on_bad_club z hw wδ reg normal contains c bad
  obtain ⟨S',D,T,S'U,_,prod,table,below,cofinal⟩ := chooseRows γ S γδ SU cf
  exact no_uniform_cofinal_table z reg γδ fil proper normal complete uniform S'U prod table below cofinal

end Goldberg.Internal

#print axioms Goldberg.Internal.asc_regular_or_successor_regular

#print axioms Goldberg.Internal.no_uniform_cofinal_table

#print axioms Goldberg.Internal.constant_cofinality_on_bad_club
#print axioms Goldberg.Internal.weaklyMahlo_of_cofinality_uniformization
