import Goldberg.Q52HighNormalMeasure
import Goldberg.QuotientCommonTheta

/-! Every sufficiently large regular cardinal is ω-Jónsson from bare
ordinary rank Berkeley. In fact a genuine ω-club is homogeneous for
omitting a color. Only the small exact quotient is needed, not its
atomicity. All fiber classes form an actual internal function. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Every generated-filter member contains the actual samples of one
ω-club. The proof is the same directed-basis construction used by
presentation_proper; no simultaneous choice of clubs is needed. -/
theorem presentation_basis_cofinal {ω δ X S F B : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (BF : M.mem B F) :
    ∃ C, OmegaClub J ω δ C ∧
      ∀ x, M.mem x X → M.MemberSubset x C → M.mem x B := by
  obtainₛ H,hH := ⟪B ∈ 𝒫(X) | ∃ K ∈ S, K ⊆ B⟫
  have clubδ : OmegaClub J ω δ δ := ⟨fun _ h => h,reg.isLimitOrdinal.2.2,
    fun _ h _ _ => h⟩
  have xs : M.mem X S := (p.base X).mpr ⟨δ,clubδ,fun x => ⟨fun hx => ⟨hx,((p.space x).mp hx).1⟩,And.left⟩⟩
  have hf : IsFilter_d (ℳ := M) X H := by
    refine ⟨fun T hT => ((hH T).mp hT).1,(hH X).mpr ⟨fun _ h => h,X,xs,fun _ h => h⟩,?_,?_⟩
    · intro T V ht tv vx
      obtain ⟨K,ks,kt⟩ := ((hH T).mp ht).2
      exact (hH V).mpr ⟨vx,K,ks,fun x hx => tv x (kt x hx)⟩
    · intro T V ht hv
      obtain ⟨K,ks,kt⟩ := ((hH T).mp ht).2
      obtain ⟨L,ls,lv⟩ := ((hH V).mp hv).2
      obtain ⟨C,hc,k⟩ := (p.base K).mp ks
      obtain ⟨D,hd,l⟩ := (p.base L).mp ls
      obtain ⟨E,he,ec,ed⟩ := omegaClub_pair J z hw wd reg hc hd
      obtainₛ U,u := ⟪x ∈ X | x ⊆ E⟫
      have us := (p.base U).mpr ⟨E,he,u⟩
      refine ⟨U,(hH U).mpr ⟨fun x hx => ((u x).mp hx).1,U,us,fun _ hx => hx⟩,?_,?_⟩
      · intro x hx
        exact kt x ((k x).mpr ⟨((u x).mp hx).1,fun y hy => ec y (((u x).mp hx).2 y hy)⟩)
      · intro x hx
        exact lv x ((l x).mpr ⟨((u x).mp hx).1,fun y hy => ed y (((u x).mp hx).2 y hy)⟩)
  have sh : M.MemberSubset S H := fun T ts =>
    (hH T).mpr ⟨fun x hx => p.filter.1 T (p.contains T ts) x hx,T,ts,fun _ hx => hx⟩
  obtain ⟨K,ks,kb⟩ := ((hH B).mp (p.least H hf sh B BF)).2
  obtain ⟨C,hc,k⟩ := (p.base K).mp ks
  exact ⟨C,hc,fun x xX xc => kb x ((k x).mpr ⟨xX,xc⟩)⟩

private set_predicate JonssonFiberClass / jonssonFiberClass_m (X P F f i q) in M :=
  ⟪∃ A ∈ P, (∀ x, x ∈ A ↔ x ∈ X ∧ rd_entry0_sat_l(x,i,f)) ∧ ClassOf(P,F,A,q)⟫

/-- The class of a fiber is canonical. If all colors survive every
ω-club, the class map is an actual injection from the color ordinal
into the exact filter quotient. -/
theorem omegaClub_avoids_color_of_small_quotient {ω δ X S F P Q f : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (pow : M.IsPowerSetOf P X)
    (quot : FilterQuotient (M := M) P F Q)
    (fn : M.IsSetFunctionFromTo J f X δ)
    (small : ¬ ∃ g, M.IsSetInjectionFromTo J g δ Q) :
    ∃ i C, M.mem i δ ∧ OmegaClub J ω δ C ∧
      ∀ x, M.mem x X → M.MemberSubset x C → ¬ M.PairMember J x i f := by
  apply Classical.byContradiction
  intro no
  apply small
  obtainₛ g,gf,hr := ⟪i ∈ δ ↦ q ∈ Q | q ∈ Q ∧ JonssonFiberClass(X,P,F,f,i,q)⟫ using J
  · intro i _
    obtainₛ A,hA := ⟪x ∈ X | rd_entry0_sat_l(x,i,f)⟫ using J
    have AP := (pow A).mpr (fun x xa => ((hA x).mp xa).1)
    obtainₛ q,hq := ⟪B ∈ P | Equivalent(F,A,B)⟫
    exact ⟨q,(quot q).mpr ⟨A,AP,hq⟩,A,AP,hA,hq⟩
  · intro i _ q r hq hr
    obtain ⟨_,A,_,ha,qa⟩ := hq
    obtain ⟨_,B,_,hb,rb⟩ := hr
    obtain rfl := z.1.eq_of_same_members A B (fun x => (ha x).trans (hb x).symm)
    exact z.1.eq_of_same_members q r (fun x => (qa x).trans (rb x).symm)
  refine ⟨g,gf,fun i j q iq jq => ?_⟩
  apply Classical.byContradiction
  intro nij
  obtain ⟨_,A,AP,ha,qa⟩ := ((hr i q).mp iq).2
  obtain ⟨_,B,_,hb,qb⟩ := ((hr j q).mp jq).2
  have aq := (qa A).mpr ⟨AP,X,p.filter.2.1,fun _ _ => Iff.rfl⟩
  obtain ⟨L,LF,agree⟩ := ((qb A).mp aq).2
  obtain ⟨C,hc,into⟩ := presentation_basis_cofinal z hw wd reg p LF
  apply no
  refine ⟨i,C,gf.input_mem_of_pairMember iq,hc,fun x xX xc xi => ?_⟩
  have xa := (ha x).mpr ⟨xX,xi⟩
  have xb := (agree x (into x xX xc)).mpr xa
  exact nij (fn.1.2 x i j xi ((hb x).mp xb).2)

/-- The precise strengthening of ω-Jónsson used here: each coloring of
the actual countably infinite subsets of δ has a missing color on the
samples from one actual ω-club. -/
def OmegaClubJonsson (ω δ : M.Domain) : Prop :=
  ∀ X S F, Presentation J ω δ X S F →
    ∀ f, M.IsSetFunctionFromTo J f X δ →
      ∃ i C, M.mem i δ ∧ OmegaClub J ω δ C ∧
        ∀ x, M.mem x X → M.MemberSubset x C → ¬ M.PairMember J x i f

/-- Bare ordinary rank Berkeley gives an eventual uniform threshold for
ω-club color omission on every regular cardinal. No quotient atomicity
or additional ambient choice principle is used. -/
theorem eventual_omegaClubJonsson_of_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ a, M.IsOrdinal a ∧ ∀ δ, M.mem a δ → M.IsRegularCardinal J δ →
      M.mem ω δ ∧ OmegaClubJonsson z ω δ := by
  obtain ⟨θ,W,_,lθ,rW,uniform⟩ := quotient_common_theta z hw rb (hw.isOrdinal (ZF.modelsKP z))
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber z J W
  obtainₛ B,hB := ⟪{ω,κ}⟫
  obtain ⟨a,oa,_,above⟩ := ordinal_member_bound z lθ.1 B
  have wa := above ω ((hB ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  have ka := above κ ((hB κ).mpr (.inr rfl)) hart.1
  refine ⟨a,oa,fun δ ad reg => ⟨reg.1.1.transitive a ad ω wa,?_⟩⟩
  intro X S F p f fn
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtain ⟨Q,hq⟩ := filterQuotient_exists z P F
  have exactQ : ExactQuotient J ω δ P F Q := ⟨X,S,(presented_iff J).mpr p,pow,hq⟩
  obtain ⟨ρ,T,typ,_⟩ := scottType_exists J z Q
  have wd := reg.1.1.transitive a ad ω wa
  obtain ⟨_,⟨Y,_,yW,eq⟩,_⟩ := uniform δ P F Q wd reg exactQ ρ T typ
  have no : ¬ ∃ g, M.IsSetInjectionFromTo J g δ Q := by
    rintro ⟨g,gi⟩
    obtain ⟨h,hb⟩ := eq
    obtain ⟨k,kb⟩ := ZF.exists_inverseBijection z J hb
    obtain ⟨l,li⟩ := ZF.exists_inclusionInjection z J (v_transitive_l J rW Y yW)
    have κδ := reg.1.1.transitive a ad κ ka
    obtain ⟨m,mi⟩ := ZF.exists_inclusionInjection z J (reg.1.1.transitive κ κδ)
    obtain ⟨o,oi⟩ := ZF.exists_compositionInjection z J kb.1 li
    obtain ⟨v,vi⟩ := ZF.exists_compositionInjection z J gi oi
    obtain ⟨t,ti⟩ := ZF.exists_compositionInjection z J mi vi
    exact hart.not_cardinalLessOrEqual (ZF.modelsKP z) ⟨t,ti⟩
  exact omegaClub_avoids_color_of_small_quotient z hw wd reg p pow hq fn no

/-- The usual ω-Jónsson property, with the cardinality of the actual
homogeneous carrier expressed by an internal bijection. -/
def OmegaJonsson (ω δ : M.Domain) : Prop :=
  ∀ X, (∀ x, M.mem x X ↔ M.MemberSubset x δ ∧ M.Equinumerous J x ω) →
    ∀ f, M.IsSetFunctionFromTo J f X δ →
      ∃ H i, M.MemberSubset H δ ∧ M.Equinumerous J H δ ∧ M.mem i δ ∧
        ∀ x, M.mem x X → M.MemberSubset x H → ¬ M.PairMember J x i f

/-- In a regular cardinal, an actual ω-club is equinumerous with the
cardinal. The cofinal sequence, injection, and bijection are internal. -/
theorem omegaClub_equinumerous {ω δ C : M.Domain}
    (reg : M.IsRegularCardinal J δ) (hc : OmegaClub J ω δ C) :
    M.Equinumerous J C δ := by
  have co : M.IsCofinalSubset C δ :=
    ⟨reg.isLimitOrdinal,hc.1,fun x => ⟨hc.2.1 x,fun ⟨c,cC,xc⟩ =>
      reg.1.1.transitive c (hc.1 c cC) x xc⟩⟩
  obtain ⟨g,gc,inC⟩ := ZF.cofinal_subset_sequence_l J z reg co
  have gi := gc.isSetInjectionFromTo z J
  have into : M.IsSetInjectionFromTo J g δ C :=
    ⟨⟨gi.1.1,gi.1.2.1,fun i hi =>
      (gi.1.2.2 i hi).imp fun x hx => ⟨inC i x hx.2,hx.2⟩⟩,gi.2⟩
  exact ZF.equinumerous_of_cardinalLessOrEqual z J
    (ZF.exists_inclusionInjection z J hc.1) ⟨g,into⟩

theorem omegaJonsson_of_omegaClubJonsson {ω δ : M.Domain}
    (reg : M.IsRegularCardinal J δ) (h : OmegaClubJonsson z ω δ) :
    OmegaJonsson z ω δ := by
  intro X spec f ff
  obtain ⟨Y,S,F,p⟩ := present J z ω δ
  have eq := z.1.eq_of_same_members Y X (fun x => (p.space x).trans (spec x).symm)
  subst Y
  obtain ⟨i,C,iδ,hc,avoid⟩ := h X S F p f ff
  exact ⟨C,i,hc.1,omegaClub_equinumerous z reg hc,iδ,avoid⟩

/-- The standard formulation in terms of a full-cardinality subset,
not just the stronger ω-club version. -/
theorem eventual_omegaJonsson_of_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ a, M.IsOrdinal a ∧ ∀ δ, M.mem a δ → M.IsRegularCardinal J δ →
      M.mem ω δ ∧ OmegaJonsson z ω δ := by
  obtain ⟨a,oa,h⟩ := eventual_omegaClubJonsson_of_rankBerkeley z hw rb
  refine ⟨a,oa,fun δ ad reg => ?_⟩
  obtain ⟨wd,j⟩ := h δ ad reg
  exact ⟨wd,omegaJonsson_of_omegaClubJonsson z reg j⟩

#print axioms omegaClub_equinumerous
#print axioms omegaJonsson_of_omegaClubJonsson
#print axioms eventual_omegaJonsson_of_rankBerkeley

#print axioms presentation_basis_cofinal
#print axioms omegaClub_avoids_color_of_small_quotient
#print axioms eventual_omegaClubJonsson_of_rankBerkeley

end Goldberg.Internal
