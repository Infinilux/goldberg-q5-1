import Goldberg.Q52FixedStratum
import Goldberg.Q52WellorderedCollection
import Goldberg.Q52EmbeddingAntichainBound
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength

/-! Ordinary club atomicity on general thin stationary sets. The
pairwise separator pool is collected from an actual ordinal-square
index, so a bound of <= rank Berkeley λ suffices; no strict <λ bound
and no choice of a separator for every pair is required. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section SeparationLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate PairOrdinalCode / pairOrdinalCode_m[𝒞] (lam k i j) in M using I :=
  ⟪i ∈ lam ∧ j ∈ lam ∧ ∃ block, ordMul(block,lam,j) ∧ ordAdd(k,block,i)⟫
set_predicate NeedSeparator / needSeparator_m[𝒞] (A P lam e k B) in M using I :=
  ⟪B ∈ P ∧ ∀ U ∈ A, ∀ V ∈ A, ∀ i ∈ lam, ∀ j ∈ lam,
    PairOrdinalCode(lam,k,i,j) ∧ Formula.satisfies_orderedPairMem_iff(U,i,e) ∧
    Formula.satisfies_orderedPairMem_iff(V,j,e) ∧ U ≠ V →
      ¬ (B ∈ U ↔ B ∈ V)⟫
set_predicate SeparatorFamily / separatorFamily_m[𝒞] (A P lam e k W) in M using I :=
  ⟪∀ B, B ∈ W ↔ NeedSeparator(A,P,lam,e,k,B)⟫
end SeparationLanguage

/-- Weak wellordered collection on the square of λ provides a uniformly
small actual family distinguishing every pair of ultrafilters, even
when the family has cardinality EXACTLY λ. -/
theorem small_separating_pool_from_ordinal_square
    {lam b A P B : M.Domain}
    (ol : M.IsOrdinal lam)
    (square : M.IsOrdinalMultiplication J b lam lam)
    (index : M.CardinalLessOrEqual J A lam)
    (members : ∀ U, M.mem U A → M.MemberSubset U P)
    (nonemptyP : ∃ C, M.mem C P)
    (collect : ∀ H f, M.IsSetFunctionFromTo J f b H →
      (∀ i W, M.PairMember J i W f → ∃ y, M.mem y W) →
      ∃ Q, M.CardinalLessOrEqual J Q B ∧
        (∀ i W, M.PairMember J i W f → ∃ y, M.mem y Q ∧ M.mem y W)) :
    ∃ R, M.MemberSubset R P ∧ M.CardinalLessOrEqual J R B ∧
      ∀ U V, M.mem U A → M.mem V A → U ≠ V →
        ∃ C, M.mem C R ∧ ¬ (M.mem C U ↔ M.mem C V) := by
  obtain ⟨e,ei⟩ := index
  have coords {k i j i' j' : M.Domain}
      (q : PairOrdinalCode J lam k i j) (q' : PairOrdinalCode J lam k i' j') :
      i=i' ∧ j=j' := by
    obtain ⟨il,jl,u,um,ua⟩ := q
    obtain ⟨i'l,j'l,v,vm,va⟩ := q'
    obtain ⟨jj,ii⟩ := ZF.ordinalMultiplication_block_coordinates_unique z J ol ⟨i,il⟩
      (ol.mem jl) (ol.mem j'l) um vm il i'l ua va
    exact ⟨ii,jj⟩
  have separates U V (ua : M.mem U A) (va : M.mem V A) (ne : U ≠ V) :
      ∃ C, M.mem C P ∧ ¬ (M.mem C U ↔ M.mem C V) := by
    classical
    apply Classical.byContradiction
    intro no
    apply ne
    apply z.1.eq_of_same_members U V
    intro C
    by_cases cp : M.mem C P
    · exact Classical.byContradiction (fun h => no ⟨C,cp,h⟩)
    · exact ⟨fun cu => (cp (members U ua C cu)).elim,fun cv => (cp (members V va C cv)).elim⟩
  have existsRow k : ∃ W, SeparatorFamily J A P lam e k W ∧ ∃ y, M.mem y W := by
    obtainₛ W,wr := ⟪C ∈ P | NeedSeparator(A,P,lam,e,k,C)⟫ using J
    have spec : SeparatorFamily J A P lam e k W :=
      fun C => (wr C).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
    refine ⟨W,spec,?_⟩
    by_cases yes : ∃ U V i j, M.mem U A ∧ M.mem V A ∧ PairOrdinalCode J lam k i j ∧
      M.PairMember J U i e ∧ M.PairMember J V j e ∧ U ≠ V
    · obtain ⟨U,V,i,j,ua,va,code,ui,vj,ne⟩ := yes
      obtain ⟨C,CP,diff⟩ := separates U V ua va ne
      refine ⟨C,(spec C).mpr ⟨CP,fun U' u'a V' v'a i' i'l j' j'l q => ?_⟩⟩
      obtain ⟨ii,jj⟩ := coords code q.1
      obtain eqU := ei.2 U U' i ui (ii.symm ▸ q.2.1)
      obtain eqV := ei.2 V V' j vj (jj.symm ▸ q.2.2.1)
      exact eqU ▸ eqV ▸ diff
    · obtain ⟨C,CP⟩ := nonemptyP
      exact ⟨C,(spec C).mpr ⟨CP,fun U ua V va i _ j _ q =>
        (yes ⟨U,V,i,j,ua,va,q.1,q.2.1,q.2.2.1,fun e => q.2.2.2 (e ▸ fun _ => Iff.rfl)⟩).elim⟩⟩
  obtainₛ PP,pp := ⟪𝒫(P)⟫
  obtainₛ (point) f,ff,fr := ⟪k ∈ b ↦ W ∈ PP | SeparatorFamily(A,P,lam,e,k,W)⟫ using J
  case unique =>
    intro k _ W T wr tr
    exact z.1.eq_of_same_members W T (fun y => (wr y).trans (tr y).symm)
  case bound =>
    intro k W _ wr
    exact (pp W).mpr (fun y wy => ((wr y).mp wy).1)
  obtain ⟨Q,⟨q,qi⟩,hit⟩ := collect PP f ff (fun k W kw => by
    obtain ⟨T,tr,ne⟩ := existsRow k
    have hr := ((fr k W).mp kw).2
    have eq := z.1.eq_of_same_members T W (fun y => (tr y).trans (hr y).symm)
    exact eq ▸ ne)
  obtainₛ R,rr := ⟪C ∈ Q | C ∈ P⟫
  obtain ⟨r,ri⟩ := ZF.exists_inclusionInjection z J (fun C CR => ((rr C).mp CR).1)
  refine ⟨R,fun C CR => ((rr C).mp CR).2,ZF.exists_compositionInjection z J ri qi,
    fun U V ua va ne => ?_⟩
  obtain ⟨i,il,ui⟩ := ei.1.2.2 U ua
  obtain ⟨j,jl,vj⟩ := ei.1.2.2 V va
  obtain ⟨u,um,_⟩ := ZF.ordinalMultiplication_existsUnique z J lam (ol.mem jl)
  obtain ⟨k,ka,_⟩ := ZF.ordinalAddition_existsUnique z J u (ol.mem il)
  have kb := (ZF.ordinalMultiplication_mem_iff z J ol ol square).mpr ⟨j,jl,u,um,i,il,ka⟩
  obtain ⟨W,_,kw⟩ := ff.2.2 k kb
  obtain ⟨C,CQ,CW⟩ := hit k W kw
  have spec := ((fr k W).mp kw).2
  have sep := (spec C).mp CW
  exact ⟨C,(rr C).mpr ⟨CQ,sep.1⟩,sep.2 U ua V va i il j jl ⟨⟨il,jl,u,um,ka⟩,ui,vj,fun h => ne (z.1.eq_of_same_members U V h)⟩⟩

#print axioms small_separating_pool_from_ordinal_square

/-- Uniform threshold for arbitrary stationary subsets Z whose actual
stationary-hitting ultrafilter family injects into λ. This is the
collection-and-decomposition part of Goldberg 4.11. -/
theorem atomic_cover_of_small_measure_family_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ Z S, M.MemberSubset Z δ →
        (∀ U, M.mem U S → Maximal_d (ℳ := M) δ U) →
        (∀ B, M.MemberSubset B Z → Oc_stationary_d δ B → ∃ U, M.mem U S ∧ M.mem B U) →
        M.CardinalLessOrEqual J S lam →
        ∃ Atoms C, M.CardinalLessOrEqual J Atoms lam ∧ Oc_club_d δ C ∧
          (∀ x, M.mem x Z → M.mem x C → ∃ A, M.mem A Atoms ∧ M.mem x A) ∧
          (∀ A, M.mem A Atoms → M.MemberSubset A Z ∧ Oc_stationary_d δ A ∧
            ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ A T) ∧
          (∀ A B x, M.mem A Atoms → M.mem B Atoms →
            M.mem x A → M.mem x B → A = B) := by
  obtain ⟨b,square,_⟩ := ZF.ordinalMultiplication_existsUnique z J lam rb.1
  have ob := ZF.ordinalMultiplication_isOrdinal z J rb.1 rb.1 square
  obtain ⟨η,H,K,_,_,_,_,_,_,_,collect⟩ := wellordered_collection_of_rankBerkeley z hw rb ob
  obtainₛ PK,pk := ⟪𝒫(K)⟫
  obtainₛ PPK,ppk := ⟪𝒫(PK)⟫
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber z J PPK
  obtainₛ P,pP := ⟪{h,h}⟫
  obtain ⟨d,od,ld,upper⟩ := ordinal_member_bound z rb.1 P
  have hd := upper h ((pP h).mpr (.inl rfl)) hh.1
  obtain ⟨ε,dε,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb od
  have lε := oe.transitive d dε lam ld
  have hε := oe.transitive d dε h hd
  have wε := oe.transitive lam lε ω rb.2.1
  refine ⟨ε,oe,lε,fun δ reg εδ Z S zd members hits index => ?_⟩
  have oδ := reg.1.1
  obtain ⟨F,fil,_,fread,comp⟩ := ordinaryClubFilter_exists_and_complete z hw oe wε asc reg
    (oδ.transitive ε εδ)
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtain ⟨R,rP,⟨i,ii⟩,sep⟩ := small_separating_pool_from_ordinal_square z rb.1 square index
    (fun U US B BU => (pow B).mpr ((members U US).1.1 B BU)) ⟨δ,(pow δ).mpr (fun _ h => h)⟩
    (fun H f ff positive => by
      obtain ⟨R,inj,hit,_⟩ := collect H f ff positive
      exact ⟨R,inj,hit⟩)
  obtainₛ PR,pr := ⟪𝒫(R)⟫
  obtainₛ PPR,ppr := ⟪𝒫(PR)⟫
  obtain ⟨j,ji⟩ := ZF.power_injection_l J z pr pk ii
  obtain ⟨k,ki⟩ := ZF.power_injection_l J z ppr ppk ji
  have small : ¬ M.CardinalLessOrEqual J ε PPR := by
    intro ⟨m,mi⟩
    obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J (oe.transitive h hε)
    obtain ⟨q,qi⟩ := ZF.exists_compositionInjection z J gi mi
    exact hh.not_cardinalLessOrEqual (ZF.modelsKP z) (ZF.exists_compositionInjection z J qi ki)
  obtain ⟨Atoms,C,cl,cover,info,disjoint,⟨m,mi⟩⟩ :=
    stationary_atom_cover_from_small_distinguishing_pool z oδ oe fil comp fread pow zd
      members hits sep rP pr ppr small
  obtain ⟨t,ti⟩ := index
  exact ⟨Atoms,C,ZF.exists_compositionInjection z J mi ti,cl,cover,info,disjoint⟩

#print axioms atomic_cover_of_small_measure_family_of_rankBerkeley


/-- Accumulation points of an unbounded set are an ordinary club at
uncountable cofinality, including singular carrier ordinals. -/
theorem accumulation_club_of_unbounded_cf
    {ω κ α W : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (cf : M.IsCofinality J κ α)
    (sub : M.MemberSubset W α) (unbd : Oc_unbounded_d α W) :
    ∃ D, Oc_club_d α D ∧ ∀ a, M.mem a D ↔ M.mem a α ∧ Oc_acc_d W a := by
  obtainₛ D,dr := ⟪a ∈ α | Oc_acc_d(W,a)⟫
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  have oa := fc.isLimitOrdinal.1
  refine ⟨D,⟨⟨fun a aD => ((dr a).mp aD).1,?_⟩,?_⟩,dr⟩
  · intro b ba acc
    have co : ∀ t, M.mem t b → ∃ v, M.mem v b ∧ M.mem t v ∧ M.mem v W := by
      intro t tb
      obtain ⟨a,ab,ta,aD⟩ := acc.2 t tb
      obtain ⟨v,va,tv,vW⟩ := ((dr a).mp aD).2.2 t ta
      exact ⟨v,(oa.mem ba).transitive a ab v va,tv,vW⟩
    obtain ⟨t,tb,_⟩ := acc.1
    obtain ⟨v,vb,_,vW⟩ := co t tb
    exact (dr b).mpr ⟨ba,⟨v,vb,vW⟩,co⟩
  · intro a aa
    obtain ⟨b,bα,ab,acc,_⟩ := oc_common_acc_l J z hw wκ cf sub sub unbd unbd aa
    exact ⟨b,(dr b).mpr ⟨bα,acc⟩,ab⟩

/-- A stationary cut consisting solely of limit ordinals cannot have
cofinality ω: the choice-free short-cofinality club has no limit
members in this case. This excludes the hidden cf-ω boundary in the
usual one-line proof that a stationary set cannot fully reflect in itself. -/
theorem limit_stationary_cut_uncountable_cf
    {ω κ α T : M.Domain} (hw : M.IsOmega ω)
    (cf : M.IsCofinality J κ α)
    (limT : ∀ a, M.mem a T → M.IsLimitOrdinal a)
    (st : StationaryCut T α) : M.mem ω κ := by
  let K := ZF.modelsKP z
  have rk := cf.isRegularCardinal z J
  have wk := hw.subset_limitOrdinal K rk.isLimitOrdinal
  have wo := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K wo rk.1.1 with eq | lt | gt
  · have cfω := eq.symm ▸ cf
    obtain ⟨f,fc⟩ := cfω.hasCofinalSequence
    obtain ⟨b,bα⟩ := fc.isLimitOrdinal.2.1
    obtain ⟨C,cc,short⟩ := club_of_short_cofinalities_above z cfω bα
    obtain ⟨a,aC,aT⟩ := st C cc
    obtain ⟨i,iw,g,gc⟩ := (short a aC).2 (limT a aT)
    have il := gc.length_isLimitOrdinal z
    exact (KP.mem_irrefl_d K i ((hw.subset_limitOrdinal K il) i iw)).elim
  · exact lt
  · exact (KP.mem_irrefl_d K κ (wk κ gt)).elim

/-- Every stationary set on a regular uncountable δ has a thin stationary
subset. Only the least member of T∩acc(T∩C) is selected. The local
accumulation club is constructed below that member, after showing its
cofinality is uncountable. -/
theorem stationary_contains_thin_stationary
    {ω δ T : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (st : Oc_stationary_d δ T) :
    ∃ S, M.MemberSubset S T ∧ ThinStationary δ S := by
  let K := ZF.modelsKP z
  have oδ := reg.1.1
  have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  obtain ⟨L,lc,_,ll⟩ := club_accumulation z hw wδ reg dc
  obtainₛ T₀,tr := ⟪a ∈ T | a ∈ L⟫
  have subT : M.MemberSubset T₀ T := fun a h => ((tr a).mp h).1
  have limits a (aT : M.mem a T₀) := ll a ((tr a).mp aT).2
  have stat : Oc_stationary_d δ T₀ := by
    refine ⟨fun a aT => st.1 a (subT a aT),fun C cc => ?_⟩
    obtain ⟨D,dc,dr⟩ := oc_inter_club_l J z hw wδ reg cc lc
    obtain ⟨a,aT,aD⟩ := st.2 D dc
    exact ⟨a,(tr a).mpr ⟨aT,((dr a).mp aD).2⟩,((dr a).mp aD).1⟩
  obtainₛ S,sr := ⟪a ∈ T₀ | ¬ StationaryCut(T₀,a)⟫
  have sub : M.MemberSubset S T₀ := fun a aS => ((sr a).mp aS).1
  have sstat : Oc_stationary_d δ S := by
    classical
    refine ⟨fun a aS => stat.1 a (sub a aS),fun C cc => ?_⟩
    apply Classical.byContradiction
    intro no
    have reflect a (aT : M.mem a T₀) (aC : M.mem a C) : StationaryCut T₀ a := by
      apply Classical.byContradiction
      exact fun h => no ⟨a,(sr a).mpr ⟨aT,h⟩,aC⟩
    obtainₛ W,wr := ⟪a ∈ T₀ | a ∈ C⟫
    have wsub : M.MemberSubset W δ := fun a aW => stat.1 a ((wr a).mp aW).1
    have wub : Oc_unbounded_d δ W := by
      intro a aδ
      obtain ⟨C₀,c₀,c₀r⟩ := oc_tail_club_l K reg.isLimitOrdinal aδ
      obtain ⟨E,ec,er⟩ := oc_inter_club_l J z hw wδ reg cc c₀
      obtain ⟨x,xT,xE⟩ := stat.2 E ec
      exact ⟨x,(wr x).mpr ⟨xT,((er x).mp xE).1⟩,((c₀r x).mp ((er x).mp xE).2).2⟩
    obtain ⟨D,dc,dr⟩ := accumulation_club_of_unbounded_cf z hw wδ reg wsub wub
    have dC : M.MemberSubset D C := fun a aD =>
      cc.1.2 a ((dr a).mp aD).1
        (by obtain ⟨q,qa,qw⟩ := ((dr a).mp aD).2.1
            exact ⟨⟨q,qa,((wr q).mp qw).2⟩,fun b ba => by
              obtain ⟨v,va,bv,vw⟩ := ((dr a).mp aD).2.2 b ba
              exact ⟨v,va,bv,((wr v).mp vw).2⟩⟩)
    obtainₛ I,ir := ⟪a ∈ T₀ | a ∈ D⟫
    obtain ⟨a,aT,aD⟩ := stat.2 D dc
    obtain ⟨α,αI,least⟩ := oδ.least_eq_l z.1 (fun a ai => stat.1 a ((ir a).mp ai).1)
      ⟨a,(ir a).mpr ⟨aT,aD⟩⟩
    obtain ⟨αT,αD⟩ := (ir α).mp αI
    have αδ := stat.1 α αT
    have cut := reflect α αT (dC α αD)
    obtain ⟨κ,cf⟩ := ZF.cofinality_exists_l J z (limits α αT)
    have wκ := limit_stationary_cut_uncountable_cf z hw cf limits cut
    obtainₛ W₀,w₀r := ⟪a ∈ α | a ∈ W⟫
    have w₀ub : Oc_unbounded_d α W₀ := fun x xα => by
      obtain ⟨y,yα,xy,yW⟩ := ((dr α).mp αD).2.2 x xα
      exact ⟨y,(w₀r y).mpr ⟨yα,yW⟩,xy⟩
    obtain ⟨D₀,d₀c,d₀r⟩ := accumulation_club_of_unbounded_cf z hw wκ cf
      (fun x xW => ((w₀r x).mp xW).1) w₀ub
    obtain ⟨β,βD₀,βT⟩ := cut D₀ d₀c
    obtain ⟨βα,acc⟩ := (d₀r β).mp βD₀
    have βD := (dr β).mpr ⟨oδ.transitive α αδ β βα,by
      obtain ⟨q,qβ,qw⟩ := acc.1
      exact ⟨⟨q,qβ,((w₀r q).mp qw).2⟩,fun x xβ => by
        obtain ⟨v,vβ,xv,vw⟩ := acc.2 x xβ
        exact ⟨v,vβ,xv,((w₀r v).mp vw).2⟩⟩⟩
    rcases least β ((ir β).mpr ⟨βT,βD⟩) with eq | αβ
    · exact KP.mem_irrefl_d K α (eq ▸ βα)
    · exact KP.mem_irrefl_d K α ((oδ.mem αδ).transitive β βα α αβ)
  refine ⟨S,fun a aS => subT a (sub a aS),sstat,δ,dc,fun a aS _ cut => ?_⟩
  exact ((sr a).mp aS).2 (fun C cc => (cut C cc).imp fun x h => ⟨h.1,sub x h.2⟩)

#print axioms accumulation_club_of_unbounded_cf
#print axioms limit_stationary_cut_uncountable_cf
#print axioms stationary_contains_thin_stationary


/-- Goldberg 4.11: every sufficiently high thin stationary set admits
a pairwise-disjoint set of at most λ actual ordinary club atoms, covering
the given stationary set modulo the ordinary club filter. -/
theorem thin_stationary_atomic_cover_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ Z, ThinStationary (M := M) δ Z →
        ∃ Atoms C, M.CardinalLessOrEqual J Atoms lam ∧ Oc_club_d δ C ∧
          (∀ x, M.mem x Z → M.mem x C → ∃ A, M.mem A Atoms ∧ M.mem x A) ∧
          (∀ A, M.mem A Atoms → M.MemberSubset A Z ∧ Oc_stationary_d δ A ∧
            ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ A T) ∧
          (∀ A B x, M.mem A Atoms → M.mem B Atoms →
            M.mem x A → M.mem x B → A = B) := by
  obtain ⟨b,ob,lb,full⟩ := wellordered_full_stationary_measures_of_rankBerkeley z hw rb
  obtain ⟨c,oc,_,cover⟩ := atomic_cover_of_small_measure_family_of_rankBerkeley z hw rb
  obtainₛ P,hP := ⟪{c,c}⟫
  obtain ⟨d,od,bd,upper⟩ := ordinal_member_bound z ob P
  have cd := upper c ((hP c).mpr (.inl rfl)) oc
  have ld := od.transitive b bd lam lb
  refine ⟨d,od,ld,fun δ reg dδ Z thin => ?_⟩
  have oδ := reg.1.1
  have wδ := oδ.transitive d dδ ω (od.transitive lam ld ω rb.2.1)
  obtain ⟨L,r,_,ν,ordL,_,_,_,members,hitL⟩ := full δ reg (oδ.transitive d dδ b bd)
  obtainₛ S,sr := ⟪U ∈ L | Z ∈ U⟫
  have sL : M.MemberSubset S L := fun U US => ((sr U).mp US).1
  obtainₛ rS,rr,hr := ⟪U,V ∈ S | rd_entry0_sat_l(U,V,r)⟫ using J
  have ordS : M.IsSetCodedWellOrder J rS S := by
    refine ⟨⟨rr.1,⟨fun U US e => ordL.irrefl (sL U US) ((hr U U).mp e).2.2,?_⟩,?_⟩,?_⟩
    · intro A AS B BS C CS ab bc
      exact (hr A C).mpr ⟨AS,CS,ordL.trans (sL A AS) (sL B BS) (sL C CS)
        ((hr A B).mp ab).2.2 ((hr B C).mp bc).2.2⟩
    · intro A AS B BS
      rcases ordL.compare (sL A AS) (sL B BS) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((hr A B).mpr ⟨AS,BS,lt⟩))
      · exact .inr (.inr ((hr B A).mpr ⟨BS,AS,gt⟩))
    · intro T tS ne
      obtain ⟨U,UT,min⟩ := ordL.least T (fun x hx => sL x (tS x hx)) ne
      exact ⟨U,UT,fun V VT => (min V VT).elim Or.inl
        (fun r => .inr ((hr U V).mpr ⟨tS U UT,tS V VT,r⟩))⟩
  have family U (US : M.mem U S) :
      KetWfFilter (M := M) δ U ∧ Maximal_d (ℳ := M) δ U ∧ M.mem Z U ∧
      ∀ C, Oc_club_d δ C → M.mem C U := by
    obtain ⟨ult,_,wf,clubs⟩ := members U (sL U US)
    exact ⟨⟨ult.1,ult.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr (wf ξ oξ)⟩,
      ult,((sr U).mp US).2,clubs⟩
  have anti := thin_stationary_ultrafilter_antichain z hw wδ reg thin family
  have index := ketonen_embedding_antichain_bound z hw rb oδ anti ordS
  have hits B (bz : M.MemberSubset B Z) (st : Oc_stationary_d δ B) :
      ∃ U, M.mem U S ∧ M.mem B U := by
    obtain ⟨U,UL,BU⟩ := hitL B st
    have ZU := (members U UL).1.1.2.2.1 B Z BU bz thin.1.1
    exact ⟨U,(sr U).mpr ⟨UL,ZU⟩,BU⟩
  exact cover δ reg (oδ.transitive d dδ c cd) Z S thin.1.1 (fun U US => (family U US).2.1) hits index

/-- Goldberg 4.12 as a stationary-set assertion: the ordinary club ideal
has a stationary atom below every internally stationary set. -/
theorem ordinary_stationary_atomic_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ T, Oc_stationary_d δ T →
        ∃ A, M.MemberSubset A T ∧ Oc_stationary_d δ A ∧
          ∀ B, M.MemberSubset B δ → ¬ Oc_splits_d δ A B := by
  obtain ⟨bound,ob,lb,cover⟩ := thin_stationary_atomic_cover_of_rankBerkeley z hw rb
  refine ⟨bound,ob,lb,fun δ reg bd T st => ?_⟩
  have oδ := reg.1.1
  have wδ := oδ.transitive bound bd ω (ob.transitive lam lb ω rb.2.1)
  obtain ⟨S,stT,thin⟩ := stationary_contains_thin_stationary z hw wδ reg st
  obtain ⟨Atoms,C,_,cl,covers,info,_⟩ := cover δ reg bd S thin
  obtain ⟨x,xS,xC⟩ := thin.1.2 C cl
  obtain ⟨A,aa,_⟩ := covers x xS xC
  obtain ⟨aS,ast,atm⟩ := info A aa
  exact ⟨A,fun x xa => stT x (aS x xa),ast,atm⟩

/-- Ordinary club slice on a stationary atom is a genuine maximal proper
filter in internal ZF. Its decisions are supplied by non-splitting, not
by a choice-based ultrafilter lemma. -/
theorem stationary_atom_slice_maximal
    {ω δ A U : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ)
    (stat : Oc_stationary_d δ A)
    (atom : ∀ B, M.MemberSubset B δ → ¬ Oc_splits_d δ A B)
    (slice : Oc_slice_d δ A U) :
    Maximal_d (ℳ := M) δ U := by
  let K := ZF.modelsKP z
  have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  have fil : IsFilter_d (ℳ := M) δ U := by
    refine ⟨fun B BU => ((slice B).mp BU).1,
      (slice δ).mpr ⟨fun _ h => h,δ,dc,fun _ _ h => h⟩,?_,?_⟩
    · intro B D BU BD DD
      obtain ⟨_,C,cc,sub⟩ := (slice B).mp BU
      exact (slice D).mpr ⟨DD,C,cc,fun x xa xc => BD x (sub x xa xc)⟩
    · intro B D BU DU
      obtain ⟨bd,C,cc,subB⟩ := (slice B).mp BU
      obtain ⟨dd,E,ec,subD⟩ := (slice D).mp DU
      obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wδ reg cc ec
      obtainₛ X,xr := ⟪x ∈ B | x ∈ D⟫
      exact ⟨X,(slice X).mpr ⟨fun x xx => bd x ((xr x).mp xx).1,L,lc,
        fun x xa xl => (xr x).mpr ⟨subB x xa ((lr x).mp xl).1,subD x xa ((lr x).mp xl).2⟩⟩,
        fun x xx => ((xr x).mp xx).1,fun x xx => ((xr x).mp xx).2⟩
  have proper : Proper_d U := by
    intro B BU
    obtain ⟨_,C,cc,sub⟩ := (slice B).mp BU
    obtain ⟨x,xa,xc⟩ := stat.2 C cc
    exact ⟨x,sub x xa xc⟩
  apply maximal_of_decides_d K fil proper
  intro B D bd comp
  rcases Oc_slice_d.decide_l slice bd (atom B bd) with BU | ⟨C,cc,avoid⟩
  · exact .inl BU
  · exact .inr ((slice D).mpr ⟨fun x xd => ((comp x).mp xd).1,
      C,cc,fun x xa xc => (comp x).mpr ⟨stat.1 x xa,avoid x xa xc⟩⟩)

/-- Goldberg 4.12 in the same literal Atomic interface used by Q5.1,
now on the ordinal and ordinary generated club filter itself. -/
theorem ordinary_club_filter_atomic_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ F, Oc_club_filter_d δ F → Atomic M δ F := by
  obtain ⟨bound,ob,lb,atoms⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  refine ⟨bound,ob,lb,fun δ reg bd F read T td pos => ?_⟩
  have wδ := reg.1.1.transitive bound bd ω (ob.transitive lam lb ω rb.2.1)
  have stat : Oc_stationary_d δ T := ⟨td,fun C cc =>
    (pos C ((read C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩)).imp fun x h => ⟨h.2,h.1⟩⟩
  obtain ⟨A,sub,st,atm⟩ := atoms δ reg bd T stat
  have ap : Pos M F A := by
    intro B BF
    obtain ⟨_,C,cc,cb⟩ := (read B).mp BF
    obtain ⟨x,xa,xc⟩ := st.2 C cc
    exact ⟨x,cb x xc,xa⟩
  obtain ⟨U,slice⟩ := oc_slice_exists_l z δ A
  have ult := stationary_atom_slice_maximal z hw wδ reg st atm slice
  refine ⟨A,sub,ap,U,ult,fun B => ?_⟩
  refine ⟨fun BU => ?_,fun ⟨bs,C,CF,cut⟩ => ?_⟩
  · obtain ⟨bs,C,cc,cut⟩ := (slice B).mp BU
    exact ⟨bs,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩,fun x xc xa => cut x xa xc⟩
  · obtain ⟨_,D,dc,dcC⟩ := (read C).mp CF
    exact (slice B).mpr ⟨bs,D,dc,fun x xa xd => cut x (dcC x xd) xa⟩

#print axioms thin_stationary_atomic_cover_of_rankBerkeley
#print axioms ordinary_stationary_atomic_of_rankBerkeley
#print axioms stationary_atom_slice_maximal
#print axioms ordinary_club_filter_atomic_of_rankBerkeley

end Goldberg.Internal
