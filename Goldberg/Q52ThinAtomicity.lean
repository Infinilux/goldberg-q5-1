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


/-- Limit-only atom representatives are essential at cf ω, where
reflection can depend on a nonstationary set of successor ordinals. -/
set_predicate LimitStationaryAtom / limitStationaryAtom_m (δ A) in M :=
  ⟪Oc_stationary_d(δ,A) ∧ (∀ a ∈ A, Formula.satisfies_isLimitOrdinal_iff(a)) ∧
    ∀ B, B ⊆ δ → ¬ Oc_splits_d(δ,A,B)⟫

set_predicate ClubFullyReflects / clubFullyReflects_m (δ A B) in M :=
  ⟪∃ C, Oc_club_d(δ,C) ∧ ∀ a ∈ B, a ∈ C → StationaryCut(A,a)⟫

theorem limit_atom_representative
    {ω δ F A : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F)
    (st : Oc_stationary_d δ A)
    (atm : ∀ B, M.MemberSubset B δ → ¬ Oc_splits_d δ A B) :
    ∃ B, LimitStationaryAtom δ B ∧ Same M F A B := by
  have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  obtain ⟨L,lc,_,lim⟩ := club_accumulation z hw wδ reg dc
  obtainₛ B,br := ⟪a ∈ A | a ∈ L⟫
  have bst : Oc_stationary_d δ B := by
    refine ⟨fun a ab => st.1 a ((br a).mp ab).1,fun C cc => ?_⟩
    obtain ⟨D,dc,dr⟩ := oc_inter_club_l J z hw wδ reg cc lc
    obtain ⟨a,aa,aD⟩ := st.2 D dc
    exact ⟨a,(br a).mpr ⟨aa,((dr a).mp aD).2⟩,((dr a).mp aD).1⟩
  have batom : ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ B T := by
    intro T td split
    exact atm T td ⟨td,fun D dc => by
      obtain ⟨⟨a,ab,ad,at'⟩,b,bb,bd,bt⟩ := split.2 D dc
      exact ⟨⟨a,((br a).mp ab).1,ad,at'⟩,b,((br b).mp bb).1,bd,bt⟩⟩
  exact ⟨B,⟨bst,fun a ab => lim a ((br a).mp ab).2,batom⟩,
    ⟨L,(read L).mpr ⟨lc.1.1,L,lc,fun _ h => h⟩,
    fun a al => ⟨fun aa => (br a).mpr ⟨aa,al⟩,fun ab => ((br a).mp ab).1⟩⟩⟩

/-- A slice is unchanged when its actual support is changed modulo
ordinary club. This is a precise equality of filter sets. -/
theorem atom_slice_eq_of_same
    {ω δ F A B U V : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F)
    (same : Same M F A B) (u : Oc_slice_d δ A U) (v : Oc_slice_d δ B V) : U = V := by
  obtain ⟨D,DF,dr⟩ := same
  obtain ⟨_,E,ec,ed⟩ := (read D).mp DF
  apply z.1.eq_of_same_members U V
  intro T
  constructor
  · intro TU
    obtain ⟨td,C,cc,sub⟩ := (u T).mp TU
    obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wδ reg ec cc
    exact (v T).mpr ⟨td,L,lc,fun x xb xl => sub x
      ((dr x (ed x ((lr x).mp xl).1)).mpr xb) ((lr x).mp xl).2⟩
  · intro TV
    obtain ⟨td,C,cc,sub⟩ := (v T).mp TV
    obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wδ reg ec cc
    exact (u T).mpr ⟨td,L,lc,fun x xa xl => sub x
      ((dr x (ed x ((lr x).mp xl).1)).mp xa) ((lr x).mp xl).2⟩

theorem same_of_equal_atom_slice
    {ω δ F A B U : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F)
    (ad : M.MemberSubset A δ) (bd : M.MemberSubset B δ)
    (u : Oc_slice_d δ A U) (v : Oc_slice_d δ B U) : Same M F A B := by
  have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  have AU := (u A).mpr ⟨ad,δ,dc,fun _ h _ => h⟩
  have BU := (v B).mpr ⟨bd,δ,dc,fun _ h _ => h⟩
  obtain ⟨_,C,cc,ba⟩ := (u B).mp BU
  obtain ⟨_,D,dd,ab⟩ := (v A).mp AU
  obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wδ reg cc dd
  exact ⟨L,(read L).mpr ⟨lc.1.1,L,lc,fun _ h => h⟩,fun x xl =>
    ⟨fun xa => ba x xa ((lr x).mp xl).1,fun xb => ab x xb ((lr x).mp xl).2⟩⟩

/-- All ordinary atom slices, not merely a chosen subfamily of them,
form one actual wellordered set. Completeness of these filters is
not assumed in their definition. A stationary-hitting ultrafilter
is uniquely the given atom's slice. -/
theorem ordinary_atom_slices_wellordered_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∃ L r, M.IsSetCodedWellOrder J r L ∧
        (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) ∧
        (∀ U, M.mem U L → KetWfFilter (M := M) δ U ∧ Maximal_d (ℳ := M) δ U ∧
          ∀ C, Oc_club_d δ C → M.mem C U) := by
  obtain ⟨bound,ob,lb,full⟩ := wellordered_full_stationary_measures_of_rankBerkeley z hw rb
  refine ⟨bound,ob,lb,fun δ reg bd => ?_⟩
  obtain ⟨L₀,r₀,_,ν,ord₀,_,_,_,all,hit⟩ := full δ reg bd
  obtainₛ L,lr := ⟪U ∈ L₀ | ∃ A, LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U)⟫
  have lsub : M.MemberSubset L L₀ := fun U UL => ((lr U).mp UL).1
  obtainₛ r,rr,hr := ⟪U,V ∈ L | rd_entry0_sat_l(U,V,r₀)⟫ using J
  have ord : M.IsSetCodedWellOrder J r L := by
    refine ⟨⟨rr.1,⟨fun U UL e => ord₀.irrefl (lsub U UL) ((hr U U).mp e).2.2,?_⟩,?_⟩,?_⟩
    · intro A AL B BL C CL ab bc
      exact (hr A C).mpr ⟨AL,CL,ord₀.trans (lsub A AL) (lsub B BL) (lsub C CL)
        ((hr A B).mp ab).2.2 ((hr B C).mp bc).2.2⟩
    · intro A AL B BL
      rcases ord₀.compare (lsub A AL) (lsub B BL) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((hr A B).mpr ⟨AL,BL,lt⟩))
      · exact .inr (.inr ((hr B A).mpr ⟨BL,AL,gt⟩))
    · intro T tL ne
      obtain ⟨U,UT,min⟩ := ord₀.least T (fun x hx => lsub x (tL x hx)) ne
      exact ⟨U,UT,fun V VT => (min V VT).elim Or.inl
        (fun r => .inr ((hr U V).mpr ⟨tL U UT,tL V VT,r⟩))⟩
  refine ⟨L,r,ord,fun U => ⟨fun UL => ((lr U).mp UL).2,?_⟩,fun U UL => ?_⟩
  · rintro ⟨A,atm,sl⟩
    obtain ⟨V,VL,AV⟩ := hit A atm.1
    obtain ⟨ult,_,_,clubs⟩ := all V VL
    have sl' := ordinary_club_extension_equals_atom ult.1 ult.2.1 clubs AV atm.2.2
    have eq := z.1.eq_of_same_members V U (fun B => (sl' B).trans (sl B).symm)
    exact (lr U).mpr ⟨eq ▸ VL,A,atm,sl⟩
  · obtain ⟨ult,_,wf,clubs⟩ := all U (lsub U UL)
    exact ⟨⟨ult.1,ult.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr (wf ξ oξ)⟩,ult,clubs⟩

/-- Full reflection on limit-only stationary representatives is
invariant under changes modulo club. This uses local intersections
at possibly singular ordinals of uncountable cofinality. -/
theorem club_intersection_at_uncountable_cf
    {ω κ α C D : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (cf : M.IsCofinality J κ α) (cc : Oc_club_d α C) (dc : Oc_club_d α D) :
    ∃ E, Oc_club_d α E ∧ ∀ x, M.mem x E ↔ M.mem x C ∧ M.mem x D := by
  obtainₛ E,er := ⟪x ∈ C | x ∈ D⟫
  refine ⟨E,⟨⟨fun x xE => cc.1.1 x ((er x).mp xE).1,?_⟩,?_⟩,er⟩
  · intro a aα acc
    have move {B : M.Domain} (sub : M.MemberSubset E B) : Oc_acc_d B a := by
      obtain ⟨x,xa,xE⟩ := acc.1
      exact ⟨⟨x,xa,sub x xE⟩,fun t ta => (acc.2 t ta).imp fun y h => ⟨h.1,h.2.1,sub y h.2.2⟩⟩
    exact (er a).mpr ⟨cc.1.2 a aα (move (fun x xE => ((er x).mp xE).1)),
      dc.1.2 a aα (move (fun x xE => ((er x).mp xE).2))⟩
  · intro a aα
    obtain ⟨b,bα,ab,bc,bd⟩ := oc_common_acc_l J z hw wκ cf cc.1.1 dc.1.1 cc.2 dc.2 aα
    exact ⟨b,(er b).mpr ⟨cc.1.2 b bα bc,dc.1.2 b bα bd⟩,ab⟩

theorem stationary_cut_same_limit_atoms_on_club
    {ω δ F A B : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F)
    (al : ∀ x, M.mem x A → M.IsLimitOrdinal x)
    (bl : ∀ x, M.mem x B → M.IsLimitOrdinal x)
    (same : Same M F A B) :
    ∃ D, Oc_club_d δ D ∧ ∀ a, M.mem a D → (StationaryCut A a ↔ StationaryCut B a) := by
  obtain ⟨C,CF,cr⟩ := same
  obtain ⟨_,E,ec,ecC⟩ := (read C).mp CF
  obtain ⟨D,dc,dr⟩ := accumulation_club_of_unbounded_cf z hw wδ reg ec.1.1 ec.2
  refine ⟨D,dc,fun a ad => ?_⟩
  obtain ⟨aδ,acc⟩ := (dr a).mp ad
  have oa := (reg.1.1.mem aδ)
  have lim := acc.limit_l oa
  obtainₛ E₀,e₀r := ⟪x ∈ E | x ∈ a⟫
  have e₀c : Oc_club_d a E₀ := by
    refine ⟨⟨fun x h => ((e₀r x).mp h).2,?_⟩,fun x xa => ?_⟩
    · intro b ba bacc
      have bδ := reg.1.1.transitive a aδ b ba
      have sub : M.MemberSubset E₀ E := fun x h => ((e₀r x).mp h).1
      obtain ⟨v,vb,vE⟩ := bacc.1
      exact (e₀r b).mpr ⟨ec.1.2 b bδ
        ⟨⟨v,vb,sub v vE⟩,fun t tb => (bacc.2 t tb).imp fun x h => ⟨h.1,h.2.1,sub x h.2.2⟩⟩,ba⟩
    · obtain ⟨x,xa',tx,xE⟩ := acc.2 x xa
      exact ⟨x,(e₀r x).mpr ⟨xE,xa'⟩,tx⟩
  have move {S T : M.Domain} (sl : ∀ x, M.mem x S → M.IsLimitOrdinal x)
      (inc : ∀ x, M.mem x E → M.mem x S → M.mem x T) :
      StationaryCut S a → StationaryCut T a := by
    intro st
    obtain ⟨κ,cf⟩ := ZF.cofinality_exists_l J z lim
    have wκ := limit_stationary_cut_uncountable_cf z hw cf sl st
    intro B bc
    obtain ⟨H,hc,hr⟩ := club_intersection_at_uncountable_cf z hw wκ cf bc e₀c
    obtain ⟨x,xH,xS⟩ := st H hc
    exact ⟨x,((hr x).mp xH).1,inc x ((e₀r x).mp ((hr x).mp xH).2).1 xS⟩
  exact ⟨move al (fun x xE xa => (cr x (ecC x xE)).mp xa),
    move bl (fun x xE xb => (cr x (ecC x xE)).mpr xb)⟩

/-- Reflection is well-defined on the actual atom classes once the
representatives are normalized to limit ordinals. -/
theorem club_fully_reflects_same_limit_atoms
    {ω δ F A B A' B' : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F)
    (al : ∀ a, M.mem a A → M.IsLimitOrdinal a)
    (a'l : ∀ a, M.mem a A' → M.IsLimitOrdinal a)
    (aa : Same M F A A') (bb : Same M F B B') :
    ClubFullyReflects δ A B ↔ ClubFullyReflects δ A' B' := by
  obtain ⟨D,dc,cut⟩ := stationary_cut_same_limit_atoms_on_club z hw wδ reg read al a'l aa
  obtain ⟨C,CF,cr⟩ := bb
  obtain ⟨_,E,ec,ecC⟩ := (read C).mp CF
  have move {S T S' T' : M.Domain}
      (compare : ∀ a, M.mem a D → StationaryCut S a → StationaryCut S' a)
      (same : ∀ a, M.mem a E → M.mem a T' → M.mem a T) :
      ClubFullyReflects δ S T → ClubFullyReflects δ S' T' := by
    rintro ⟨L,lc,ref⟩
    obtain ⟨H,hc,hr⟩ := oc_inter_club_l J z hw wδ reg dc ec
    obtain ⟨I,ic,ir⟩ := oc_inter_club_l J z hw wδ reg hc lc
    exact ⟨I,ic,fun a at' ai => compare a (((hr a).mp ((ir a).mp ai).1).1)
      (ref a (same a (((hr a).mp ((ir a).mp ai).1).2) at') ((ir a).mp ai).2)⟩
  exact ⟨move (fun a ad => (cut a ad).mp) (fun a ae ab => (cr a (ecC a ae)).mpr ab),
    move (fun a ad => (cut a ad).mpr) (fun a ae ab => (cr a (ecC a ae)).mp ab)⟩

#print axioms limit_atom_representative
#print axioms atom_slice_eq_of_same
#print axioms same_of_equal_atom_slice
#print axioms ordinary_atom_slices_wellordered_of_rankBerkeley
#print axioms club_fully_reflects_same_limit_atoms


/-- The generated ordinary club filter is proper in bare ZF on a
regular uncountable ordinal. -/
theorem exact_ordinary_club_filter_proper
    {ω δ F : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F) :
    IsFilter_d (ℳ := M) δ F ∧ Proper_d F := by
  have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  refine ⟨⟨fun B BF => ((read B).mp BF).1,(read δ).mpr ⟨dc.1.1,δ,dc,fun _ h => h⟩,?_,?_⟩,?_⟩
  · intro B D BF bd dd
    obtain ⟨_,C,cc,cb⟩ := (read B).mp BF
    exact (read D).mpr ⟨dd,C,cc,fun x xc => bd x (cb x xc)⟩
  · intro B D BF DF
    obtain ⟨_,C,cc,cb⟩ := (read B).mp BF
    obtain ⟨_,E,ec,ed⟩ := (read D).mp DF
    obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wδ reg cc ec
    exact ⟨L,(read L).mpr ⟨lc.1.1,L,lc,fun _ h => h⟩,
      fun x xl => cb x ((lr x).mp xl).1,fun x xl => ed x ((lr x).mp xl).2⟩
  · intro B BF
    obtain ⟨_,C,cc,cb⟩ := (read B).mp BF
    obtain ⟨a,aδ⟩ := reg.isLimitOrdinal.2.1
    obtain ⟨v,vc,_⟩ := cc.2 a aδ
    exact ⟨v,cb v vc⟩

theorem filter_class_members_same {δ F P Q q A B : M.Domain}
    (fil : IsFilter_d (ℳ := M) δ F) (hq : FilterQuotient (M := M) P F Q)
    (qq : M.mem q Q) (aq : M.mem A q) (bq : M.mem B q) : Same M F A B := by
  obtain ⟨R,_,rr⟩ := (hq q).mp qq
  exact compose fil (turn ((rr A).mp aq).2) ((rr B).mp bq).2

include z in
theorem filter_class_eq_of_members_same {δ F P Q q r A B : M.Domain}
    (fil : IsFilter_d (ℳ := M) δ F) (hq : FilterQuotient (M := M) P F Q)
    (qq : M.mem q Q) (rq : M.mem r Q) (aq : M.mem A q) (br : M.mem B r)
    (same : Same M F A B) : q = r := by
  obtain ⟨R,_,rr⟩ := (hq q).mp qq
  obtain ⟨S,_,sr⟩ := (hq r).mp rq
  have rs := compose fil (compose fil ((rr A).mp aq).2 same) (turn ((sr B).mp br).2)
  exact z.1.eq_of_same_members q r (fun T =>
    ⟨fun Tq => (sr T).mpr ⟨((rr T).mp Tq).1,compose fil (turn rs) ((rr T).mp Tq).2⟩,
      fun Tr => (rr T).mpr ⟨((sr T).mp Tr).1,compose fil rs ((sr T).mp Tr).2⟩⟩)

/-- Distinct ordinary atom slices comparable in the embedding order
give full stationary reflection in that direction. -/
theorem distinct_atom_slices_embedding_reflects
    {ω δ A B U V : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ)
    (uu : Maximal_d (ℳ := M) δ U) (vu : Maximal_d (ℳ := M) δ V)
    (clubs : ∀ C, Oc_club_d δ C → M.mem C V)
    (ast : Oc_stationary_d δ A) (bst : Oc_stationary_d δ B)
    (slA : Oc_slice_d δ A U) (slB : Oc_slice_d δ B V)
    (ne : U ≠ V) (le : KetEmbeddingLe J ω δ U V) :
    ClubFullyReflects δ A B := by
  obtain ⟨P,c,R,j,pow,src,map,_,cmp⟩ := le
  rcases ketonen_embedding_stationary_reflection z hw wδ reg pow src map uu.1 vu.1 vu.2.1 clubs cmp with sub | ref
  · exact (ne (z.1.eq_of_same_members U V (fun x => ⟨sub x,uu.2.2 V vu.1 vu.2.1 sub x⟩))).elim
  · have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
    have AU := (slA A).mpr ⟨ast.1,δ,dc,fun _ h _ => h⟩
    have BV := (slB B).mpr ⟨bst.1,δ,dc,fun _ h _ => h⟩
    obtainₛ H,hr := ⟪a ∈ B | StationaryCut(A,a)⟫
    have hv : M.mem H V := by
      classical
      apply Classical.byContradiction
      intro no
      obtainₛ E,er := ⟪a ∈ δ | a ∉ H⟫
      have EV := (maximal_decides_d (ZF.modelsKP z) pow vu
        (fun a ah => bst.1 a ((hr a).mp ah).1) er).resolve_left no
      obtain ⟨T,TV,tB,tE⟩ := vu.1.2.2.2 B E BV EV
      obtain ⟨x,xt,cut⟩ := ref A T AU TV
      exact ((er x).mp (tE x xt)).2 ((hr x).mpr ⟨tB x xt,cut⟩)
    obtain ⟨_,C,cc,sub⟩ := (slB H).mp hv
    exact ⟨C,cc,fun a aB aC => ((hr a).mp (sub a aB aC)).2⟩

/-- Actual club-atom quotient classes have a canonical bijection to the
wellordered family of all their slices. Every assertion concerns
the actual quotient by the ordinary club filter, not a list of
arbitrarily chosen representatives. -/
theorem ordinary_atom_classes_bijection_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ F, Oc_club_filter_d δ F →
        ∃ P Q K L r h, M.IsPowerSetOf P δ ∧ FilterQuotient (M := M) P F Q ∧
          (∀ q, M.mem q K ↔ M.mem q Q ∧ ∃ A, M.mem A q ∧ LimitStationaryAtom δ A) ∧
          M.IsSetCodedWellOrder J r L ∧
          (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) ∧
          (∀ U, M.mem U L → KetWfFilter (M := M) δ U ∧ Maximal_d (ℳ := M) δ U ∧
            ∀ C, Oc_club_d δ C → M.mem C U) ∧
          M.IsSetBijectionFromTo J h K L ∧
          (∀ q U, M.PairMember J q U h ↔ M.mem q K ∧
            ∃ A, M.mem A q ∧ LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) := by
  obtain ⟨bound,ob,lb,full⟩ := ordinary_atom_slices_wellordered_of_rankBerkeley z hw rb
  refine ⟨bound,ob,lb,fun δ reg bd F read => ?_⟩
  have wδ := reg.1.1.transitive bound bd ω (ob.transitive lam lb ω rb.2.1)
  obtain ⟨fil,_⟩ := exact_ordinary_club_filter_proper z hw wδ reg read
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtain ⟨Q,hQ⟩ := filterQuotient_exists z P F
  obtainₛ K,kr := ⟪q ∈ Q | ∃ A ∈ q, LimitStationaryAtom(δ,A)⟫
  obtain ⟨L,r,ord,lr,members⟩ := full δ reg bd
  obtainₛ (point) h,hf,hr := ⟪q ∈ K ↦ U ∈ L |
    ∃ A ∈ q, LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U)⟫ using J
  case value =>
    intro q qK
    obtain ⟨_,A,aq,atm⟩ := (kr q).mp qK
    obtain ⟨U,sl⟩ := oc_slice_exists_l z δ A
    refine ⟨U,(lr U).mpr ⟨A,atm,sl⟩,⟨A,aq,atm,sl⟩,?_⟩
    intro V ⟨B,bq,bb,slB⟩
    exact atom_slice_eq_of_same z hw wδ reg read
      (filter_class_members_same fil hQ ((kr q).mp qK).1 aq bq) sl slB
  have inj : M.IsSetInjectionFromTo J h K L := by
    refine ⟨hf,fun q r U qU rU => ?_⟩
    obtain ⟨qK,A,aq,aa,slA⟩ := (hr q U).mp qU
    obtain ⟨rK,B,br,bb,slB⟩ := (hr r U).mp rU
    exact filter_class_eq_of_members_same z fil hQ ((kr q).mp qK).1 ((kr r).mp rK).1 aq br
      (same_of_equal_atom_slice z hw wδ reg read aa.1.1 bb.1.1 slA slB)
  have onto : M.IsSetSurjectiveOnto J h K L := by
    intro U UL
    obtain ⟨A,atm,sl⟩ := (lr U).mp UL
    obtain ⟨q,qQ,aq⟩ := class_exists_and_mem z hQ ((pow A).mpr atm.1.1)
      ⟨δ,fil.2.1,fun _ _ => Iff.rfl⟩
    have qK := (kr q).mpr ⟨qQ,A,aq,atm⟩
    exact ⟨q,qK,(hr q U).mpr ⟨qK,A,aq,atm,sl⟩⟩
  exact ⟨P,Q,K,L,r,h,pow,hQ,kr,ord,lr,members,⟨inj,onto⟩,hr⟩

/-- Goldberg 4.13: any family of pairwise reflection-incomparable
actual quotient classes of ordinary club atoms injects into λ.
Reflection is taken on their limit-ordinal representatives, and
the preceding invariance theorem shows independence of that choice. -/
theorem ordinary_atom_reflection_antichain_bound_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ F P Q I, Oc_club_filter_d δ F → M.IsPowerSetOf P δ →
        FilterQuotient (M := M) P F Q → M.MemberSubset I Q →
        (∀ q, M.mem q I → ∃ A, M.mem A q ∧ LimitStationaryAtom δ A) →
        (∀ q r A B, M.mem q I → M.mem r I → q ≠ r → M.mem A q → M.mem B r →
          LimitStationaryAtom δ A → LimitStationaryAtom δ B → ¬ ClubFullyReflects δ A B) →
        M.CardinalLessOrEqual J I lam := by
  obtain ⟨bound,ob,lb,full⟩ := ordinary_atom_classes_bijection_of_rankBerkeley z hw rb
  refine ⟨bound,ob,lb,fun δ reg bd F P Q I read pow hQ iQ atomClasses antiRef => ?_⟩
  have wδ := reg.1.1.transitive bound bd ω (ob.transitive lam lb ω rb.2.1)
  obtain ⟨P',Q',K,L,r,h,pow',hQ',kr,ordL,lr,members,bij,hr⟩ := full δ reg bd F read
  obtain rfl := z.1.eq_of_same_members P' P (fun B => (pow' B).trans (pow B).symm)
  obtain rfl := filterQuotient_unique z hQ hQ'
  have iK : M.MemberSubset I K := fun q qI => (kr q).mpr ⟨iQ q qI,atomClasses q qI⟩
  obtainₛ S,sr := ⟪U ∈ L | ∃ q ∈ I, rd_entry0_sat_l(q,U,h)⟫ using J
  have sL : M.MemberSubset S L := fun U US => ((sr U).mp US).1
  obtainₛ rS,rr,rs := ⟪U,V ∈ S | rd_entry0_sat_l(U,V,r)⟫ using J
  have ordS : M.IsSetCodedWellOrder J rS S := by
    refine ⟨⟨rr.1,⟨fun U US e => ordL.irrefl (sL U US) ((rs U U).mp e).2.2,?_⟩,?_⟩,?_⟩
    · intro A AS B BS C CS ab bc
      exact (rs A C).mpr ⟨AS,CS,ordL.trans (sL A AS) (sL B BS) (sL C CS)
        ((rs A B).mp ab).2.2 ((rs B C).mp bc).2.2⟩
    · intro A AS B BS
      rcases ordL.compare (sL A AS) (sL B BS) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((rs A B).mpr ⟨AS,BS,lt⟩))
      · exact .inr (.inr ((rs B A).mpr ⟨BS,AS,gt⟩))
    · intro T tS ne
      obtain ⟨U,UT,min⟩ := ordL.least T (fun x hx => sL x (tS x hx)) ne
      exact ⟨U,UT,fun V VT => (min V VT).elim Or.inl
        (fun r => .inr ((rs U V).mpr ⟨tS U UT,tS V VT,r⟩))⟩
  have anti : KetEmbeddingAntichain J ω δ S := by
    refine ⟨fun U US => ⟨(members U (sL U US)).1,(members U (sL U US)).2.1⟩,
      fun U US V VS le => ?_⟩
    apply Classical.byContradiction
    intro neq
    have ne : U ≠ V := fun eq => neq (eq ▸ fun _ => Iff.rfl)
    obtain ⟨_,q,qI,qU⟩ := (sr U).mp US
    obtain ⟨_,p,pI,pV⟩ := (sr V).mp VS
    have qp : q ≠ p := fun eq => ne (bij.1.1.1.2 q U V qU (eq.symm ▸ pV))
    obtain ⟨_,A,aq,aa,slA⟩ := (hr q U).mp qU
    obtain ⟨_,B,bp,bb,slB⟩ := (hr p V).mp pV
    exact antiRef q p A B qI pI qp aq bp aa bb
      (distinct_atom_slices_embedding_reflects z hw wδ reg
        (members U (sL U US)).2.1 (members V (sL V VS)).2.1
        (members V (sL V VS)).2.2 aa.1 bb.1 slA slB ne le)
  obtain ⟨j,ji⟩ := ketonen_embedding_antichain_bound z hw rb reg.1.1 anti ordS
  obtainₛ k,kf,kk := ⟪q ∈ I ↦ U ∈ S | rd_entry0_sat_l(q,U,h)⟫ using J
  · intro q qI
    obtain ⟨U,_,qU⟩ := bij.1.1.2.2 q (iK q qI)
    exact ⟨U,qU⟩
  · intro q _ U V qU qV
    exact bij.1.1.1.2 q U V qU qV
  · intro q U qI qU
    exact (sr U).mpr ⟨bij.1.1.output_mem_of_pairMember qU,q,qI,qU⟩
  have ki : M.IsSetInjectionFromTo J k I S := ⟨kf,fun q p U qu pu =>
    bij.1.2 q p U ((kk q U).mp qu).2 ((kk p U).mp pu).2⟩
  exact ZF.exists_compositionInjection z J ki ji

#print axioms exact_ordinary_club_filter_proper
#print axioms distinct_atom_slices_embedding_reflects
#print axioms ordinary_atom_classes_bijection_of_rankBerkeley
#print axioms ordinary_atom_reflection_antichain_bound_of_rankBerkeley


private set_predicate EqualAtomAgreement / equalAtomAgreement_m (δ A B C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ δ ∧ (x ∈ A ↔ x ∈ B)⟫

/-- A small actual family of representations of one ordinary club atom
has a union still representing that atom. There is no choice of a
separate agreement club for each representative. -/
theorem small_union_same_atom_slices
    {ω δ ε F R PR U : M.Domain} (hw : M.IsOmega ω)
    (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (oe : M.IsOrdinal ε)
    (fil : IsFilter_d (ℳ := M) δ F) (comp : OrdComplete z ε F)
    (read : Oc_club_filter_d δ F)
    (small : ¬ M.CardinalLessOrEqual J ε PR) (powR : M.IsPowerSetOf PR R)
    (all : ∀ A, M.mem A R → LimitStationaryAtom δ A ∧ Oc_slice_d δ A U)
    (ne : ∃ A, M.mem A R) :
    ∃ B, M.IsUnionOf B R ∧ LimitStationaryAtom δ B ∧ Oc_slice_d δ B U := by
  obtain ⟨A,AR⟩ := ne
  obtain ⟨aa,slA⟩ := all A AR
  have agreement T (TR : M.mem T R) : ∃ E, M.mem E F ∧ EqualAtomAgreement δ A T E := by
    obtain ⟨ta,slT⟩ := all T TR
    obtain ⟨C,CF,cr⟩ := same_of_equal_atom_slice z hw wδ reg read aa.1.1 ta.1.1 slA slT
    obtainₛ E,er := ⟪x ∈ δ | x ∈ A ↔ x ∈ T⟫
    refine ⟨E,fil.2.2.1 C E CF (fun x xc => (er x).mpr ⟨fil.1 C CF x xc,cr x xc⟩)
      (fun x xe => ((er x).mp xe).1),er⟩
  obtainₛ (point) f,ff,fr := ⟪T ∈ R ↦ E ∈ F | EqualAtomAgreement(δ,A,T,E)⟫ using J
  case unique =>
    intro T _ E D er dr
    exact z.1.eq_of_same_members E D (fun x => (er x).trans (dr x).symm)
  case bound =>
    intro T E TR er
    obtain ⟨D,DF,dr⟩ := agreement T TR
    exact (z.1.eq_of_same_members E D (fun x => (er x).trans (dr x).symm)).symm ▸ DF
  obtainₛ H,hr := ⟪ranₛ(f)⟫ via ff
  have fH : M.IsSetFunctionFromTo J f R H := ⟨ff.1,ff.2.1,fun T TR => by
    obtain ⟨E,_,TE⟩ := ff.2.2 T TR
    exact ⟨E,(hr E).mpr ⟨T,TE⟩,TE⟩⟩
  have fonto : M.IsSetSurjectiveOnto J f R H := fun E EH =>
    ((hr E).mp EH).imp fun T TE => ⟨ff.input_mem_of_pairMember TE,TE⟩
  obtainₛ PH,ph := ⟪𝒫(H)⟫
  have noH : ¬ M.CardinalLessOrEqual J ε PH := by
    intro ⟨i,ii⟩
    obtain ⟨j,ji⟩ := power_preimage_injection_of_onto z fH fonto ph powR
    exact small (ZF.exists_compositionInjection z J ii ji)
  obtain ⟨C,CF,sub⟩ := ordinal_filter_small_family_intersection z reg.1.1 oe fil comp
    (fun E EH => ((hr E).mp EH).elim fun T TE => ff.output_mem_of_pairMember TE) ph noH
  obtainₛ B,br := ⟪⋃R⟫
  have aB : M.MemberSubset A B := fun x xa => (br x).mpr ⟨A,AR,xa⟩
  have bδ : M.MemberSubset B δ := fun x xb => ((br x).mp xb).elim fun T h => (all T h.1).1.1.1 x h.2
  have bst : Oc_stationary_d δ B := ⟨bδ,fun D dc =>
    (aa.1.2 D dc).imp fun x h => ⟨aB x h.1,h.2⟩⟩
  have bl x (xb : M.mem x B) : M.IsLimitOrdinal x := by
    obtain ⟨T,TR,xt⟩ := (br x).mp xb
    exact (all T TR).1.2.1 x xt
  have same : Same M F A B := by
    refine ⟨C,CF,fun x xc => ⟨aB x,fun xb => ?_⟩⟩
    obtain ⟨T,TR,xt⟩ := (br x).mp xb
    obtain ⟨E,_,TE⟩ := ff.2.2 T TR
    exact ((((fr T E).mp TE).2 x).mp (sub E ((hr E).mpr ⟨T,TE⟩) x xc)).2.mpr xt
  have batom : ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ B T := by
    intro T td split
    obtain ⟨C,CF,cr⟩ := same
    obtain ⟨_,E,ec,ecC⟩ := (read C).mp CF
    apply aa.2.2 T td
    refine ⟨td,fun D dc => ?_⟩
    obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wδ reg dc ec
    obtain ⟨⟨x,xb,xl,xt⟩,y,yb,yl,yt⟩ := split.2 L lc
    exact ⟨⟨x,(cr x (ecC x ((lr x).mp xl).2)).mpr xb,((lr x).mp xl).1,xt⟩,
      y,(cr y (ecC y ((lr y).mp yl).2)).mpr yb,((lr y).mp yl).1,yt⟩
  obtain ⟨V,slB⟩ := oc_slice_exists_l z δ B
  have eq := atom_slice_eq_of_same z hw wδ reg read same slA slB
  exact ⟨B,br,⟨bst,bl,batom⟩,eq.symm ▸ slB⟩

set_predicate AtomRepresentatives / atomRepresentatives_m (δ i f P R) in M :=
  ⟪∀ A, A ∈ R ↔ A ∈ P ∧ ∃ U, rd_entry0_sat_l(i,U,f) ∧ LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U)⟫
#print axioms small_union_same_atom_slices


set_predicate AtomUnionRepresentative / atomUnionRepresentative_m (δ i f R B) in M :=
  ⟪∀ x, x ∈ B ↔ ∃ A ∈ R, ∃ U, rd_entry0_sat_l(i,U,f) ∧
    LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U) ∧ x ∈ A⟫

/-- Every actual countable family of atom slices has an actual table of
limit-ordinal representatives at sufficiently high regular δ. The
representative is the union of the appropriate row of a single
small hitting pool; no injection into an arbitrary powerset is
turned into a choice function. -/
theorem countable_atom_representatives_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ L f, M.IsSetFunctionFromTo J f ω L →
        (∀ i U, M.PairMember J i U f → ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) →
        ∃ P g, M.IsPowerSetOf P δ ∧ M.IsSetFunctionFromTo J g ω P ∧
          ∀ i U A, M.PairMember J i U f → M.PairMember J i A g →
            LimitStationaryAtom δ A ∧ Oc_slice_d δ A U := by
  let kp := ZF.modelsKP z
  obtain ⟨η,A,K,_,_,_,_,_,_,_,collect⟩ :=
    wellordered_collection_of_rankBerkeley z hw rb (hw.isOrdinal kp)
  obtainₛ PK,pk := ⟪𝒫(K)⟫
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber z J PK
  obtainₛ H,hH := ⟪{h,h}⟫
  obtain ⟨b,ob,lb,up⟩ := ordinal_member_bound z rb.1 H
  have hb := up h ((hH h).mpr (.inl rfl)) hh.1
  obtain ⟨ε,bε,oε,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  have hε := oε.transitive b bε h hb
  have lε := oε.transitive b bε lam lb
  have wε := oε.transitive lam lε ω rb.2.1
  refine ⟨ε,oε,lε,fun δ reg εδ L f ff family => ?_⟩
  have oδ := reg.1.1
  have wδ := oδ.transitive ε εδ ω wε
  obtain ⟨F,fil,_,fread,comp⟩ := ordinaryClubFilter_exists_and_complete z hw oε wε asc reg
    (oδ.transitive ε εδ)
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtainₛ PP,pp := ⟪𝒫(P)⟫
  have row i : ∃ T, AtomRepresentatives δ i f P T := by
    obtainₛ T,tr := ⟪A ∈ P | ∃ U, rd_entry0_sat_l(i,U,f) ∧ LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U)⟫
    exact ⟨T,tr⟩
  obtainₛ (point) u,uf,ur := ⟪i ∈ ω ↦ T ∈ PP | AtomRepresentatives(δ,i,f,P,T)⟫ using J
  case unique =>
    intro i _ T W tr wr
    exact z.1.eq_of_same_members T W (fun x => (tr x).trans (wr x).symm)
  case bound =>
    intro i T _ tr
    exact (pp T).mpr (fun x xt => ((tr x).mp xt).1)
  have positive i T (iT : M.PairMember J i T u) : ∃ A, M.mem A T := by
    obtain ⟨U,_,iU⟩ := ff.2.2 i (uf.input_mem_of_pairMember iT)
    obtain ⟨A,atm,sl⟩ := family i U iU
    exact ⟨A,(((ur i T).mp iT).2 A).mpr ⟨(pow A).mpr atm.1.1,U,iU,atm,sl⟩⟩
  obtain ⟨R,⟨k,ki⟩,hit,_⟩ := collect PP u uf positive
  have rowUnion i U (iU : M.PairMember J i U f) :
      ∃ B, AtomUnionRepresentative δ i f R B ∧ LimitStationaryAtom δ B ∧ Oc_slice_d δ B U := by
    obtainₛ W,wr := ⟪A ∈ R | LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U)⟫
    obtain ⟨T,_,iT⟩ := uf.2.2 i (ff.input_mem_of_pairMember iU)
    obtain ⟨C,CR,CT⟩ := hit i T iT
    obtain ⟨_,V,iV,atm,sl⟩ := (((ur i T).mp iT).2 C).mp CT
    obtain rfl := ff.1.2 i U V iU iV
    have cW := (wr C).mpr ⟨CR,atm,sl⟩
    obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection z J (fun A AW => ((wr A).mp AW).1)
    obtain ⟨q,qi⟩ := ZF.exists_compositionInjection z J ji ki
    obtainₛ PW,pw := ⟪𝒫(W)⟫
    obtain ⟨m,mi⟩ := ZF.power_injection_l J z pw pk qi
    have no : ¬ M.CardinalLessOrEqual J ε PW := by
      intro ⟨s,si⟩
      obtain ⟨t,ti⟩ := ZF.exists_inclusionInjection z J (oε.transitive h hε)
      obtain ⟨v,vi⟩ := ZF.exists_compositionInjection z J ti si
      exact hh.not_cardinalLessOrEqual kp (ZF.exists_compositionInjection z J vi mi)
    obtain ⟨B,br,ba,slB⟩ := small_union_same_atom_slices z hw wδ reg oε fil comp fread
      no pw (fun A AW => ((wr A).mp AW).2) ⟨C,cW⟩
    refine ⟨B,fun x => (br x).trans ?_,ba,slB⟩
    constructor
    · rintro ⟨A,AW,xA⟩
      obtain ⟨AR,aa,slA⟩ := (wr A).mp AW
      exact ⟨A,AR,U,iU,aa,slA,xA⟩
    · rintro ⟨A,AR,V,iV,aa,slA,xA⟩
      obtain rfl := ff.1.2 i U V iU iV
      exact ⟨A,(wr A).mpr ⟨AR,aa,slA⟩,xA⟩
  obtainₛ (point) g,gf,gr := ⟪i ∈ ω ↦ B ∈ P | AtomUnionRepresentative(δ,i,f,R,B)⟫ using J
  case value =>
    intro i iw
    obtain ⟨U,_,iU⟩ := ff.2.2 i iw
    obtain ⟨B,br,ba,sl⟩ := rowUnion i U iU
    exact ⟨B,(pow B).mpr ba.1.1,br,fun T tr =>
      z.1.eq_of_same_members B T (fun x => (br x).trans (tr x).symm)⟩
  refine ⟨P,g,pow,gf,fun i U A iU iA => ?_⟩
  obtain ⟨B,br,ba,sl⟩ := rowUnion i U iU
  obtain eq := z.1.eq_of_same_members A B (fun x => (((gr i A).mp iA).2 x).trans (br x).symm)
  exact eq.symm ▸ ⟨ba,sl⟩

#print axioms countable_atom_representatives_of_rankBerkeley


set_predicate OrdinarySliceReflects / ordinarySliceReflects_m (δ U V) in M :=
  ⟪∃ A B, LimitStationaryAtom(δ,A) ∧ LimitStationaryAtom(δ,B) ∧
    Oc_slice_d(δ,A,U) ∧ Oc_slice_d(δ,B,V) ∧ ClubFullyReflects(δ,A,B)⟫

set_predicate LeastReflectionPredecessor / leastReflectionPredecessor_m (δ r S U V) in M :=
  ⟪V ∈ S ∧ OrdinarySliceReflects(δ,V,U) ∧
    ∀ W ∈ S, OrdinarySliceReflects(δ,W,U) →
      (Formula.satisfies_extensionalEq_iff_eq(V,W) ∨ rd_entry0_sat_l(V,W,r))⟫

set_predicate ReflectionStepLarge / reflectionStepLarge_m (ω δ g i C) in M :=
  ⟪∃ j ∈ ω, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ A B, rd_entry0_sat_l(i,A,g) ∧ rd_entry0_sat_l(j,B,g) ∧
      ∀ x, x ∈ C ↔ x ∈ δ ∧ (x ∉ A ∨ StationaryCut(B,x))⟫

/-- The actual ordinary-atom reflection relation is internally
well-founded at sufficiently high regular δ. An apparent descending
sequence of slice filters can be converted to actual stationary sets
using the preceding countable representative theorem. One common
club and a least ordinal in the union of the sequence give the
contradiction, without dependent choice in the model. -/
theorem ordinary_atom_reflection_wellfounded_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∃ L r, M.IsSetCodedWellOrder J r L ∧
        (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) ∧
        ∀ S, M.MemberSubset S L → (∃ U, M.mem U S) →
          ∃ U, M.mem U S ∧ ∀ V, M.mem V S → ¬ OrdinarySliceReflects δ V U := by
  obtain ⟨b₁,o₁,l₁,slices⟩ := ordinary_atom_slices_wellordered_of_rankBerkeley z hw rb
  obtain ⟨b₂,o₂,_,reps⟩ := countable_atom_representatives_of_rankBerkeley z hw rb
  obtainₛ Q,qr := ⟪{b₂,b₂}⟫
  obtain ⟨b,ob,bb₁,up⟩ := ordinal_member_bound z o₁ Q
  have b₂b := up b₂ ((qr b₂).mpr (.inl rfl)) o₂
  have lb := ob.transitive b₁ bb₁ lam l₁
  obtain ⟨ε,bε,oε,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  have lε := oε.transitive b bε lam lb
  have wε := oε.transitive lam lε ω rb.2.1
  refine ⟨ε,oε,lε,fun δ reg εδ => ?_⟩
  have oδ := reg.1.1
  have bδ := oδ.transitive ε εδ b bε
  have wδ := oδ.transitive ε εδ ω wε
  obtain ⟨L,r,ord,lr,_⟩ := slices δ reg (oδ.transitive b bδ b₁ bb₁)
  obtain ⟨F,fil,_,fread,comp⟩ := ordinaryClubFilter_exists_and_complete z hw oε wε asc reg
    (oδ.transitive ε εδ)
  refine ⟨L,r,ord,lr,fun S sL ne => ?_⟩
  classical
  apply Classical.byContradiction
  intro no
  have predecessor U (US : M.mem U S) : ∃ V, M.mem V S ∧ OrdinarySliceReflects δ V U := by
    apply Classical.byContradiction
    exact fun h => no ⟨U,US,fun V VS rv => h ⟨V,VS,rv⟩⟩
  have leastPred U (US : M.mem U S) : ∃ V, LeastReflectionPredecessor δ r S U V := by
    obtainₛ T,tr := ⟪V ∈ S | OrdinarySliceReflects(δ,V,U)⟫
    obtain ⟨V,VS,ref⟩ := predecessor U US
    obtain ⟨W,WT,min⟩ := ord.least T (fun V VT => sL V ((tr V).mp VT).1)
      ⟨V,(tr V).mpr ⟨VS,ref⟩⟩
    exact ⟨W,((tr W).mp WT).1,((tr W).mp WT).2,fun V VS vr =>
      (min V ((tr V).mpr ⟨VS,vr⟩)).imp (z.1.eq_of_same_members W V) id⟩
  obtainₛ (point) k,kf,kr := ⟪U ∈ S ↦ V ∈ S | LeastReflectionPredecessor(δ,r,S,U,V)⟫ using J
  case unique =>
    intro U _ V W v w
    rcases v.2.2 W w.1 w.2.1 with eq | vw
    · exact eq
    · rcases w.2.2 V v.1 v.2.1 with eq | wv
      · exact eq.symm
      · exact (ord.irrefl (sL V v.1) (ord.trans (sL V v.1) (sL W w.1) (sL V v.1) vw wv)).elim
  case bound =>
    intro U V US vr
    exact vr.1
  obtain ⟨U,US⟩ := ne
  obtain ⟨f,ff,_,next⟩ := ZFC.iterate_l J z hw kf US
  have step i j U V (s : M.SuccessorOf j i) (iU : M.PairMember J i U f)
      (jV : M.PairMember J j V f) : OrdinarySliceReflects δ V U :=
    ((kr U V).mp (next i j U V s iU jV)).2.2.1
  obtain ⟨P,g,pow,gf,gr⟩ := reps δ reg (oδ.transitive b bδ b₂ b₂b) S f ff
    (fun i U iU => (lr U).mp (sL U (ff.output_mem_of_pairMember iU)))
  have ref i j A B (s : M.SuccessorOf j i) (iA : M.PairMember J i A g)
      (jB : M.PairMember J j B g) :
      LimitStationaryAtom δ A ∧ LimitStationaryAtom δ B ∧ ClubFullyReflects δ B A := by
    obtain ⟨U,_,iU⟩ := ff.2.2 i (gf.input_mem_of_pairMember iA)
    obtain ⟨V,_,jV⟩ := ff.2.2 j (gf.input_mem_of_pairMember jB)
    obtain ⟨aa,slA⟩ := gr i U A iU iA
    obtain ⟨bb,slB⟩ := gr j V B jV jB
    obtain ⟨B',A',bb',aa',slB',slA',ref⟩ := step i j U V s iU jV
    have sa := same_of_equal_atom_slice z hw wδ reg fread aa'.1.1 aa.1.1 slA' slA
    have sb := same_of_equal_atom_slice z hw wδ reg fread bb'.1.1 bb.1.1 slB' slB
    exact ⟨aa,bb,(club_fully_reflects_same_limit_atoms z hw wδ reg fread bb'.2.1 bb.2.1 sb sa).mp ref⟩
  have row i (iw : M.mem i ω) : ∃ C, M.mem C F ∧ ReflectionStepLarge ω δ g i C := by
    obtain ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain ⟨A,_,iA⟩ := gf.2.2 i iw
    obtain ⟨B,_,jB⟩ := gf.2.2 j jw
    obtain ⟨_,_,D,dc,dr⟩ := ref i j A B s iA jB
    obtainₛ C,cr := ⟪x ∈ δ | x ∉ A ∨ StationaryCut(B,x)⟫
    have CF := (fread C).mpr ⟨fun x xc => ((cr x).mp xc).1,D,dc,fun x xd => by
      refine (cr x).mpr ⟨dc.1.1 x xd,?_⟩
      by_cases xa : M.mem x A
      · exact .inr (dr x xa xd)
      · exact .inl xa⟩
    exact ⟨C,CF,j,jw,s,A,B,iA,jB,cr⟩
  have rowUnique {i C D : M.Domain} (cr : ReflectionStepLarge ω δ g i C)
      (dr : ReflectionStepLarge ω δ g i D) : C = D := by
    obtain ⟨j,_,ij,A,B,iA,jB,c⟩ := cr
    obtain ⟨j',_,ij',A',B',iA',jB',d⟩ := dr
    obtain rfl := z.1.eq_of_same_members j j' (fun x => (ij x).trans (ij' x).symm)
    obtain rfl := gf.1.2 i A A' iA iA'
    obtain rfl := gf.1.2 j B B' jB jB'
    exact z.1.eq_of_same_members C D (fun x => (c x).trans (d x).symm)
  obtainₛ (point) h,hf,hr := ⟪i ∈ ω ↦ C ∈ F | ReflectionStepLarge(ω,δ,g,i,C)⟫ using J
  case bound =>
    intro i C iw cr
    obtain ⟨D,DF,dr⟩ := row i iw
    exact rowUnique cr dr ▸ DF
  obtain ⟨T,TF,all⟩ := comp ω h wε hf
  obtain ⟨_,C,cc,ct⟩ := (fread T).mp TF
  obtain ⟨D,dc,dd⟩ := accumulation_club_of_unbounded_cf z hw wδ reg cc.1.1 cc.2
  obtainₛ Y,yr := ⟪a ∈ D | ∃ i ∈ ω, ∃ A, rd_entry0_sat_l(i,A,g) ∧ a ∈ A⟫ using J
  obtain ⟨i₀,_,iw⟩ := hw.1.1
  obtain ⟨A,_,iA⟩ := gf.2.2 i₀ iw
  obtain ⟨U,_,iU⟩ := ff.2.2 i₀ iw
  obtain ⟨a,aA,aD⟩ := (gr i₀ U A iU iA).1.1.2 D dc
  obtain ⟨α,αY,least⟩ := oδ.least_eq_l z.1 (fun a aY => dc.1.1 a ((yr a).mp aY).1)
    ⟨a,(yr a).mpr ⟨aD,i₀,iw,A,iA,aA⟩⟩
  obtain ⟨αD,i,iw,A,iA,αA⟩ := (yr α).mp αY
  obtain ⟨αδ,acc⟩ := (dd α).mp αD
  have αC := cc.1.2 α αδ acc
  obtain ⟨H,_,iH⟩ := hf.2.2 i iw
  obtain ⟨j,jw,s,A',B,iA',jB,cut⟩ := ((hr i H).mp iH).2
  obtain rfl := gf.1.2 i A A' iA iA'
  have αH := all i H iw iH α (ct α αC)
  have cutB := ((cut α).mp αH).2.resolve_left (fun na => na αA)
  have bb := (ref i j A B s iA jB).2.1
  obtain ⟨κ,cf⟩ := ZF.cofinality_exists_l J z (acc.limit_l (oδ.mem αδ))
  have wκ := limit_stationary_cut_uncountable_cf z hw cf bb.2.1 cutB
  obtainₛ C₀,c₀r := ⟪x ∈ α | x ∈ C⟫
  have c₀ub : Oc_unbounded_d α C₀ := fun t ta => by
    obtain ⟨x,xα,tx,xC⟩ := acc.2 t ta
    exact ⟨x,(c₀r x).mpr ⟨xα,xC⟩,tx⟩
  obtain ⟨D₀,d₀c,d₀r⟩ := accumulation_club_of_unbounded_cf z hw wκ cf
    (fun x xC₀ => ((c₀r x).mp xC₀).1) c₀ub
  obtain ⟨β,βD₀,βB⟩ := cutB D₀ d₀c
  obtain ⟨βα,acc'⟩ := (d₀r β).mp βD₀
  have βD := (dd β).mpr ⟨oδ.transitive α αδ β βα,by
    obtain ⟨x,xβ,xC₀⟩ := acc'.1
    exact ⟨⟨x,xβ,((c₀r x).mp xC₀).2⟩,fun t tβ =>
      (acc'.2 t tβ).imp fun x h => ⟨h.1,h.2.1,((c₀r x).mp h.2.2).2⟩⟩⟩
  rcases least β ((yr β).mpr ⟨βD,j,jw,B,jB,βB⟩) with eq | αβ
  · exact KP.mem_irrefl_d (ZF.modelsKP z) α (eq ▸ βα)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) α ((oδ.mem αδ).transitive β βα α αβ)

#print axioms ordinary_atom_reflection_wellfounded_of_rankBerkeley


/-- In addition to external existence of minimal elements, the normalized
reflection order itself and its ordinal rank belong to the original ZF
model. This is the rank of all ordinary atom classes, not only a single
cofinality stratum. -/
theorem ordinary_atom_reflection_rank_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∃ L r R η h, M.IsSetCodedWellOrder J r L ∧
        (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) ∧
        (∀ U V, Rd_entry_d U V R ↔ M.mem U L ∧ M.mem V L ∧ OrdinarySliceReflects δ U V) ∧
        Wf_rel_d L R ∧ M.IsOrdinal η ∧ M.IsSetFunctionFromTo J h L η ∧
        M.IsSetSurjectiveOnto J h L η ∧ Wr_d J L R h := by
  obtain ⟨bound,ob,lb,all⟩ := ordinary_atom_reflection_wellfounded_of_rankBerkeley z hw rb
  refine ⟨bound,ob,lb,fun δ reg bδ => ?_⟩
  obtain ⟨L,r,order,read,min⟩ := all δ reg bδ
  obtainₛ R,rr,readR := ⟪U,V ∈ L | OrdinarySliceReflects(δ,U,V)⟫ using J
  have wf : Wf_rel_d L R := fun S sub ne => by
    obtain ⟨U,US,least⟩ := min S sub ne
    exact ⟨U,US,fun V VS VU => least V VS ((readR V U).mp VU).2.2⟩
  obtain ⟨η,h,oη,hf,onto,wr⟩ := wr_exists_l J z wf
  exact ⟨L,r,R,η,h,order,read,readR,wf,oη,hf,onto,wr⟩

#print axioms ordinary_atom_reflection_rank_of_rankBerkeley


section SparseCodeLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SliceStratumName / sliceStratumName_m[𝒞] (δ θ X) in M using I :=
  ⟪∀ a, a ∈ X ↔ a ∈ δ ∧ isCof(θ,a)⟫

set_predicate SliceCofinalityChoice / sliceCofinalityChoice_m[𝒞] (ω a θ) in M using I :=
  ⟪(Formula.satisfies_isLimitOrdinal_iff(a) ∧ isCof(θ,a)) ∨
    (¬ Formula.satisfies_isLimitOrdinal_iff(a) ∧ Formula.satisfies_extensionalEq_iff_eq(θ,ω))⟫
end SparseCodeLanguage

/-- Full ordinal completeness, rather than normality, suffices to choose
one cofinality stratum at a carrier with no regular cardinal in [η, δ).
This uses the actual cofinality graph, not a choice of cofinal sequences. -/
theorem complete_limit_atom_selects_small_stratum
    {ω η δ A U : M.Domain} (oe : M.IsOrdinal η)
    (we : M.mem ω η) (ed : M.mem η δ) (reg : M.IsRegularCardinal J δ)
    (gap : ∀ t, M.mem t δ → M.MemberSubset η t → ¬ M.IsRegularCardinal J t)
    (aa : LimitStationaryAtom δ A) (sl : Oc_slice_d δ A U)
    (ult : Maximal_d (ℳ := M) δ U) (cp : OrdComplete z δ U) :
    ∃ θ X, M.mem θ η ∧ M.mem X U ∧ SliceStratumName J δ θ X ∧ M.IsRegularCardinal J θ := by
  let K := ZF.modelsKP z
  have oδ := reg.1.1
  have bound a t (ad : M.mem a δ) (lim : M.IsLimitOrdinal a)
      (co : M.IsCofinality J t a) : M.mem t η := by
    obtain ⟨f,ff⟩ := lim.hasCofinalOrdinalSequence_self z J
    have td : M.mem t δ := (co.minimal ⟨f,ff⟩).elim
      (fun eq => eq.symm ▸ ad) (fun ta => oδ.transitive a ad t ta)
    have tr := co.isRegularCardinal z J
    rcases KP.ordinal_trichotomy_l K tr.1.1 oe with eq | lt | gt
    · exact (gap t td (eq ▸ fun _ h => h) tr).elim
    · exact lt
    · exact (gap t td (tr.1.1.transitive η gt) tr).elim
  obtainₛ f,ff,fr := ⟪a ∈ δ ↦ θ ∈ η | SliceCofinalityChoice(ω,a,θ)⟫ using J
  case total =>
    intro a ad
    by_cases h : M.IsLimitOrdinal a
    · obtain ⟨t,co⟩ := ZF.cofinality_exists_l J z h
      exact ⟨t,.inl ⟨h,co⟩⟩
    · exact ⟨ω,.inr ⟨h,rfl⟩⟩
  case unique =>
    intro a _ t t' p p'
    rcases p with ⟨lim,co⟩ | ⟨no,eq⟩ <;>
      rcases p' with ⟨lim',co'⟩ | ⟨no',eq'⟩
    · exact co.eq co'
    · exact (no' lim).elim
    · exact (no lim').elim
    · exact eq.trans eq'.symm
  case bound =>
    intro a t ad p
    rcases p with ⟨lim,co⟩ | ⟨_,eq⟩
    · exact bound a t ad lim co
    · exact eq.symm ▸ we
  obtain ⟨S,SU,θ,read⟩ := large_constant_of_ordinal_complete z ult cp ed ff
  have top : Oc_club_d δ δ := ⟨⟨fun _ p => p,fun _ p _ => p⟩,reg.isLimitOrdinal.2.2⟩
  have AU := (sl A).mpr ⟨aa.1.1,δ,top,fun _ a _ => a⟩
  obtain ⟨T,TU,tS,tA⟩ := ult.1.2.2.2 S A SU AU
  have co a (ta : M.mem a T) : M.IsCofinality J θ a := by
    rcases ((fr a θ).mp (read a (tS a ta))).2 with ⟨_,co⟩ | ⟨no,_⟩
    · exact co
    · exact (no (aa.2.1 a (tA a ta))).elim
  obtain ⟨a,aT⟩ := ult.2.1 T TU
  have θe := ff.output_mem_of_pairMember (read a (tS a aT))
  obtainₛ X,xr := ⟪a ∈ δ | isCof(θ,a)⟫ using J
  have XU := ult.1.2.2.1 T X TU
    (fun a ta => (xr a).mpr ⟨aa.1.1 a (tA a ta),co a ta⟩) (fun a ax => ((xr a).mp ax).1)
  exact ⟨θ,X,θe,XU,xr,(co a aT).isRegularCardinal z J⟩

/- Canonical rank within the fiber of one cofinality, using the actual
ambient wellorder of atom slices. Neither an enumeration of supports
nor a choice of a wellorder for every fiber is present. -/
section SparseIndexLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SliceStratumIndex / sliceStratumIndex_m[𝒞] (δ L r U θ i) in M using I :=
  ⟪∃ X S R h, SliceStratumName(δ,θ,X) ∧ X ∈ U ∧
    (∀ V, V ∈ S ↔ V ∈ L ∧ X ∈ V) ∧
    (∀ V W, rd_entry0_sat_l(V,W,R) ↔ V ∈ S ∧ W ∈ S ∧ rd_entry0_sat_l(V,W,r)) ∧
    wr_sat_l(S,R,h) ∧ rd_entry0_sat_l(U,i,h)⟫
end SparseIndexLanguage

theorem slice_stratum_restricted_wellorder
    {L r S R : M.Domain} (ord : M.IsSetCodedWellOrder J r L)
    (sub : M.MemberSubset S L) (rel : M.IsSetRelation J R)
    (read : ∀ V W, Rd_entry_d V W R ↔ M.mem V S ∧ M.mem W S ∧ Rd_entry_d V W r) :
    M.IsSetCodedWellOrder J R S := by
  refine ⟨⟨rel,⟨fun U US e => ord.irrefl (sub U US) ((read U U).mp e).2.2,?_⟩,?_⟩,?_⟩
  · intro A AS B BS C CS ab bc
    exact (read A C).mpr ⟨AS,CS,ord.trans (sub A AS) (sub B BS) (sub C CS)
      ((read A B).mp ab).2.2 ((read B C).mp bc).2.2⟩
  · intro A AS B BS
    rcases ord.compare (sub A AS) (sub B BS) with eq | lt | gt
    · exact .inl eq
    · exact .inr (.inl ((read A B).mpr ⟨AS,BS,lt⟩))
    · exact .inr (.inr ((read B A).mpr ⟨BS,AS,gt⟩))
  · intro T tS ne
    obtain ⟨U,UT,min⟩ := ord.least T (fun x hx => sub x (tS x hx)) ne
    exact ⟨U,UT,fun V VT => (min V VT).elim Or.inl
      (fun e => .inr ((read U V).mpr ⟨tS U UT,tS V VT,e⟩))⟩

private theorem stratum_rank_wf
    {L r S R : M.Domain} (ord : M.IsSetCodedWellOrder J r L)
    (sub : M.MemberSubset S L)
    (read : ∀ V W, Rd_entry_d V W R ↔ M.mem V S ∧ M.mem W S ∧ Rd_entry_d V W r) :
    Wf_rel_d S R := by
  intro T tS ne
  obtain ⟨U,UT,min⟩ := ord.least T (fun x hx => sub x (tS x hx)) ne
  refine ⟨U,UT,fun V VT e => ?_⟩
  have vu := ((read V U).mp e).2.2
  rcases min V VT with eq | uv
  · exact ord.irrefl (sub U (tS U UT)) ((z.1.eq_of_same_members U V eq).symm ▸ vu)
  · exact ord.irrefl (sub U (tS U UT)) (ord.trans
      (sub U (tS U UT)) (sub V (tS V VT)) (sub U (tS U UT)) uv vu)

theorem slice_stratum_index_exists_small
    {ω lam δ L r U θ X : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (ord : M.IsSetCodedWellOrder J r L) (UL : M.mem U L)
    (θδ : M.mem θ δ) (rt : M.IsRegularCardinal J θ) (str : SliceStratumName J δ θ X)
    (XU : M.mem X U) (ul : ∀ V, M.mem V L → Maximal_d (ℳ := M) δ V)
    (clubs : ∀ V, M.mem V L → ∀ C, Oc_club_d δ C → M.mem C V) :
    ∃ i, M.mem i lam ∧ SliceStratumIndex J δ L r U θ i := by
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtainₛ D,dr := ⟪C ∈ P | oc_club_sat_l(δ,C)⟫
  have dc C : M.mem C D ↔ Oc_club_d δ C := by
    rw [dr C,pow C]
    exact ⟨And.right,fun h => ⟨h.1.1,h⟩⟩
  obtainₛ S,sr := ⟪V ∈ L | X ∈ V⟫
  have sub : M.MemberSubset S L := fun V VS => ((sr V).mp VS).1
  have no := stratum_filter_family_no_rankBerkeley_injection z hw rb wδ reg θδ rt str pow dc
    (fun V VS => extendsStratum_of_proper_filter pow (ul V (sub V VS)).1
      (ul V (sub V VS)).2.1 (fun C CD => clubs V (sub V VS) C ((dc C).mp CD)) ((sr V).mp VS).2)
  obtainₛ R,rr,read := ⟪V,W ∈ S | rd_entry0_sat_l(V,W,r)⟫ using J
  have wf := stratum_rank_wf z ord sub read
  obtain ⟨ν,h,on,hf,onto,wr⟩ := wr_exists_l J z wf
  have inj : M.IsSetInjectionFromTo J h S ν := ⟨hf,fun V W i vi wi => by
    have VS := hf.input_mem_of_pairMember vi
    have WS := hf.input_mem_of_pairMember wi
    rcases ord.compare (sub V VS) (sub W WS) with eq | vw | wv
    · exact z.1.eq_of_same_members V W eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) i ((wr.2.2 W i wi).2 i |>.mpr
        ⟨V,i,VS,(read V W).mpr ⟨VS,WS,vw⟩,vi,.inl rfl⟩)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) i ((wr.2.2 V i vi).2 i |>.mpr
        ⟨W,i,WS,(read W V).mpr ⟨WS,VS,wv⟩,wi,.inl rfl⟩)).elim⟩
  obtain ⟨j,ji⟩ := ZF.exists_inverseBijection z J ⟨inj,onto⟩
  have nl : M.mem ν lam := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) on rb.1 with eq | lt | gt
    · exact (no ⟨j,eq ▸ ji.1⟩).elim
    · exact lt
    · obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection z J (on.transitive lam gt)
      exact (no (ZF.exists_compositionInjection z J ki ji.1)).elim
  obtain ⟨i,iν,ui⟩ := hf.2.2 U ((sr U).mpr ⟨UL,XU⟩)
  exact ⟨i,rb.1.transitive ν nl i iν,X,S,R,h,str,XU,sr,read,wr,ui⟩

#print axioms complete_limit_atom_selects_small_stratum
#print axioms slice_stratum_index_exists_small


/-- Two cofinality codes for a proper filter necessarily use the very
same cofinality. This is the uniqueness that makes the combined fiber
enumeration an actual function by Replacement. -/
theorem slice_stratum_index_cofinality_unique
    {δ L r U θ τ i j : M.Domain}
    (ul : Maximal_d (ℳ := M) δ U)
    (ci : SliceStratumIndex J δ L r U θ i)
    (cj : SliceStratumIndex J δ L r U τ j) : θ = τ := by
  obtain ⟨X,_,_,_,sx,XU,_,_,_,_⟩ := ci
  obtain ⟨Y,_,_,_,sy,YU,_,_,_,_⟩ := cj
  obtain ⟨B,BU,bX,bY⟩ := ul.1.2.2.2 X Y XU YU
  obtain ⟨a,aB⟩ := ul.2.1 B BU
  exact ((sx a).mp (bX a aB)).2.eq ((sy a).mp (bY a aB)).2

/-- The ranks within one actual fiber are canonical and injective.
The relation sets may use different harmless pair codings, so we
transport the rank graph through the equality of their edge predicates. -/
theorem slice_stratum_index_same_fiber
    {δ L r U V θ i j : M.Domain}
    (ord : M.IsSetCodedWellOrder J r L) (UL : M.mem U L) (VL : M.mem V L)
    (ci : SliceStratumIndex J δ L r U θ i)
    (cj : SliceStratumIndex J δ L r V θ j) : U = V ↔ i = j := by
  obtain ⟨X,S,R,h,sx,XU,sr,rr,wr,ui⟩ := ci
  obtain ⟨Y,T,Q,g,sy,YV,tr,qr,wg,vj⟩ := cj
  obtain rfl := z.1.eq_of_same_members X Y (fun a => (sx a).trans (sy a).symm)
  obtain rfl := z.1.eq_of_same_members S T (fun W => (sr W).trans (tr W).symm)
  have sub : M.MemberSubset S L := fun W WS => ((sr W).mp WS).1
  have wf := stratum_rank_wf z ord sub rr
  have same A B : Rd_entry_d A B Q ↔ Rd_entry_d A B R := (qr A B).trans (rr A B).symm
  have wg' : Wr_d J S R g := ⟨wg.1,wg.2.1,fun a α ha => by
    obtain ⟨oa,ra⟩ := wg.2.2 a α ha
    refine ⟨oa,fun β => (ra β).trans ⟨?_,?_⟩⟩
    · rintro ⟨b,γ,bS,e,bγ,eq⟩
      exact ⟨b,γ,bS,(same b a).mp e,bγ,eq⟩
    · rintro ⟨b,γ,bS,e,bγ,eq⟩
      exact ⟨b,γ,bS,(same b a).mpr e,bγ,eq⟩⟩
  obtain rfl := wr_unique_l J z wf wr wg'
  refine ⟨fun eq => wr.1.2 U i j ui (eq.symm ▸ vj),fun eq => ?_⟩
  subst j
  have US := (sr U).mpr ⟨UL,XU⟩
  have VS := (sr V).mpr ⟨VL,YV⟩
  rcases ord.compare UL VL with eq | uv | vu
  · exact z.1.eq_of_same_members U V eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) i ((wr.2.2 V i vj).2 i |>.mpr
      ⟨U,i,US,(rr U V).mpr ⟨US,VS,uv⟩,ui,.inl rfl⟩)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) i ((wr.2.2 U i ui).2 i |>.mpr
      ⟨V,i,VS,(rr V U).mpr ⟨VS,US,vu⟩,vj,.inl rfl⟩)).elim

section SparsePairLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SliceStratumPair / sliceStratumPair_m[𝒞] (δ η lam L r U p) in M using I :=
  ⟪∃ θ ∈ η, ∃ i ∈ lam, kpair0_sat_l(p,θ,i) ∧ SliceStratumIndex(δ,L,r,U,θ,i)⟫
end SparsePairLanguage

/-- All ordinary club atoms at a gap carrier with fully complete slices
have cardinality at most η. The actual coding U↦(cf,index within its
fiber) lands in η×λ. In particular no selection of representative
stationary sets or wellorders of the fibers is used. -/
theorem ordinary_atom_slices_cardinality_at_gap
    {ω lam η δ L r : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ie : M.IsInfiniteCardinal J ω η) (le : M.mem lam η) (ed : M.mem η δ)
    (reg : M.IsRegularCardinal J δ)
    (gap : ∀ t, M.mem t δ → M.MemberSubset η t → ¬ M.IsRegularCardinal J t)
    (ord : M.IsSetCodedWellOrder J r L)
    (reps : ∀ U, M.mem U L → ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (cp : ∀ U, M.mem U L → OrdComplete z δ U)
    (clubs : ∀ U, M.mem U L → ∀ C, Oc_club_d δ C → M.mem C U) :
    M.CardinalLessOrEqual J L η := by
  let K := ZF.modelsKP z
  have we := ie.1.1.transitive lam le ω rb.2.1
  have wd := reg.1.1.transitive η ed ω we
  obtainₛ P,pr := ⟪η × lam⟫ using J
  obtainₛ f,ff,fr := ⟪U ∈ L ↦ p ∈ P | SliceStratumPair(δ,η,lam,L,r,U,p)⟫ using J
  case total =>
    intro U UL
    obtain ⟨A,aa,sl⟩ := reps U UL
    obtain ⟨θ,X,te,XU,str,rt⟩ := complete_limit_atom_selects_small_stratum z ie.1.1 we ed reg gap aa sl (ul U UL) (cp U UL)
    have td := reg.1.1.transitive η ed θ te
    obtain ⟨i,il,code⟩ := slice_stratum_index_exists_small z hw rb wd reg ord UL td rt str XU ul clubs
    obtain ⟨p,hp⟩ := (kp_pair_l K).total θ i
    exact ⟨p,θ,te,i,il,hp,code⟩
  case unique =>
    intro U UL p q pc qc
    obtain ⟨θ,te,i,il,hp,ci⟩ := pc
    obtain ⟨τ,ue,j,jl,hq,cj⟩ := qc
    obtain rfl := slice_stratum_index_cofinality_unique z (ul U UL) ci cj
    obtain rfl := (slice_stratum_index_same_fiber z ord UL UL ci cj).mp rfl
    exact kpair_unique_l M z.1 hp hq
  case bound =>
    intro U p UL pc
    obtain ⟨θ,te,i,il,hp,_⟩ := pc
    exact (pr p).mpr ⟨θ,te,i,il,hp⟩
  have inj : M.IsSetInjectionFromTo J f L P := ⟨ff,fun U V p up vp => by
    obtain ⟨UL,θ,te,i,il,hp,ci⟩ := (fr U p).mp up
    obtain ⟨VL,τ,ue,j,jl,hq,cj⟩ := (fr V p).mp vp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hq
    exact (slice_stratum_index_same_fiber z ord UL VL ci cj).mpr rfl⟩
  obtain ⟨e,ei⟩ := ZF.exists_inclusionInjection z J (show M.MemberSubset η η from fun _ h => h)
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J (ie.1.1.transitive lam le)
  obtain ⟨k,ki⟩ := ZF.infinite_product_l J z hw ie ⟨e,ei⟩ ⟨g,gi⟩ pr
  exact ZF.exists_compositionInjection z J inj ki

#print axioms ordinary_atom_slices_cardinality_at_gap


set_predicate LeastAtomHittingSet / leastAtomHittingSet_m (L r T U) in M :=
  ⟪U ∈ L ∧ T ∈ U ∧
    ∀ V ∈ L, T ∈ V → (Formula.satisfies_extensionalEq_iff_eq(U,V) ∨ rd_entry0_sat_l(U,V,r))⟫

/-- A family of pairwise disjoint-modulo-club stationary sets injects
into the actual ordinary atom slice space: use the least hit in its
given wellorder, not any choice of stationary representatives. -/
theorem stationary_family_injects_into_atom_slices
    {δ L r H : M.Domain} (ord : M.IsSetCodedWellOrder J r L)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (clubs : ∀ U, M.mem U L → ∀ C, Oc_club_d δ C → M.mem C U)
    (hit : ∀ T, M.mem T H → ∃ U, M.mem U L ∧ M.mem T U)
    (anti : ∀ T S, M.mem T H → M.mem S H → T ≠ S →
      ∃ C, Oc_club_d δ C ∧ ∀ x, M.mem x C → M.mem x T → ¬ M.mem x S) :
    M.CardinalLessOrEqual J H L := by
  have least T (TH : M.mem T H) : ∃ U, LeastAtomHittingSet L r T U := by
    obtainₛ P,pr := ⟪U ∈ L | T ∈ U⟫
    obtain ⟨U,UL,TU⟩ := hit T TH
    obtain ⟨V,VP,min⟩ := ord.least P (fun W WP => ((pr W).mp WP).1)
      ⟨U,(pr U).mpr ⟨UL,TU⟩⟩
    exact ⟨V,((pr V).mp VP).1,((pr V).mp VP).2,fun W WL TW =>
      (min W ((pr W).mpr ⟨WL,TW⟩)).imp (z.1.eq_of_same_members V W) id⟩
  obtainₛ f,ff,fr := ⟪T ∈ H ↦ U ∈ L | LeastAtomHittingSet(L,r,T,U)⟫ using J
  case unique =>
    intro T _ U V hu hv
    rcases hu.2.2 V hv.1 hv.2.1 with eq | uv
    · exact eq
    · rcases hv.2.2 U hu.1 hu.2.1 with eq | vu
      · exact eq.symm
      · exact (ord.irrefl hu.1 (ord.trans hu.1 hv.1 hu.1 uv vu)).elim
  case bound =>
    exact fun _ _ _ h => h.1
  refine ⟨f,ff,fun T S U tu su => ?_⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨TH,UL,TU,_⟩ := (fr T U).mp tu
  obtain ⟨SH,_,SU,_⟩ := (fr S U).mp su
  obtain ⟨C,cc,disj⟩ := anti T S TH SH ne
  obtain ⟨B,BU,bT,bS⟩ := (ul U UL).1.2.2.2 T S TU SU
  obtain ⟨D,DU,dB,dC⟩ := (ul U UL).1.2.2.2 B C BU (clubs U UL C cc)
  obtain ⟨x,xD⟩ := (ul U UL).2.1 D DU
  exact disj x (dC x xD) (bT x (dB x xD)) (bS x (dB x xD))

/-- The uniform all-atom bound and ordinary NS saturation at a sufficiently
high complete gap. The only condition in addition to the gap and rank
Berkeley is the actual ordinary club carrier completeness. -/
theorem ordinary_all_atoms_small_and_saturated_at_gap
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ η δ, M.mem bound η → M.IsInfiniteCardinal J ω η → M.mem η δ →
        M.IsRegularCardinal J δ →
        (∀ t, M.mem t δ → M.MemberSubset η t → ¬ M.IsRegularCardinal J t) →
        (∀ F, Oc_club_filter_d δ F → OrdComplete z δ F) →
        ∃ L r, M.IsSetCodedWellOrder J r L ∧
          (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) ∧
          M.CardinalLessOrEqual J L η ∧
          (∀ H, (∀ T, M.mem T H → Oc_stationary_d δ T) →
            (∀ T S, M.mem T H → M.mem S H → T ≠ S →
              ∃ C, Oc_club_d δ C ∧ ∀ x, M.mem x C → M.mem x T → ¬ M.mem x S) →
            M.CardinalLessOrEqual J H η) := by
  obtain ⟨c,oc,lc,slices⟩ := ordinary_atom_slices_wellordered_of_rankBerkeley z hw rb
  obtain ⟨d,od,_,atoms⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtainₛ P,p := ⟪{d,d}⟫
  obtain ⟨b,ob,cb,up⟩ := ordinal_member_bound z oc P
  have db := up d ((p d).mpr (.inl rfl)) od
  refine ⟨b,ob,ob.transitive c cb lam lc,fun η δ be ie ed reg gap full => ?_⟩
  have oe := ie.1.1
  have oδ := reg.1.1
  have bd := oδ.transitive η ed b be
  have cd := oδ.transitive b bd c cb
  have dd := oδ.transitive b bd d db
  have le := oe.transitive b be lam (ob.transitive c cb lam lc)
  have wd := oδ.transitive η ed ω (oe.transitive lam le ω rb.2.1)
  obtain ⟨L,r,ord,lr,members⟩ := slices δ reg cd
  obtain ⟨F,read⟩ := oc_club_filter_exists_l z δ
  have fil := (exact_ordinary_club_filter_proper z hw wd reg read).1
  have ul U (UL : M.mem U L) := (members U UL).2.1
  have clubs U (UL : M.mem U L) := (members U UL).2.2
  have cp U (UL : M.mem U L) : OrdComplete z δ U := by
    obtain ⟨A,_,sl⟩ := (lr U).mp UL
    exact atom_extension_complete z (B := A) fil (full F read) (fun T => (sl T).trans
      ⟨fun ⟨tm,C,cc,inc⟩ => ⟨tm,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ p => p⟩,
        fun x xc xa => inc x xa xc⟩,
       fun ⟨tm,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (read G).mp gF
                               exact ⟨tm,C,cc,fun x xa xc => inc x (cg x xc) xa⟩⟩)
  have small := ordinary_atom_slices_cardinality_at_gap z hw rb ie le ed reg gap ord
    (fun U UL => (lr U).mp UL) ul cp clubs
  refine ⟨L,r,ord,lr,small,fun H st anti => ?_⟩
  have hit T (TH : M.mem T H) : ∃ U, M.mem U L ∧ M.mem T U := by
    obtain ⟨A,at',ast,atm⟩ := atoms δ reg dd T (st T TH)
    obtain ⟨B,bb,E,EF,agree⟩ := limit_atom_representative z hw wd reg read ast atm
    obtain ⟨U,sl⟩ := oc_slice_exists_l z δ B
    obtain ⟨_,C,cc,ce⟩ := (read E).mp EF
    exact ⟨U,(lr U).mpr ⟨B,bb,sl⟩,(sl T).mpr
      ⟨(st T TH).1,C,cc,fun x xb xc => at' x ((agree x (ce x xc)).mpr xb)⟩⟩
  obtain ⟨j,ji⟩ := stationary_family_injects_into_atom_slices z ord ul clubs hit anti
  obtain ⟨k,ki⟩ := small
  exact ZF.exists_compositionInjection z J ji ki

#print axioms ordinary_all_atoms_small_and_saturated_at_gap

/-- The same union lemma, with the exact image closure needed by a
weak-choice hitting pool rather than a bound on its powerset. -/
theorem union_same_atom_slices_of_image_intersection
    {ω δ F R U : M.Domain} (hw : M.IsOmega ω)
    (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : IsFilter_d (ℳ := M) δ F)
    (read : Oc_club_filter_d δ F)
    (intersect : ∀ H f, M.IsSetFunctionFromTo J f R H → M.IsSetSurjectiveOnto J f R H →
      M.MemberSubset H F → ∃ C, M.mem C F ∧ ∀ E, M.mem E H → M.MemberSubset C E)
    (all : ∀ A, M.mem A R → LimitStationaryAtom δ A ∧ Oc_slice_d δ A U)
    (ne : ∃ A, M.mem A R) :
    ∃ B, M.IsUnionOf B R ∧ LimitStationaryAtom δ B ∧ Oc_slice_d δ B U := by
  obtain ⟨A,AR⟩ := ne
  obtain ⟨aa,slA⟩ := all A AR
  have agreement T (TR : M.mem T R) : ∃ E, M.mem E F ∧ EqualAtomAgreement δ A T E := by
    obtain ⟨ta,slT⟩ := all T TR
    obtain ⟨C,CF,cr⟩ := same_of_equal_atom_slice z hw wδ reg read aa.1.1 ta.1.1 slA slT
    obtainₛ E,er := ⟪x ∈ δ | x ∈ A ↔ x ∈ T⟫
    refine ⟨E,fil.2.2.1 C E CF (fun x xc => (er x).mpr ⟨fil.1 C CF x xc,cr x xc⟩)
      (fun x xe => ((er x).mp xe).1),er⟩
  obtainₛ (point) f,ff,fr := ⟪T ∈ R ↦ E ∈ F | EqualAtomAgreement(δ,A,T,E)⟫ using J
  case unique =>
    intro T _ E D er dr
    exact z.1.eq_of_same_members E D (fun x => (er x).trans (dr x).symm)
  case bound =>
    intro T E TR er
    obtain ⟨D,DF,dr⟩ := agreement T TR
    exact (z.1.eq_of_same_members E D (fun x => (er x).trans (dr x).symm)).symm ▸ DF
  obtainₛ H,hr := ⟪ranₛ(f)⟫ via ff
  have fH : M.IsSetFunctionFromTo J f R H := ⟨ff.1,ff.2.1,fun T TR => by
    obtain ⟨E,_,TE⟩ := ff.2.2 T TR
    exact ⟨E,(hr E).mpr ⟨T,TE⟩,TE⟩⟩
  have fonto : M.IsSetSurjectiveOnto J f R H := fun E EH =>
    ((hr E).mp EH).imp fun T TE => ⟨ff.input_mem_of_pairMember TE,TE⟩
  obtain ⟨C,CF,sub⟩ := intersect H f fH fonto
    (fun E EH => ((hr E).mp EH).elim fun T TE => ff.output_mem_of_pairMember TE)
  obtainₛ B,br := ⟪⋃R⟫
  have aB : M.MemberSubset A B := fun x xa => (br x).mpr ⟨A,AR,xa⟩
  have bδ : M.MemberSubset B δ := fun x xb => ((br x).mp xb).elim fun T h => (all T h.1).1.1.1 x h.2
  have bst : Oc_stationary_d δ B := ⟨bδ,fun D dc =>
    (aa.1.2 D dc).imp fun x h => ⟨aB x h.1,h.2⟩⟩
  have bl x (xb : M.mem x B) : M.IsLimitOrdinal x := by
    obtain ⟨T,TR,xt⟩ := (br x).mp xb
    exact (all T TR).1.2.1 x xt
  have same : Same M F A B := by
    refine ⟨C,CF,fun x xc => ⟨aB x,fun xb => ?_⟩⟩
    obtain ⟨T,TR,xt⟩ := (br x).mp xb
    obtain ⟨E,_,TE⟩ := ff.2.2 T TR
    exact ((((fr T E).mp TE).2 x).mp (sub E ((hr E).mpr ⟨T,TE⟩) x xc)).2.mpr xt
  have batom : ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ B T := by
    intro T td split
    obtain ⟨C,CF,cr⟩ := same
    obtain ⟨_,E,ec,ecC⟩ := (read C).mp CF
    apply aa.2.2 T td
    refine ⟨td,fun D dc => ?_⟩
    obtain ⟨L,lc,lr⟩ := oc_inter_club_l J z hw wδ reg dc ec
    obtain ⟨⟨x,xb,xl,xt⟩,y,yb,yl,yt⟩ := split.2 L lc
    exact ⟨⟨x,(cr x (ecC x ((lr x).mp xl).2)).mpr xb,((lr x).mp xl).1,xt⟩,
      y,(cr y (ecC y ((lr y).mp yl).2)).mpr yb,((lr y).mp yl).1,yt⟩
  obtain ⟨V,slB⟩ := oc_slice_exists_l z δ B
  have eq := atom_slice_eq_of_same z hw wδ reg read same slA slB
  exact ⟨B,br,⟨bst,bl,batom⟩,eq.symm ▸ slB⟩


set_predicate AtomPoolUnion / atomPoolUnion_m (δ R U B) in M :=
  ⟪∀ x, x ∈ B ↔ ∃ A ∈ R, LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U) ∧ x ∈ A⟫

/-- A single internal hitting pool, closed for its agreement-family
images, canonically yields an actual table of representatives for all
the slices it hits. No choice of one element of that pool is performed. -/
theorem atom_representatives_from_image_closed_pool
    {ω δ F R L : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (fil : IsFilter_d (ℳ := M) δ F)
    (read : Oc_club_filter_d δ F)
    (hit : ∀ U, M.mem U L → ∃ A, M.mem A R ∧ LimitStationaryAtom δ A ∧ Oc_slice_d δ A U)
    (intersect : ∀ W H f, M.MemberSubset W R → (∃ A, M.mem A W) →
      M.IsSetFunctionFromTo J f W H → M.IsSetSurjectiveOnto J f W H →
      M.MemberSubset H F → ∃ C, M.mem C F ∧ ∀ E, M.mem E H → M.MemberSubset C E) :
    ∃ P g, M.IsPowerSetOf P δ ∧ M.IsSetFunctionFromTo J g L P ∧
      ∀ U A, M.PairMember J U A g → LimitStationaryAtom δ A ∧ Oc_slice_d δ A U := by
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  have row U (UL : M.mem U L) :  ∃ B, AtomPoolUnion δ R U B ∧
      LimitStationaryAtom δ B ∧ Oc_slice_d δ B U := by
    obtainₛ W,wr := ⟪A ∈ R | LimitStationaryAtom(δ,A) ∧ Oc_slice_d(δ,A,U)⟫
    obtain ⟨A,AR,aa,slA⟩ := hit U UL
    have ne : ∃ T, M.mem T W := ⟨A,(wr A).mpr ⟨AR,aa,slA⟩⟩
    obtain ⟨B,br,bb,slB⟩ := union_same_atom_slices_of_image_intersection z hw wδ reg fil read
      (fun H f => intersect W H f (fun A AW => ((wr A).mp AW).1) ne) (fun T TW => ((wr T).mp TW).2) ne
    refine ⟨B,fun x => (br x).trans ⟨?_,?_⟩,bb,slB⟩
    · rintro ⟨T,TW,xt⟩
      obtain ⟨TR,bt,slT⟩ := (wr T).mp TW
      exact ⟨T,TR,bt,slT,xt⟩
    · rintro ⟨T,TR,bt,slT,xt⟩
      exact ⟨T,(wr T).mpr ⟨TR,bt,slT⟩,xt⟩
  obtainₛ (point) g,gf,gr := ⟪U ∈ L ↦ B ∈ P | AtomPoolUnion(δ,R,U,B)⟫ using J
  case unique =>
    intro U _ B T br tr
    exact z.1.eq_of_same_members B T (fun x => (br x).trans (tr x).symm)
  case bound =>
    intro U B UL br
    obtain ⟨T,tr,bb,_⟩ := row U UL
    exact (z.1.eq_of_same_members B T (fun x => (br x).trans (tr x).symm)).symm ▸ (pow T).mpr bb.1.1
  refine ⟨P,g,pow,gf,fun U B ub => ?_⟩
  obtain ⟨T,tr,bb,sl⟩ := row U (gf.input_mem_of_pairMember ub)
  have eq := z.1.eq_of_same_members B T (fun x => (((gr U B).mp ub).2 x).trans (tr x).symm)
  exact eq.symm ▸ ⟨bb,sl⟩

#print axioms atom_representatives_from_image_closed_pool


include z in
/-- Distinct ordinary atom slices have supports disjoint modulo
ordinary club. This uses actual ultrafilter maximality and one club
witness, not Fodor's lemma in ZF. -/
theorem different_atom_supports_almost_disjoint
    {δ P A B U V : M.Domain} (pow : M.IsPowerSetOf P δ)
    (aa : LimitStationaryAtom δ A) (sa : Oc_slice_d δ A U)
    (sb : Oc_slice_d δ B V) (vu : Maximal_d (ℳ := M) δ V)
    (clubs : ∀ C, Oc_club_d δ C → M.mem C V) (ne : U ≠ V) :
    ∃ C, Oc_club_d δ C ∧ ∀ x, M.mem x C → M.mem x A → ¬ M.mem x B := by
  have no : ¬ M.mem A V := fun av => ne (z.1.eq_of_same_members U V
    (fun T => (sa T).trans (ordinary_club_extension_equals_atom vu.1 vu.2.1 clubs av aa.2.2 T).symm))
  obtainₛ E,er := ⟪x ∈ δ | x ∉ A⟫
  have EV := (maximal_decides_d (ZF.modelsKP z) pow vu aa.1.1 er).resolve_left no
  obtain ⟨_,C,cc,cb⟩ := (sb E).mp EV
  exact ⟨C,cc,fun x xc xa xb => ((er x).mp (cb x xb xc)).2 xa⟩

set_predicate AtomPairAvoidRead / atomPairAvoidRead_m (U V A B x) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(U,V) ∨ x ∉ A ∨ x ∉ B⟫

set_predicate ExclusiveAtomPoint / exclusiveAtomPoint_m (L g U x) in M :=
  ⟪∀ V ∈ L, ∀ T, rd_entry0_sat_l(V,T,g) → x ∈ T → Formula.satisfies_extensionalEq_iff_eq(U,V)⟫

set_predicate AtomExclusiveAgreement / atomExclusiveAgreement_m (δ f g U i C) in M :=
  ⟪∃ V A B, rd_entry0_sat_l(i,V,f) ∧ rd_entry0_sat_l(U,A,g) ∧ rd_entry0_sat_l(V,B,g) ∧
    ∀ x, x ∈ C ↔ x ∈ δ ∧ (Formula.satisfies_extensionalEq_iff_eq(U,V) ∨ x ∉ A ∨ x ∉ B)⟫

set_predicate ExclusiveAtomRepresentative / exclusiveAtomRepresentative_m (L g U B) in M :=
  ⟪∀ x, x ∈ B ↔ ∃ A, rd_entry0_sat_l(U,A,g) ∧ x ∈ A ∧
    ∀ V ∈ L, ∀ T, rd_entry0_sat_l(V,T,g) → x ∈ T → Formula.satisfies_extensionalEq_iff_eq(U,V)⟫

/-- Disjointify the entire actual table of ordinary atom representatives
at a complete gap, not merely a chosen countable subfamily. Given an
onto map from one smaller ordinal onto all the slices, intersect the
canonical avoidance sets for each row. -/
theorem all_atom_representatives_disjointify
    {ω b δ F L P f g : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (bd : M.mem b δ)
    (comp : OrdComplete z δ F)
    (read : Oc_club_filter_d δ F) (pow : M.IsPowerSetOf P δ)
    (ff : M.IsSetFunctionFromTo J f b L) (onto : M.IsSetSurjectiveOnto J f b L)
    (gf : M.IsSetFunctionFromTo J g L P)
    (atoms : ∀ U A, M.PairMember J U A g → LimitStationaryAtom δ A ∧ Oc_slice_d δ A U)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (clubs : ∀ U, M.mem U L → ∀ C, Oc_club_d δ C → M.mem C U) :
    ∃ h, M.IsSetFunctionFromTo J h L P ∧
      (∀ U A, M.PairMember J U A h → LimitStationaryAtom δ A ∧ Oc_slice_d δ A U) ∧
      (∀ U V A B x, M.PairMember J U A h → M.PairMember J V B h →
        M.mem x A → M.mem x B → U = V) := by
  have rep U A (ua : M.PairMember J U A g) :
      ∃ B, ExclusiveAtomRepresentative L g U B ∧ LimitStationaryAtom δ B ∧ Oc_slice_d δ B U := by
    have UL := gf.input_mem_of_pairMember ua
    obtain ⟨aa,slA⟩ := atoms U A ua
    have row i (ib : M.mem i b) : ∃ C, M.mem C F ∧ AtomExclusiveAgreement δ f g U i C := by
      obtain ⟨V,VL,iV⟩ := ff.2.2 i ib
      obtain ⟨B,_,vB⟩ := gf.2.2 V VL
      obtainₛ C,cr := ⟪x ∈ δ | AtomPairAvoidRead(U,V,A,B,x)⟫
      have CF : M.mem C F := by
        by_cases eq : U = V
        · have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
          exact (read C).mpr ⟨fun x xc => ((cr x).mp xc).1,δ,dc,
            fun x xd => (cr x).mpr ⟨xd,.inl eq⟩⟩
        · obtain ⟨D,dc,disj⟩ := different_atom_supports_almost_disjoint z pow aa slA
            (atoms V B vB).2 (ul V VL) (clubs V VL) eq
          apply (read C).mpr
          refine ⟨fun x xc => ((cr x).mp xc).1,D,dc,fun x xd => (cr x).mpr ⟨dc.1.1 x xd,.inr ?_⟩⟩
          by_cases xa : M.mem x A
          · exact .inr (disj x xd xa)
          · exact .inl xa
      exact ⟨C,CF,V,A,B,iV,ua,vB,cr⟩
    have rowUnique {i C D : M.Domain} (cr : AtomExclusiveAgreement δ f g U i C)
        (dr : AtomExclusiveAgreement δ f g U i D) : C = D := by
      obtain ⟨V,A',B,iV,uA,vB,cs⟩ := cr
      obtain ⟨W,A'',B',iW,uA',wB,ds⟩ := dr
      obtain rfl := ff.1.2 i V W iV iW
      obtain rfl := gf.1.2 U A' A'' uA uA'
      obtain rfl := gf.1.2 V B B' vB wB
      exact z.1.eq_of_same_members C D (fun x => (cs x).trans (ds x).symm)
    obtainₛ (point) k,kf,kr := ⟪i ∈ b ↦ C ∈ F | AtomExclusiveAgreement(δ,f,g,U,i,C)⟫ using J
    case bound =>
      intro i C ib cr
      obtain ⟨D,DF,dr⟩ := row i ib
      exact (rowUnique cr dr).symm ▸ DF
    obtain ⟨H,HF,under⟩ := comp b k bd kf
    obtainₛ B,br := ⟪x ∈ A | ExclusiveAtomPoint(L,g,U,x)⟫ using J
    have sub : M.MemberSubset B A := fun x xb => ((br x).mp xb).1
    have agreeRead x (xH : M.mem x H) : M.mem x A ↔ M.mem x B := ⟨fun xa => (br x).mpr
      ⟨xa,fun V VL T vt xt => by
        obtain ⟨i,ib,iV⟩ := onto V VL
        obtain ⟨C,_,iC⟩ := kf.2.2 i ib
        obtain ⟨V',A',T',iV',ua',vt',cr⟩ := ((kr i C).mp iC).2
        obtain rfl := ff.1.2 i V V' iV iV'
        obtain rfl := gf.1.2 U A A' ua ua'
        obtain rfl := gf.1.2 V T T' vt vt'
        rcases ((cr x).mp (under i C ib iC x xH)).2 with eq | no | no
        · exact eq
        · exact (no xa).elim
        · exact (no xt).elim⟩,sub x⟩
    have agree : Same M F A B := ⟨H,HF,agreeRead⟩
    have bb : LimitStationaryAtom δ B := by
      refine ⟨⟨fun x xb => aa.1.1 x (sub x xb),fun D dc => ?_⟩,
        fun x xb => aa.2.1 x (sub x xb),fun T td split => ?_⟩
      · obtain ⟨_,E,ec,eh⟩ := (read H).mp HF
        obtain ⟨C,cc,cr⟩ := oc_inter_club_l J z hw wd reg dc ec
        obtain ⟨x,xa,xc⟩ := aa.1.2 C cc
        exact ⟨x,(agreeRead x (eh x ((cr x).mp xc).2)).mp xa,((cr x).mp xc).1⟩
      · apply aa.2.2 T td
        refine ⟨td,fun D dc => ?_⟩
        obtain ⟨⟨x,xb,xd,xt⟩,y,yb,yd,nt⟩ := split.2 D dc
        exact ⟨⟨x,sub x xb,xd,xt⟩,y,sub y yb,yd,nt⟩
    obtain ⟨V,slB⟩ := oc_slice_exists_l z δ B
    have eq := atom_slice_eq_of_same z hw wd reg read agree slA slB
    refine ⟨B,fun x => (br x).trans ?_,bb,eq.symm ▸ slB⟩
    exact ⟨fun ⟨xa,all⟩ => ⟨A,ua,xa,all⟩,fun ⟨A',ua',xa,all⟩ => by
      obtain rfl := gf.1.2 U A A' ua ua'
      exact ⟨xa,all⟩⟩
  have row U (UL : M.mem U L) : ∃ B, ExclusiveAtomRepresentative L g U B ∧
      LimitStationaryAtom δ B ∧ Oc_slice_d δ B U := by
    obtain ⟨A,_,ua⟩ := gf.2.2 U UL
    exact rep U A ua
  obtainₛ (point) h,hf,hr := ⟪U ∈ L ↦ B ∈ P | ExclusiveAtomRepresentative(L,g,U,B)⟫ using J
  case unique =>
    intro _ _ B T br tr
    exact z.1.eq_of_same_members B T (fun x => (br x).trans (tr x).symm)
  case bound =>
    intro U B UL br
    obtain ⟨T,tr,bb,_⟩ := row U UL
    exact (z.1.eq_of_same_members B T (fun x => (br x).trans (tr x).symm)).symm ▸ (pow T).mpr bb.1.1
  refine ⟨h,hf,fun U B ub => ?_,fun U V A B x uh vh xa xb => ?_⟩
  · obtain ⟨T,tr,bb,sl⟩ := row U (hf.input_mem_of_pairMember ub)
    have eq := z.1.eq_of_same_members B T (fun x => (((hr U B).mp ub).2 x).trans (tr x).symm)
    exact eq.symm ▸ ⟨bb,sl⟩
  · obtain ⟨A',ua',xa',all⟩ := (((hr U A).mp uh).2 x).mp xa
    obtain ⟨B',vb',xb',all'⟩ := (((hr V B).mp vh).2 x).mp xb
    exact all V (hf.input_mem_of_pairMember vh) B' vb' xb'

/-- A table representing literally all atom slices covers a club. This
avoids summing arbitrary null sets to prove coverage. -/
theorem all_atom_representatives_cover_club
    {δ L P g : M.Domain} (pow : M.IsPowerSetOf P δ)
    (gf : M.IsSetFunctionFromTo J g L P)
    (reps : ∀ U A, M.PairMember J U A g → Oc_slice_d δ A U)
    (hit : ∀ T, Oc_stationary_d δ T → ∃ U, M.mem U L ∧ M.mem T U)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (reg : M.IsRegularCardinal J δ) :
    ∃ C, Oc_club_d δ C ∧ ∀ x, M.mem x C → ∃ U A, M.mem U L ∧
      M.PairMember J U A g ∧ M.mem x A := by
  obtainₛ T,tr := ⟪x ∈ δ | ¬ ∃ U ∈ L, ∃ A, rd_entry0_sat_l(U,A,g) ∧ x ∈ A⟫ using J
  have no : ¬ Oc_stationary_d δ T := fun st => by
    obtain ⟨U,UL,TU⟩ := hit T st
    obtain ⟨A,AP,ua⟩ := gf.2.2 U UL
    have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
    have AU := (reps U A ua A).mpr ⟨(pow A).mp AP,δ,dc,fun _ h _ => h⟩
    obtain ⟨B,BU,bt,ba⟩ := (ul U UL).1.2.2.2 T A TU AU
    obtain ⟨x,xb⟩ := (ul U UL).2.1 B BU
    exact ((tr x).mp (bt x xb)).2 ⟨U,UL,A,ua,ba x xb⟩
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨fun x xt => ((tr x).mp xt).1,fun C cc => ?_⟩
  apply Classical.byContradiction
  intro absent
  apply fail
  refine ⟨C,cc,fun x xc => ?_⟩
  apply Classical.byContradiction
  intro nx
  exact absent ⟨x,(tr x).mpr ⟨cc.1.1 x xc,fun ⟨U,UL,A,ua,xa⟩ => nx ⟨U,A,UL,ua,xa⟩⟩,xc⟩

#print axioms all_atom_representatives_disjointify
#print axioms all_atom_representatives_cover_club

end Goldberg.Internal
