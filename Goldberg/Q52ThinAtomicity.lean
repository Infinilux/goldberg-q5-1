import Goldberg.Q52FixedStratum
import Goldberg.Q52WellorderedCollection
import Goldberg.Q52KetonenReflection
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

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

end Goldberg.Internal
