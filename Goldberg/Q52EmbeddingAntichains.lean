import Goldberg.Q52KetonenEmbeddingOrder
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

/-! Cardinal bound for actual wellordered embedding-order antichains.
The native bounded application sequence supplies every rank at some
fixed stage. Each stage is treated as an actual set, and one uses the
full-image critical-point bound, not an external enumeration. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate AppCriticalBelow / appCriticalBelow_m (ω lam f) in M :=
  ⟪∃ k ∈ lam, ∃ k' ∈ lam, ω ∈ k ∧ k ∈ k' ∧ rd_entry0_sat_l(k,k',f) ∧
    ∀ t ∈ k, rd_entry0_sat_l(t,t,f)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- All statements needed from each bounded application iterate.
The rank-fixedness and exact Ketonen comparability will be obtained
from the already proved high-rank theorems. -/
set_predicate AppAntichainFrame / appAntichainFrame_m[𝒞] (ω lam δ θ W c K r f) in M using I :=
  ⟪smap_sat_l(ω,c,c,W,W,f) ∧ AppCriticalBelow(ω,lam,f) ∧
    (∀ A ∈ W, ∀ B ∈ W, rd_entry0_sat_l(A,B,f) → KetEmbeddingAntichain(ω,δ,A) →
      KetEmbeddingAntichain(ω,δ,B)) ∧
    (∀ U ∈ K, ∀ G ∈ W, rd_entry0_sat_l(U,G,f) → KetEmbeddingLe(ω,δ,U,G)) ∧
    ∀ U ∈ K, ∀ G ∈ W, ∀ a ∈ θ, KetMaximal(δ,U) →
      rd_entry0_sat_l(U,G,f) → rd_entry0_sat_l(U,a,r) → rd_entry0_sat_l(a,a,f) → U = G⟫
end

set_predicate AppFixedLayer / appFixedLayer_m (A f S) in M :=
  ⟪∀ U, U ∈ S ↔ U ∈ A ∧ rd_entry0_sat_l(U,U,f)⟫

/-- Each fixed-stage part of an embedding antichain is fully covered
by its application iterate. The standard critical-point no-injection
lemma then rules out an injection even from λ into that part. -/
theorem antichain_fixed_layer_small
    {ω V W θ j seq lam δ c R K r A n f S : M.Domain}
    (hw : M.IsOmega ω) (_oθ : M.IsOrdinal θ) (ol : M.IsOrdinal lam)
    (rw : V_d J θ W) (lim : M.IsLimitOrdinal θ)
    (src : Smem_d J c W R) (_lamθ : M.mem lam θ)
    (seqW : BoundedApplicationSequence z ω V W θ j seq)
    (frame : ∀ m g, M.mem m ω → M.PairMember J m g seq →
      AppAntichainFrame J ω lam δ θ W c K r g)
    (points : ∀ n m, M.mem n ω → M.mem m ω → M.SuccessorOf m n →
      ∀ f g, M.PairMember J n f seq → M.PairMember J m g seq → AppPointMove (M := M) W f g)
    (anti : KetEmbeddingAntichain J ω δ A) (AW : M.mem A W)
    (allK : ∀ U, M.mem U K ↔ KetWfFilter (M := M) δ U)
    (nω : M.mem n ω) (nf : M.PairMember J n f seq)
    (layer : AppFixedLayer (M := M) A f S) :
    ¬ M.CardinalLessOrEqual J lam S := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rw
  obtain ⟨fmap,crit,apres,compare,_⟩ := frame n f nω nf
  have SA : M.MemberSubset S A := fun U US => ((layer U).mp US).1
  have SW := v_subset_mem_l J rw AW SA
  have santi : KetEmbeddingAntichain J ω δ S := ⟨
    fun U US => anti.1 U (SA U US),
    fun U US T TS le => anti.2 U (SA U US) T (SA T TS) le⟩
  obtain ⟨T,TW,ST⟩ := fmap.1.1.2.2 S SW
  have tanti := apres S SW T TW ST santi
  obtain ⟨B,BW,TB⟩ := fmap.1.1.2.2 T TW
  have banti := apres T TW B BW TB tanti
  obtain ⟨n',ns,n'ω⟩ := hw.1.2 n nω
  obtain ⟨g,_,n'g⟩ := seqW.graph.2.2 n' n'ω
  have gmap := (frame n' g n'ω n'g).1
  obtain ⟨B',B'W,TB'⟩ := gmap.1.1.2.2 T TW
  obtain ⟨eq₁,eq₂⟩ := seqW.comm n nω n nω (fun _ h => h) n' n'ω ns f f g nf nf n'g
    S SW T TW T TW B' B'W B BW ST ST TB' TB
  have eqBB := z.1.eq_of_same_members B' B (fun x => ⟨eq₁ x,eq₂ x⟩)
  have TBnext : Rd_entry_d T B g := eqBB ▸ TB'
  have each : ∀ U, M.mem U T → Rd_entry_d U U g :=
    points n n' nω n'ω ns f g nf n'g S SW T TW ST
      (fun U US => ((layer U).mp US).2)
  have Tf : ∀ U, M.mem U T → Rd_entry_d U U f := by
    intro U UT
    have UW := tr T TW U UT
    obtain ⟨U',U'W,UU'⟩ := fmap.1.1.2.2 U UW
    have U'B := (fmap.member_l J z hw src src UU' TB).mp UT
    have UB := (gmap.member_l J z hw src src (each U UT) TBnext).mp UT
    -- The image antichain's members must lie in the canonical K;
    -- this follows below from the exact rank/fully-WF filter space.
    have UK : M.mem U K := (allK U).mpr (banti.1 U UB).1
    have eq : U=U' := z.1.eq_of_same_members U U' (banti.2 U UB U' U'B
      (compare U UK U' U'W UU'))
    exact eq.symm ▸ UU'
  have TS : T = S := z.1.eq_of_same_members T S (fun U => ⟨
    fun UT => (fmap.member_l J z hw src src (Tf U UT) ST).mpr UT,
    fun US => (fmap.member_l J z hw src src ((layer U).mp US).2 ST).mp US⟩)
  have Sfix : Rd_entry_d S S f := TS ▸ ST
  have full : GraphFull (M := M) S S f := fun U US => ⟨U,US,((layer U).mp US).2⟩
  obtain ⟨k,kl,k',k'l,wk,kk',ke,fixed⟩ := crit
  rintro ⟨i,inj⟩
  obtain ⟨inc,iinc⟩ := ZF.exists_inclusionInjection z J (ol.transitive k kl)
  obtain ⟨p,pinj⟩ := ZF.exists_compositionInjection z J iinc inj
  exact no_critical_injection_of_full z rw lim fmap
    (graphDelta0_of_smap z hw tr tr src src fmap) Sfix ke kk' (ol.mem kl) fixed
    Classical.em ⟨ω,wk⟩ full pinj

#print axioms antichain_fixed_layer_small
end Goldberg.Internal
