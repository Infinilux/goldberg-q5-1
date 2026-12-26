import Goldberg.Q52ApplicationIterates

/-! The actual embedding order on well-founded ordinal filters.
A powerset map is Ketonen if every well-founded proper filter
pulls back to a well-founded proper filter. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate KetPowerPullback / ketPowerPullback_m (δ e) in M :=
  ⟪∀ H, KetWfFilter(δ,H) → ∃ U, KetWfFilter(δ,U) ∧
    ∀ B, B ∈ U ↔ B ⊆ δ ∧ ∃ B', rd_entry0_sat_l(B,B',e) ∧ B' ∈ H⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate KetEmbeddingLe / ketEmbeddingLe_m[𝒞] (ω δ F G) in M using I :=
  ⟪∃ P c R e, Formula.satisfies_isPowerSet_iff(P,δ) ∧
      smem_sat_l(c,P,R) ∧ smap_sat_l(ω,c,c,P,P,e) ∧ KetPowerPullback(δ,e) ∧
      ∀ B ∈ F, ∃ B', rd_entry0_sat_l(B,B',e) ∧ B' ∈ G⟫

set_predicate KetEmbeddingAntichain / ketEmbeddingAntichain_m[𝒞] (ω δ A) in M using I :=
  ⟪(∀ U ∈ A, KetWfFilter(δ,U) ∧ KetMaximal(δ,U)) ∧
    ∀ U ∈ A, ∀ V ∈ A, KetEmbeddingLe(ω,δ,U,V) → U = V⟫
end

/-- All seed-derived filters for the actual high-rank map form one
actual table of fully well-founded ultrafilters. -/
theorem ketonen_seed_table
    {ω α V c R j δ ξ K : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (δfix : Rd_entry_d δ δ j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (allK : ∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F) :
    ∃ h, M.IsSetFunctionFromTo J h δ K ∧ ∀ i U,
      M.PairMember J i U h → Ed_filter_d J j i δ U := by
  have tr := v_transitive_l J rk
  have δV := map.1.1.input_mem_of_pairMember δfix
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  have pV := v_power_mem_l J rk lim δV hP
  obtain ⟨ξ',_,ξe⟩ := map.1.1.2.2 ξ ξV
  obtainₛ e,he := ⟪∅[M]⟫
  let emb := (show Spred_emb_d J ω V e V e j from
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩)
  have rows (i : M.Domain) (iδ : M.mem i δ) : ∃ W, M.mem W K ∧ Ed_filter_d J j i δ W := by
    obtain ⟨W,trace,ult⟩ := ed_ultrafilter_l J z hw emb tr tr hP pV δfix iδ
    have wf := derived_filter_reduced_wellfounded z hw rk lim tr src src map δfix iδ ξe oξ trace
    exact ⟨W,(allK W).mpr ⟨ult.1,ult.2.1,fun η oη =>
      (ketReducedWf_iff z).mpr (test W ult.1.1 wf η oη)⟩,trace⟩
  obtainₛ h,hf,hread := ⟪i ∈ δ ↦ W ∈ K | Ed_filter_d(j,i,δ,W) ∧ W ∈ K⟫ using J
  case total =>
    intro i iδ
    obtain ⟨W,WK,tr⟩ := rows i iδ
    exact ⟨W,tr,WK⟩
  case unique =>
    intro i _ W W' tr tr'
    exact ed_filter_unique_l J z.1 tr.1 tr'.1
  exact ⟨h,hf,fun i U iU => ((hread i U).mp iU).2.1⟩

/-- Restriction of a high rank self-map to the actual powerset is a
Ketonen function, not just an arbitrary elementary powerset map.
The pullback is the genuine well-founded limit of its seed table. -/
theorem ketonen_power_pullback_of_rank
    {ω α V c R j δ ξ P e : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (δfix : Rd_entry_d δ δ j) (pow : M.IsPowerSetOf P δ)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (read : ∀ B B', Rd_entry_d B B' e ↔ M.mem B P ∧ Rd_entry_d B B' j) :
    KetPowerPullback (M := M) δ e := by
  obtain ⟨K,allK⟩ := ketonen_filter_space z δ
  obtain ⟨h,hf,hread⟩ := ketonen_seed_table z hw rk lim src map δfix oξ ξV test allK
  have δV := map.1.1.input_mem_of_pairMember δfix
  intro H hwf
  obtain ⟨U,limit,uwf⟩ := ketonen_limit_exists z hwf hwf.1.2.1
    (fun i iδ => by
      obtain ⟨T,TK,iT⟩ := hf.2.2 i iδ
      exact ⟨T,iT,(allK T).mp TK⟩) hf.1
  refine ⟨U,uwf,fun B => ⟨?_,?_⟩⟩
  · intro BU
    obtain ⟨Bδ,A,AH,all⟩ := (limit B).mp BU
    obtain ⟨B',_,Be⟩ := map.1.1.2.2 B (v_subset_mem_l J rk δV Bδ)
    have B'δ := (map.subset_l z hw (v_transitive_l J rk) (v_transitive_l J rk) src src Be δfix).mp Bδ
    have BG := hwf.1.2.2.1 A B' AH (fun i iA => by
      obtain ⟨T,iT,BT⟩ := all i iA
      exact (ed_filter_member_l J map.1.1.1 (hread i T iT) Bδ Be).mp BT) B'δ
    exact ⟨Bδ,B',(read B B').mpr ⟨(pow B).mpr Bδ,Be⟩,BG⟩
  · rintro ⟨Bδ,B',Be,B'H⟩
    refine (limit B).mpr ⟨Bδ,B',B'H,fun i iB => ?_⟩
    obtain ⟨T,_,iT⟩ := hf.2.2 i (hwf.1.1 B' B'H i iB)
    exact ⟨T,iT,(ed_filter_member_l J map.1.1.1 (hread i T iT) Bδ ((read B B').mp Be).2).mpr iB⟩

/-- Distinct well-founded ultrafilter extensions containing the same
thin stationary set make an actual antichain in the precise
Goldberg embedding order. -/
theorem thin_stationary_ultrafilter_antichain
    {ω δ A S : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (thin : ThinStationary (M := M) δ S)
    (family : ∀ U, M.mem U A → KetWfFilter (M := M) δ U ∧
      Maximal_d (ℳ := M) δ U ∧ M.mem S U ∧ ∀ C, Oc_club_d δ C → M.mem C U) :
    KetEmbeddingAntichain J ω δ A := by
  refine ⟨fun U UA => ⟨(family U UA).1,(family U UA).2.1⟩,fun U UA W WA le => ?_⟩
  obtain ⟨P,c,R,e,pow,src,map,_,cmp⟩ := le
  obtain ⟨_,uu,SU,_⟩ := family U UA
  obtain ⟨_,wu,SW,clubs⟩ := family W WA
  have sub := thin_stationary_embedding_included z hw wd reg pow src map uu.1 wu.1 wu.2.1
    clubs cmp SU SW thin
  exact fun x => ⟨sub x,uu.2.2 W wu.1 wu.2.1 sub x⟩

#print axioms ketonen_seed_table
#print axioms ketonen_power_pullback_of_rank
#print axioms thin_stationary_ultrafilter_antichain

set_predicate KetPowerLipschitz / ketPowerLipschitz_m (δ e) in M :=
  ⟪∀ a ∈ δ, ∀ X Y X' Y',
    X ⊆ δ → Y ⊆ δ → rd_entry0_sat_l(X,X',e) → rd_entry0_sat_l(Y,Y',e) →
    (∀ x ∈ a, x ∈ X ↔ x ∈ Y) → ∀ x ∈ a, x ∈ X' ↔ x ∈ Y'⟫

private set_predicate PrefixAgreement / prefixAgreement_m (a X Y) in M satisfies prefixAgreement_sat :=
  ⟪∀ x ∈ a, x ∈ X ↔ x ∈ Y⟫

private theorem prefixAgreement_delta {n : Nat} (a X Y : Term n) :
    Formula.IsDelta0 (prefixAgreement_m a X Y) :=
  .forallMem _ (.iff (.mem ..) (.mem ..))

/-- The Lipschitz condition in Goldberg's definition of the embedding
order is automatic for an actual elementary powerset self-map. -/
theorem ketonen_power_embedding_lipschitz
    {ω δ P c R e : M.Domain} (hw : M.IsOmega ω) (od : M.IsOrdinal δ)
    (pow : M.IsPowerSetOf P δ)
    (src : Smem_d J c P R) (map : Smap_d J ω c c P P e) :
    KetPowerLipschitz (M := M) δ e := by
  have tr : M.TransitiveSet P := fun a aP x xa => (pow x).mpr
    (od.transitive x ((pow a).mp aP x xa))
  intro a aδ X Y X' Y' _Xδ _Yδ Xe Ye agree
  obtain ⟨a',_,ae⟩ := map.1.1.2.2 a ((pow a).mpr (od.transitive a aδ))
  have sub := map.ordinal_le_l z hw tr tr src src ae (od.mem aδ)
  have bd : GraphDelta0 e := graphDelta0_of_smap z hw tr tr src src map
  have move := bd (prefixAgreement_m (.bound 0) (.bound 1) (.bound 2)) (prefixAgreement_delta ..) (by decide)
    (triple M a X Y) (triple M a' X' Y')
    (Fin.cases ae (Fin.cases Xe (Fin.cases Ye (fun i => Fin.elim0 i))))
  rw [prefixAgreement_sat,prefixAgreement_sat] at move
  exact fun x xa => move.mp agree x (sub x xa)

#print axioms ketonen_power_embedding_lipschitz
end Goldberg.Internal
