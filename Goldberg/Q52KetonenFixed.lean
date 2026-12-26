import Goldberg.Q52KetonenWf
import Goldberg.BerkeleyQuotient

/-! Goldberg 4.6 and fixed Ketonen-rank layers. Work with actual
self-embeddings of limit-rank segments and actual derived seed
ultrafilters. No assertion of external well-foundedness is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Any ordinal-fixing rank self-embedding compares its original
ultrafilter with the image by the actual strict Ketonen order,
unless the image is exactly the original ultrafilter.
The test bound is a single ordinal high enough to detect every
failure of reduced-product well-foundedness on δ. -/
theorem ketonen_embedding_dichotomy
    {ω α V c R j δ ξ K U G : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (od : M.IsOrdinal δ) (δfix : Rd_entry_d δ δ j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (allK : ∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F)
    (ue : Rd_entry_d U G j) (uult : Maximal_d (ℳ := M) δ U)
    (gult : Maximal_d (ℳ := M) δ G) :
    U = G ∨ KetLt (M := M) K U G := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have δV := map.1.1.input_mem_of_pairMember δfix
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  have pV := v_power_mem_l J rk lim δV hP
  obtain ⟨ξ',_,ξe⟩ := map.1.1.2.2 ξ ξV
  obtainₛ e,he := ⟪∅[M]⟫
  let emb := (show Spred_emb_d J ω V e V e j from
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩)
  obtainₛ A,hA := ⟪i ∈ δ | ∃ t, rd_entry0_sat_l(i,t,j) ∧ i ∈ t⟫ using J
  obtainₛ B,hB := ⟪i ∈ δ | i ∉ A⟫
  rcases maximal_decides_d kp hP gult (fun i ia => ((hA i).mp ia).1) hB with AG | BG
  · right
    have rows (i : M.Domain) (iA : M.mem i A) :
        ∃ W, M.mem W K ∧ Ed_filter_d J j i δ W := by
      obtain ⟨id',t,it,ile⟩ := (hA i).mp iA
      obtain ⟨W,wtrace,wult⟩ := ed_ultrafilter_l J z hw emb tr tr hP pV δfix id'
      have wf := derived_filter_reduced_wellfounded z hw rk lim tr src src map δfix id' ξe oξ wtrace
      exact ⟨W,(allK W).mpr ⟨wult.1,wult.2.1,fun η oη =>
        (ketReducedWf_iff z).mpr (test W wult.1.1 wf η oη)⟩,wtrace⟩
    obtainₛ h,hf,hread := ⟪i ∈ A ↦ W ∈ K | Ed_filter_d(j,i,δ,W) ∧ W ∈ K⟫ using J
    case total =>
      intro i iA
      obtain ⟨W,WK,wt⟩ := rows i iA
      exact ⟨W,wt,WK⟩
    case unique =>
      intro i _ W W' wt wt'
      exact ed_filter_unique_l J z.1 wt.1 wt'.1
    refine ⟨A,h,AG,fn0_of_function_l kp hf,?_,?_⟩
    · intro i iA W WK iW
      obtain ⟨id',t,it,ilt⟩ := (hA i).mp iA
      exact (ed_filter_member_l J map.1.1.1 ((hread i W).mp iW).2.1
        (od.transitive i id') it).mpr ilt
    · intro T TU
      have sub := uult.1.1 T TU
      obtain ⟨T',_,TE⟩ := map.1.1.2.2 T (v_subset_mem_l J rk δV sub)
      have TG := (map.member_l J z hw src src TE ue).mp TU
      obtain ⟨C,CG,cA,cT⟩ := gult.1.2.2.2 A T' AG TG
      refine ⟨C,CG,fun i iC => ?_⟩
      obtain ⟨W,WK,iW⟩ := hf.2.2 i (cA i iC)
      exact ⟨W,iW,(ed_filter_member_l J map.1.1.1 ((hread i W).mp iW).2.1 sub TE).mpr (cT i iC)⟩
  · left
    have fix (i : M.Domain) (iB : M.mem i B) : Rd_entry_d i i j := by
      obtain ⟨id',notA⟩ := (hB i).mp iB
      obtain ⟨t,_,it⟩ := map.1.1.2.2 i (tr δ δV i id')
      have oι := od.mem id'
      have ot := map.ordinal_l z hw tr tr src src it oι
      have subset := map.ordinal_le_l z hw tr tr src src it oι
      rcases KP.ordinal_trichotomy_l kp oι ot with eq | lt | gt
      · exact eq.symm ▸ it
      · exact (notA ((hA i).mpr ⟨id',t,it,lt⟩)).elim
      · exact (KP.mem_irrefl_d kp t (subset t gt)).elim
    have sub : M.MemberSubset U G := by
      intro T TU
      have tδ := uult.1.1 T TU
      obtain ⟨T',_,TE⟩ := map.1.1.2.2 T (v_subset_mem_l J rk δV tδ)
      have TG := (map.member_l J z hw src src TE ue).mp TU
      obtain ⟨C,CG,cB,cT⟩ := gult.1.2.2.2 B T' BG TG
      exact gult.1.2.2.1 C T CG (fun i iC =>
        (map.member_l J z hw src src (fix i (cB i iC)) TE).mpr (cT i iC)) tδ
    exact z.1.eq_of_same_members U G (fun T => ⟨sub T,uult.2.2 G gult.1 gult.2.1 sub T⟩)

/-- Equal ranks actually force the original ultrafilter fixed, once
one has the exact actual filter-rank certificate. -/
theorem ketonen_fixed_of_equal_rank
    {ω α V c R j δ ξ K r rel U G a : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (od : M.IsOrdinal δ) (δfix : Rd_entry_d δ δ j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ T, M.mem T W → M.MemberSubset T δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (allK : ∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F)
    (read : ∀ F G, Rd_entry_d F G rel ↔ M.mem F K ∧ M.mem G K ∧ KetLt (M := M) K F G)
    (wr : Wr_d J K rel r) (UK : M.mem U K) (GK : M.mem G K)
    (ue : Rd_entry_d U G j) (uult : Maximal_d (ℳ := M) δ U)
    (gult : Maximal_d (ℳ := M) δ G)
    (ua : M.PairMember J U a r) (ga : M.PairMember J G a r) : U = G := by
  rcases ketonen_embedding_dichotomy z hw rk lim src map od δfix oξ ξV test allK ue uult gult with eq | lt
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) a
      (tagged_rank_strict z wr UK ((read U G).mpr ⟨UK,GK,lt⟩) ua ga)).elim

#print axioms ketonen_embedding_dichotomy
#print axioms ketonen_fixed_of_equal_rank
end Goldberg.Internal
