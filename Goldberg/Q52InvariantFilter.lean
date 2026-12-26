import Goldberg.Q52KetonenEmbeddingOrder
import Goldberg.Q52TraceExtension

/-! The Ketonen descent in Goldberg 4.14 simplifies for a canonically
invariant filter. A small family of actual seed tables cannot move
some ordinal at every point of a large set. Otherwise the intersection
of the seed rows, restricted to that ordinal, is a strict self-descent.
The row filters and the comparison are all actual internal sets. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52AllSeedLarge / q52AllSeedLarge_m[𝒞] (δ S i B) in M using I :=
  ⟪∀ j ∈ S, ∃ U, Ed_filter_d(j,i,δ,U) ∧ B ∈ U⟫
set_predicate Q52RestrictedSeedRow / q52RestrictedSeedRow_m[𝒞] (δ S i E) in M using I :=
  ⟪∀ B, B ∈ E ↔ B ⊆ δ ∧ ∃ A, A ⊆ δ ∧ Q52AllSeedLarge(δ,S,i,A) ∧
    ∀ a ∈ A, a ∈ i → a ∈ B⟫
end

/-- The actual intersection of all row filters, restricted to i, is
proper and fully well-founded if at least one of the rows contains i.
This is the seed restriction required in Goldberg 4.14. -/
theorem invariant_seed_restriction {δ S i : M.Domain}
    (od : M.IsOrdinal δ) (id : M.mem i δ)
    (rows : ∀ j, M.mem j S → ∃ U, KetWfFilter (M := M) δ U ∧ Ed_filter_d J j i δ U)
    (moving : ∃ j U, M.mem j S ∧ KetWfFilter (M := M) δ U ∧
      Ed_filter_d J j i δ U ∧ M.mem i U) :
    ∃ E, Q52RestrictedSeedRow J δ S i E ∧ KetWfFilter (M := M) δ E ∧ M.mem i E := by
  obtain ⟨j₀,U₀,jS,uwf,utr,iU⟩ := moving
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ E,hE := ⟪B ∈ P | ∃ A, A ⊆ δ ∧ Q52AllSeedLarge(δ,S,i,A) ∧
    ∀ a ∈ A, a ∈ i → a ∈ B⟫ using J
  have read : Q52RestrictedSeedRow J δ S i E := fun B =>
    (hE B).trans ⟨fun ⟨bp,h⟩ => ⟨(hP B).mp bp,h⟩,
      fun ⟨bd,h⟩ => ⟨(hP B).mpr bd,h⟩⟩
  have large : Q52AllSeedLarge J δ S i δ := fun j js => by
    obtain ⟨U,uw,ut⟩ := rows j js
    exact ⟨U,ut,uw.1.2.1⟩
  have sub : M.MemberSubset E U₀ := by
    intro B BE
    obtain ⟨bd,A,ad,all,inc⟩ := (read B).mp BE
    obtain ⟨U,tr,AU⟩ := all j₀ jS
    obtain rfl := ed_filter_unique_l J z.1 tr utr
    obtain ⟨C,CU,ca,ci⟩ := uwf.1.2.2.2 A i AU iU
    exact uwf.1.2.2.1 C B CU (fun a ac => inc a (ca a ac) (ci a ac)) bd
  refine ⟨E,read,⟨⟨fun B BE => ((read B).mp BE).1,
    (read δ).mpr ⟨fun _ h => h,δ,(fun _ h => h),large,fun a ad _ => ad⟩,?_,?_⟩,
    fun B BE => uwf.2.1 B (sub B BE),?_⟩,
    (read i).mpr ⟨od.transitive i id,δ,(fun _ h => h),large,fun a _ ai => ai⟩⟩
  · intro B C BE bc cd
    obtain ⟨_,A,ad,all,inc⟩ := (read B).mp BE
    exact (read C).mpr ⟨cd,A,ad,all,fun a aa ai => bc a (inc a aa ai)⟩
  · intro B C BE CE
    obtain ⟨bd,A,ad,allA,incB⟩ := (read B).mp BE
    obtain ⟨cd,T,td,allT,incC⟩ := (read C).mp CE
    obtainₛ R,hR := ⟪a ∈ A | a ∈ T⟫
    obtainₛ L,hL := ⟪a ∈ B | a ∈ C⟫
    have allR : Q52AllSeedLarge J δ S i R := by
      intro j js
      obtain ⟨U,uw,ut⟩ := rows j js
      obtain ⟨V,vt,av⟩ := allA j js
      obtain ⟨W,wt,tw⟩ := allT j js
      have ev := ed_filter_unique_l J z.1 vt ut
      have ew := ed_filter_unique_l J z.1 wt ut
      subst V
      subst W
      obtain ⟨D,du,da,dt⟩ := uw.1.2.2.2 A T av tw
      exact ⟨U,ut,uw.1.2.2.1 D R du (fun a d => (hR a).mpr ⟨da a d,dt a d⟩)
        (fun a ar => ad a ((hR a).mp ar).1)⟩
    exact ⟨L,(read L).mpr ⟨fun a al => bd a ((hL a).mp al).1,R,
      (fun a ar => ad a ((hR a).mp ar).1),allR,fun a ar ai =>
        (hL a).mpr ⟨incB a ((hR a).mp ar).1 ai,incC a ((hR a).mp ar).2 ai⟩⟩,
      (fun a al => ((hL a).mp al).1),(fun a al => ((hL a).mp al).2)⟩
  · intro ξ oξ
    apply (ketReducedWf_iff z).mpr
    intro T tf ne
    obtain ⟨f,ft,min⟩ := (ketReducedWf_iff z).mp (uwf.2.2 ξ oξ) T tf ne
    exact ⟨f,ft,fun g gt ⟨B,BE,rB⟩ => min g gt ⟨B,sub B BE,rB⟩⟩

/-- All seed restrictions form an actual table on the large support,
and strict Ketonen well-foundedness rules out self-descent. -/
theorem invariant_seed_no_large_movement {δ S F A : M.Domain}
    (od : M.IsOrdinal δ) (fwf : KetWfFilter (M := M) δ F)
    (AF : M.mem A F)
    (rows : ∀ i j, M.mem i δ → M.mem j S →
      ∃ U, KetWfFilter (M := M) δ U ∧ Ed_filter_d J j i δ U)
    (moving : ∀ i, M.mem i A → ∃ j U, M.mem j S ∧
      KetWfFilter (M := M) δ U ∧ Ed_filter_d J j i δ U ∧ M.mem i U)
    (meet : ∀ B, M.mem B F → ∃ C, M.mem C F ∧
      ∀ i, M.mem i C → Q52AllSeedLarge J δ S i B) : False := by
  obtain ⟨K,allK⟩ := ketonen_filter_space z δ
  obtainₛ h,hf,hread := ⟪i ∈ A ↦ E ∈ K | Q52RestrictedSeedRow(δ,S,i,E) ∧
    i ∈ E ∧ E ∈ K⟫ using J
  case total =>
    intro i ia
    obtain ⟨E,read,wf,ie⟩ := invariant_seed_restriction z od (fwf.1.1 A AF i ia)
      (rows i · (fwf.1.1 A AF i ia)) (moving i ia)
    exact ⟨E,read,ie,(allK E).mpr wf⟩
  case unique =>
    intro i _ E T he ht
    exact z.1.eq_of_same_members E T (fun B => (he.1 B).trans (ht.1 B).symm)
  have lt : KetLt (M := M) K F F := by
    refine ⟨A,h,AF,fn0_of_function_l (ZF.modelsKP z) hf,?_,?_⟩
    · intro i _ E _ ie
      exact ((hread i E).mp ie).2.2.1
    · intro B BF
      obtain ⟨C,CF,all⟩ := meet B BF
      obtain ⟨D,DF,da,dc⟩ := fwf.1.2.2.2 A C AF CF
      refine ⟨D,DF,fun i id => ?_⟩
      obtain ⟨E,_,ie⟩ := hf.2.2 i (da i id)
      have read := ((hread i E).mp ie).2.1
      exact ⟨E,ie,(read B).mpr ⟨fwf.1.1 B BF,B,fwf.1.1 B BF,
        all i (dc i id),fun a ba _ => ba⟩⟩
  obtainₛ T,hT := ⟪{F,F}⟫
  have sub : M.MemberSubset T K := fun V vt => ((hT V).mp vt).elim
    (fun eq => eq.symm ▸ (allK F).mpr fwf) (fun eq => eq.symm ▸ (allK F).mpr fwf)
  obtain ⟨V,vt,min⟩ := ketonen_minimal_in_set z od allK sub ⟨F,(hT F).mpr (.inl rfl)⟩
  have ev : V = F := ((hT V).mp vt).elim id id
  subst V
  exact min F vt lt

#print axioms invariant_seed_restriction
#print axioms invariant_seed_no_large_movement

/-- The non-ordinal family of all images of B can be met simultaneously,
using the powerset injection induced by its actual surjection from S.
No wellorder or choice function on S is assumed. -/
theorem invariant_seed_family_meet {δ κ F S PS B : M.Domain}
    (od : M.IsOrdinal δ) (ok : M.IsOrdinal κ)
    (fil : IsFilter_d (ℳ := M) δ F) (complete : OrdComplete z κ F)
    (pS : M.IsPowerSetOf PS S) (small : ¬ M.CardinalLessOrEqual J κ PS)
    (_BF : M.mem B F)
    (func : ∀ j, M.mem j S → M.IsSetFunction J j)
    (image : ∀ j, M.mem j S → ∃ T, M.mem T F ∧ Rd_entry_d B T j)
    (seeds : ∀ i j, M.mem i δ → M.mem j S →
      ∃ U, KetWfFilter (M := M) δ U ∧ Ed_filter_d J j i δ U)
    (trace : ∀ i j U T, M.mem i δ → M.mem j S → Ed_filter_d J j i δ U →
      Rd_entry_d B T j → (M.mem B U ↔ M.mem i T)) :
    ∃ C, M.mem C F ∧ ∀ i, M.mem i C → Q52AllSeedLarge J δ S i B := by
  obtainₛ T,hT := ⟪X ∈ F | ∃ j ∈ S, rd_entry0_sat_l(B,X,j)⟫ using J
  obtainₛ PT,pT := ⟪𝒫(T)⟫
  obtainₛ f,ff,hf := ⟪p ∈ PT ↦ q ∈ PS | ∀ j, j ∈ q ↔
    j ∈ S ∧ ∃ X ∈ p, rd_entry0_sat_l(B,X,j)⟫ using J
  case total =>
    intro p pp
    obtainₛ q,hq := ⟪j ∈ S | ∃ X ∈ p, rd_entry0_sat_l(B,X,j)⟫ using J
    exact ⟨q,hq⟩
  case unique =>
    intro p _ q r hq hr
    exact z.1.eq_of_same_members q r (fun j => (hq j).trans (hr j).symm)
  case bound =>
    intro p q _ hq
    exact (pS q).mpr (fun j jq => ((hq j).mp jq).1)
  have inj : M.IsSetInjectionFromTo J f PT PS := ⟨ff,fun p q r pr qr => by
    have sub {p q : M.Domain} (pr : M.PairMember J p r f)
        (qr : M.PairMember J q r f) : M.MemberSubset p q := by
      intro X xp
      obtain ⟨_,j,jS,bX⟩ := (hT X).mp ((pT p).mp ((hf p r).mp pr).1 X xp)
      have jr := (((hf p r).mp pr).2 j).mpr ⟨jS,X,xp,bX⟩
      obtain ⟨_,Y,yq,bY⟩ := (((hf q r).mp qr).2 j).mp jr
      exact ((func j jS).2 B X Y bX bY).symm ▸ yq
    exact z.1.eq_of_same_members p q (fun X => ⟨sub pr qr X,sub qr pr X⟩)⟩
  have sm : ¬ M.CardinalLessOrEqual J κ PT := fun ⟨g,gi⟩ =>
    small (ZF.exists_compositionInjection z J gi inj)
  obtain ⟨C,CF,all⟩ := ordinal_filter_small_family_intersection z od ok fil complete
    (fun X xt => ((hT X).mp xt).1) pT sm
  refine ⟨C,CF,fun i ic j js => ?_⟩
  obtain ⟨X,XF,bX⟩ := image j js
  have id := fil.1 C CF i ic
  obtain ⟨U,_,ut⟩ := seeds i j id js
  exact ⟨U,ut,(trace i j U X id js ut bX).mpr
    (all X ((hT X).mpr ⟨XF,j,js,bX⟩) i ic)⟩

/-- The common fixed ordinals of a small actual family of rank
selfmaps are positive for an invariant, sufficiently complete and
fully well-founded filter. Consequently the common image is positive.
This removes the Ketonen-minimal counterexample and equal-rank
uniformization from the invariant-filter special case of 4.14. -/
theorem invariant_embedding_common_fixed_positive
    {ω α V δ ξ κ F S PS : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (od : M.IsOrdinal δ) (ok : M.IsOrdinal κ)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (fwf : KetWfFilter (M := M) δ F) (complete : OrdComplete z κ F)
    (pS : M.IsPowerSetOf PS S) (small : ¬ M.CardinalLessOrEqual J κ PS)
    (maps : ∀ j, M.mem j S → ∃ c R, Smem_d J c V R ∧
      Smap_d J ω c c V V j ∧ Rd_entry_d δ δ j ∧ Rd_entry_d F F j) :
    ∃ C, (∀ i, M.mem i C ↔ M.mem i δ ∧ ∀ j, M.mem j S → Rd_entry_d i i j) ∧
      ∀ B, M.mem B F → ∃ i, M.mem i B ∧ M.mem i C := by
  let Kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  obtain ⟨K,allK⟩ := ketonen_filter_space z δ
  have seeds (i j : M.Domain) (id : M.mem i δ) (js : M.mem j S) :
      ∃ U, KetWfFilter (M := M) δ U ∧ Ed_filter_d J j i δ U := by
    obtain ⟨c,R,src,map,df,ff⟩ := maps j js
    obtain ⟨h,hf,hr⟩ := ketonen_seed_table z hw rk lim src map df oξ ξV test allK
    obtain ⟨U,uk,iu⟩ := hf.2.2 i id
    exact ⟨U,(allK U).mp uk,hr i U iu⟩
  have meets (B : M.Domain) (bf : M.mem B F) : ∃ C, M.mem C F ∧
      ∀ i, M.mem i C → Q52AllSeedLarge J δ S i B := by
    refine invariant_seed_family_meet z od ok fwf.1 complete pS small bf ?_ ?_ seeds ?_
    · intro j js
      obtain ⟨c,R,src,map,_,_⟩ := maps j js
      exact map.1.1.1
    · intro j js
      obtain ⟨c,R,src,map,df,ff⟩ := maps j js
      obtain ⟨B',_,be⟩ := map.1.1.2.2 B
        (v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember df) (fwf.1.1 B bf))
      exact ⟨B',(map.member_l J z hw src src be ff).mp bf,be⟩
    · intro i j U T id js ut bt
      obtain ⟨c,R,src,map,_,_⟩ := maps j js
      exact ed_filter_member_l J map.1.1.1 ut (fwf.1.1 B bf) bt
  obtainₛ C,hC := ⟪i ∈ δ | ∀ j ∈ S, rd_entry0_sat_l(i,i,j)⟫ using J
  refine ⟨C,hC,fun B BF => ?_⟩
  apply Classical.byContradiction
  intro no
  apply invariant_seed_no_large_movement z od fwf BF seeds _ meets
  intro i ib
  have id := fwf.1.1 B BF i ib
  have ni : ¬ M.mem i C := fun h => no ⟨i,ib,h⟩
  have nj : ∃ j, M.mem j S ∧ ¬ Rd_entry_d i i j := by
    exact Classical.byContradiction (fun h => ni ((hC i).mpr ⟨id,
      fun j js => Classical.byContradiction (fun nj => h ⟨j,js,nj⟩)⟩))
  obtain ⟨j,js,nj⟩ := nj
  obtain ⟨c,R,src,map,df,ff⟩ := maps j js
  obtain ⟨t,_,it⟩ := map.1.1.2.2 i (tr δ (map.1.1.input_mem_of_pairMember df) i id)
  have oi := od.mem id
  have ot := map.ordinal_l z hw tr tr src src it oi
  have le := map.ordinal_le_l z hw tr tr src src it oi
  have lt : M.mem i t := by
    rcases KP.ordinal_trichotomy_l Kp oi ot with eq | lt | gt
    · exact (nj (eq.symm ▸ it)).elim
    · exact lt
    · exact (KP.mem_irrefl_d Kp t (le t gt)).elim
  obtain ⟨U,uw,ut⟩ := seeds i j id js
  exact ⟨j,U,js,uw,ut,(ed_filter_member_l J map.1.1.1 ut
    (od.transitive i id) it).mpr lt⟩

#print axioms invariant_seed_family_meet
#print axioms invariant_embedding_common_fixed_positive
end Goldberg.Internal
