import Goldberg.Q52HighSmallSource
import Goldberg.Q52DerivedComplete
import Goldberg.Q52WellorderedUltrafilters

/-! Uniformly high completeness of the fine source, with every
requested fixed index bound below λ. No derived source is asserted
to have completeness above λ. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)
private set_predicate KUltraBounded / kUltraBounded_m (D P U) in M satisfies kUltraBounded_sat :=
  ⟪U ⊆ P ∧ D ∈ U ∧
    (∀ A ∈ U, ∃ x ∈ A, ¬ ⊥) ∧
    (∀ A ∈ U, ∀ B ∈ P, A ⊆ B → B ∈ U) ∧
    (∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, C ⊆ A ∧ C ⊆ B) ∧
    ∀ A ∈ P, ∀ B ∈ P, (∀ x ∈ D, x ∈ B ↔ x ∉ A) → A ∈ U ∨ B ∈ U⟫

private theorem kUltraBounded_delta {n : Nat} (D P U : Term n) :
    Formula.IsDelta0 (kUltraBounded_m D P U) :=
  .conj (.atom ..) (.conj (.mem ..)
    (.conj (.forallMem _ (.existsMem _ (.neg .falsum)))
      (.conj (.forallMem _ (.forallMem _ (.imp (.atom ..) (.mem ..))))
        (.conj (.forallMem _ (.forallMem _ (.existsMem _ (.conj (.atom ..) (.atom ..)))))
          (.forallMem _ (.forallMem _ (.imp (.forallMem _ (.iff (.mem ..) (.neg (.mem ..))))
            (.disj (.mem ..) (.mem ..)))))))))

include z in
private theorem kUltraBounded_iff {D P U : M.Domain} (pow : M.IsPowerSetOf P D) :
    KUltraBounded (M := M) D P U ↔ Maximal_d (ℳ := M) D U := by
  let K := ZF.modelsKP z
  constructor
  · rintro ⟨sub,top,proper,up,meets,decides⟩
    apply maximal_of_decides_d K
      ⟨fun A AU => (pow A).mp (sub A AU),top,fun A B AU ab bd => up A AU B ((pow B).mpr bd) ab,fun A B AU BU => meets A AU B BU⟩
      (fun A AU => (proper A AU).imp fun x hx => hx.1)
    intro A B ad hc
    exact decides A ((pow A).mpr ad) B ((pow B).mpr fun x hx => ((hc x).mp hx).1)
      (fun x xd => (hc x).trans ⟨And.right,fun ha => ⟨xd,ha⟩⟩)
  · intro h
    refine ⟨fun A AU => (pow A).mpr (h.1.1 A AU),h.1.2.1,fun A AU =>
      (h.2.1 A AU).imp fun x hx => ⟨hx,id⟩,fun A AU B BP sub =>
      h.1.2.2.1 A B AU sub ((pow B).mp BP),fun A AU B BU => h.1.2.2.2 A B AU BU,?_⟩
    intro A AP B BP comp
    exact maximal_decides_d K pow h ((pow A).mp AP) (fun x => ⟨fun xb =>
      ⟨(pow B).mp BP x xb,(comp x ((pow B).mp BP x xb)).mp xb⟩,
      fun ⟨xd,xa⟩ => (comp x xd).mpr xa⟩)

private set_predicate KFineBounded / kFineBounded_m (Y U) in M satisfies kFineBounded_sat :=
  ⟪∀ b ∈ Y, ∃ D ∈ U, ∀ σ ∈ D, b ∈ σ⟫

private theorem kFineBounded_delta {n : Nat} (Y U : Term n) :
    Formula.IsDelta0 (kFineBounded_m Y U) :=
  .forallMem _ (.existsMem _ (.forallMem _ (.mem ..)))

/-- A true powerset is preserved between limit-rank segments (all
subsets of the relevant set are already inside the segment). -/
private theorem full_power_image
    {ω α β V W c d R T j D D' P P' : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (hw' : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W j)
    (de : Rd_entry_d D D' j) (pe : Rd_entry_d P P' j) (hp : M.IsPowerSetOf P D) :
    M.IsPowerSetOf P' D' := by
  have dv := map.1.1.input_mem_of_pairMember de
  have dw := map.1.1.output_mem_of_pairMember de
  have move := map.power_l z hw (v_transitive_l J hv) (v_transitive_l J hw') src dst de pe
    (fun A => (hp A).trans ⟨fun h => ⟨v_subset_mem_l J hv dv h,h⟩,And.right⟩)
  exact fun A => (move A).trans ⟨And.right,fun h => ⟨v_subset_mem_l J hw' dw h,h⟩⟩

private set_predicate KSmallPower / kSmallPower_m (δ σ) in M satisfies kSmallPower_sat :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,σ) ∧ ¬ ∃ g, co_inj0_sat_l(δ,P,g)⟫

private theorem kSmallPower_iff
    {α V : M.Domain} (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V})
    {n : Nat} (ρ : Env (rt_model_l V ne) n) (δ σ : Term n) :
    Formula.satisfies ρ (kSmallPower_m δ σ) ↔
      KSmallPower (M := M) (δ.eval ρ).val (σ.eval ρ).val := by
  let d := (δ.eval ρ).val
  let s := (σ.eval ρ).val
  let dv := (δ.eval ρ).property
  let sv := (σ.eval ρ).property
  have tv := v_transitive_l J hv
  let K := ZF.modelsKP z
  have full (P : (rt_model_l V ne).Domain) :
      (rt_model_l V ne).IsPowerSetOf P (σ.eval ρ) ↔ M.IsPowerSetOf P.val s := by
    constructor
    · intro p A
      constructor
      · intro AP
        exact fun x xa => (p ⟨A,tv P.val P.property A AP⟩).mp AP
          ⟨x,tv A (tv P.val P.property A AP) x xa⟩ xa
      · intro As
        exact (p ⟨A,v_subset_mem_l J hv sv As⟩).mpr fun t ht => As t.val ht
    · intro p A
      exact (p A.val).trans ⟨fun as' t ht => as' t.val ht,fun as' x hx =>
        as' ⟨x,tv A.val A.property x hx⟩ hx⟩
  have inj (P : (rt_model_l V ne).Domain) (g : (rt_model_l V ne).Domain) :
      Formula.satisfies ((ρ.push P).push g)
        (co_inj0_m δ.weaken.weaken (.bound 1) .newest) ↔
      M.IsSetInjectionFromTo J g.val d P.val := by
    have h := (rt_model_delta_l tv ne (co_inj0_delta_l δ.weaken.weaken (.bound 1) .newest)
      ((ρ.push P).push g)).trans ((co_inj0_sat_l z.1 ..).trans (co_inj0_iff_l K))
    cases δ <;> exact h
  have small (P : (rt_model_l V ne).Domain) :
      (¬ ∃ g : (rt_model_l V ne).Domain, M.IsSetInjectionFromTo J g.val d P.val) ↔
      ¬ M.CardinalLessOrEqual J d P.val := by
    constructor
    · rintro no ⟨g,gi⟩
      obtain ⟨B,Bv,dB,pB⟩ := v_joint_bound_l J hv dv P.property
      have gv := v_relation_mem_l J hv lv Bv (F := g) (fun x hx => by
        obtain ⟨y,t,pair⟩ := gi.1.1.1 x hx
        have yt : M.PairMember J y t g := ⟨x,pair,hx⟩
        exact ⟨y,dB y (gi.1.input_mem_of_pairMember yt),t,pB t (gi.1.output_mem_of_pairMember yt),pair⟩)
      exact no ⟨⟨g,gv⟩,gi⟩
    · rintro no ⟨g,gi⟩
      exact no ⟨g.val,gi⟩
  simp only [kSmallPower_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isPowerSet_iff,Formula.satisfies_neg_iff,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest,full,KSmallPower]
  constructor
  · rintro ⟨P,p,h⟩
    exact ⟨P.val,p,fun ⟨g,gi⟩ => (small P).mp (fun ⟨g',gi'⟩ =>
      h ⟨g',(inj P g').mpr gi'⟩) ⟨g,(co_inj0_iff_l K).mp gi⟩⟩
  · rintro ⟨P,p,h⟩
    let P' : (rt_model_l V ne).Domain := ⟨P,v_power_mem_l J hv lv sv p⟩
    exact ⟨P',p,fun ⟨g,gi⟩ => h ⟨g.val,(co_inj0_iff_l K).mpr ((inj P' g).mp gi)⟩⟩

private noncomputable def kGoodSet_m {n : Nat} (D C δ : Term n) : Formula 1 n :=
  Formula.forallMem D (.iff (.mem .newest C.weaken) (kSmallPower_m δ.weaken .newest))

private theorem kGoodSet_iff {α V : M.Domain} (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V}) {n : Nat}
    (ρ : Env (rt_model_l V ne) n) (D C δ : Term n) :
    Formula.satisfies ρ (kGoodSet_m D C δ) ↔
      ∀ σ, M.mem σ (D.eval ρ).val →
        (M.mem σ (C.eval ρ).val ↔ KSmallPower (M := M) (δ.eval ρ).val σ) := by
  have tr := v_transitive_l J hv
  simp only [kGoodSet_m,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,kSmallPower_iff z hv lv ne,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  constructor
  · intro h σ σd
    exact h ⟨σ,tr _ (D.eval ρ).property σ σd⟩ σd
  · exact fun h σ σd => h σ.val σd

/-- The actual high-bound rank source gives a fine ultrafilter
concentrating on subsets whose powersets do not admit an injection
from ε, with ν-completeness and well-foundedness in the prescribed
range ξ. Both completeness and bounded well-foundedness are absolute
to the target ambient model. -/
theorem fine_complete_wellfounded_source_of_high_bound
    {ω ν θ Z PZ δ ε ξ : M.Domain} (hw : M.IsOmega ω)
    (high : HighSmallSourceBound J ω ν θ) (rankZ : V_d J θ Z)
    (pZ : M.IsPowerSetOf PZ Z) (no : ¬ M.CardinalLessOrEqual J ε PZ)
    (oξ : M.IsOrdinal ξ) :
    ∃ Y Space W C, M.IsPowerSetOf Y δ ∧ M.IsPowerSetOf Space Y ∧
      Maximal_d (ℳ := M) Space W ∧ OrdComplete z ν W ∧ ReducedWellFoundedOn z Space ξ W ∧
      M.mem C W ∧ (∀ σ, M.mem σ C →
        ∃ P, M.IsPowerSetOf P σ ∧ ¬ M.CardinalLessOrEqual J ε P) ∧
      (∀ B, M.mem B Y → ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) := by
  let K := ZF.modelsKP z
  obtain ⟨p₀,hp₀⟩ := (kp_pair_l K).total δ ξ
  obtain ⟨p,hp⟩ := (kp_pair_l K).total p₀ ε
  obtain ⟨β,V',rv',lv',pV',θV',_,_⟩ := limit_rank_for_parameters z
    (A := p) (ρ := θ) (lam := θ) (ζ := θ)
  have θβ := ZF.v_ordinal_height_l z rv' (v_ordinal_l J rankZ) θV'
  obtain ⟨α,V,c,d,R,T,j,q,αθ,rv,lv,src,dst,map,_,qe,νe,νfix⟩ :=
    high.2.2.2 β V' θβ lv' rv' p pV'
  have tv := v_transitive_l J rv
  have tw := v_transitive_l J rv'
  obtain ⟨q₀,ε₀,_,_,_,qe₀,εe⟩ := map.kpair_preimage_l z hw tv tw src dst qe hp
  obtain ⟨e,ξ₀,_,_,_,de,ξe⟩ := map.kpair_preimage_l z hw tv tw src dst qe₀ hp₀
  have εV' := map.1.1.output_mem_of_pairMember εe
  have ε₀V := map.1.1.input_mem_of_pairMember εe
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tv tw src dst map
  let ρ₁ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have oξ₀ : M.IsOrdinal ξ₀ := by
    have tr := bd (KP.ord0_m (.bound 0)) (KP.ord0_delta_l ..) (by decide)
      (ρ₁ ξ₀) (ρ₁ ξ) (fun _ => ξe)
    rw [KP.ord0_sat_l K,KP.ord0_sat_l K] at tr
    exact tr.mpr oξ
  have ev := map.1.1.input_mem_of_pairMember de
  obtainₛ Y₀,hY₀ := ⟪𝒫(e)⟫
  have yv := v_power_mem_l J rv lv ev hY₀
  obtain ⟨Y,yv',ye⟩ := map.1.1.2.2 Y₀ yv
  have hY := full_power_image z hw rv rv' src dst map de ye hY₀
  obtainₛ Space₀,hSpace₀ := ⟪𝒫(Y₀)⟫
  have sv := v_power_mem_l J rv lv yv hSpace₀
  obtain ⟨Space,sv',se⟩ := map.1.1.2.2 Space₀ sv
  have hSpace := full_power_image z hw rv rv' src dst map ye se hSpace₀
  obtainₛ a,ha := ⟪y ∈ Y | ∃ x ∈ Y₀, rd_entry0_sat_l(x,y,j)⟫ using J
  have ay : M.MemberSubset a Y := fun y ya => ((ha y).mp ya).1
  have aSpace : M.mem a Space := (hSpace a).mpr ay
  obtainₛ P₀,hP₀ := ⟪𝒫(Space₀)⟫
  have pv := v_power_mem_l J rv lv sv hP₀
  obtain ⟨P,_,pe⟩ := map.1.1.2.2 P₀ pv
  have hP := full_power_image z hw rv rv' src dst map se pe hP₀
  obtainₛ e₀,he₀ := ⟪∅[M]⟫
  let emb := (show Spred_emb_d J ω V e₀ V' e₀ j from
    ⟨c,R,d,T,src.empty_pred_l J he₀,dst.empty_pred_l J he₀,map⟩)
  obtain ⟨U,trace,ultra⟩ := ed_ultrafilter_l J z hw emb tv tw hP₀ pv se aSpace
  have uv := v_subset_mem_l J rv pv (fun B BU => (hP₀ B).mpr (ultra.1.1 B BU))
  obtain ⟨W,wv',ue⟩ := map.1.1.2.2 U uv
  have utransfer := bd (kUltraBounded_m (.bound 0) (.bound 1) (.bound 2))
    (kUltraBounded_delta ..) (by decide) (triple M Space₀ P₀ U)
    (triple M Space P W) (Fin.cases se (Fin.cases pe (Fin.cases ue (fun i => Fin.elim0 i))))
  rw [kUltraBounded_sat,kUltraBounded_sat] at utransfer
  have ultW := (kUltraBounded_iff z hP).mp (utransfer.mp ((kUltraBounded_iff z hP₀).mpr ultra))
  have fine : KFineBounded (M := M) Y₀ U := by
    intro b by₀
    obtain ⟨b',_,be⟩ := map.1.1.2.2 b (tv Y₀ yv b by₀)
    have by' := (map.member_l J z hw src dst be ye).mp by₀
    have ba := (ha b').mpr ⟨by',b,by₀,be⟩
    obtainₛ H,hH := ⟪x ∈ Space₀ | b ∈ x⟫
    have hsub : M.MemberSubset H Space₀ := fun x hx => ((hH x).mp hx).1
    obtain ⟨H',_,hE⟩ := map.1.1.2.2 H (v_subset_mem_l J rv sv hsub)
    let φ : Formula 1 3 := Formula.forallMem (.bound 0)
      (.iff (.mem .newest (.bound 2)) (.mem (.bound 3) .newest))
    have move := bd φ (.forallMem _ (.iff (.mem ..) (.mem ..))) (by decide)
      (triple M Space₀ H b) (triple M Space H' b')
      (Fin.cases se (Fin.cases hE (Fin.cases be (fun i => Fin.elim0 i))))
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff] at move
    have haH := (move.mp (fun x xd => (hH x).trans ⟨And.right,fun h => ⟨xd,h⟩⟩) a aSpace).mpr ba
    exact ⟨H,(trace H).mpr ⟨hsub,H',hE,haH⟩,fun σ hs => ((hH σ).mp hs).2⟩
  let ρ₂ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have ftransfer := bd (kFineBounded_m (.bound 0) (.bound 1)) (kFineBounded_delta ..)
    (by decide) (ρ₂ Y₀ U) (ρ₂ Y W) (Fin.cases ye (Fin.cases ue (fun i => Fin.elim0 i)))
  rw [kFineBounded_sat,kFineBounded_sat] at ftransfer
  have wfW := derived_filter_image_reduced_wellfounded z hw rv lv rv' lv' src dst map
    se aSpace ξe oξ₀ ue trace
  have aSmall : KSmallPower (M := M) ε a := by
    obtainₛ Pa,hPa := ⟪𝒫(a)⟫
    obtainₛ f,ff,hf := ⟪y ∈ a ↦ x ∈ Z | x ∈ Y₀ ∧ rd_entry0_sat_l(x,y,j)⟫ using J
    · intro y _ x x' hx hx'
      exact map.1.2 x x' y hx.2 hx'.2
    · intro y x _ hx
      exact ZF.v_mono_l J z rv rankZ ((v_ordinal_l J rankZ).transitive α αθ) x (tv Y₀ yv x hx.1)
    have ff_inj : M.IsSetInjectionFromTo J f a Z := ⟨ff,fun y y' x yx y'x =>
      map.1.1.1.2 x y y' ((hf y x).mp yx).2.2 ((hf y' x).mp y'x).2.2⟩
    obtain ⟨F,Fi⟩ := ZF.power_injection_l J z hPa pZ ff_inj
    refine ⟨Pa,hPa,fun ⟨g,gi⟩ => no ?_⟩
    exact ZF.exists_compositionInjection z J ((co_inj0_iff_l K).mp gi) Fi
  obtainₛ C₀,hC₀ := ⟪σ ∈ Space₀ | KSmallPower(ε₀,σ)⟫
  have csub : M.MemberSubset C₀ Space₀ := fun σ hs => ((hC₀ σ).mp hs).1
  have cv := v_subset_mem_l J rv sv csub
  obtain ⟨C,cv',ce⟩ := map.1.1.2.2 C₀ cv
  let nv : Nonempty {x // M.mem x V} := ⟨⟨ε₀,ε₀V⟩⟩
  let nw : Nonempty {x // M.mem x V'} := ⟨⟨ε,εV'⟩⟩
  let ρ : Env (rt_model_l V nv) 3 := triple (rt_model_l V nv) ⟨Space₀,sv⟩ ⟨C₀,cv⟩ ⟨ε₀,ε₀V⟩
  let τ : Env (rt_model_l V' nw) 3 := triple (rt_model_l V' nw) ⟨Space,sv'⟩ ⟨C,cv'⟩ ⟨ε,εV'⟩
  have stransfer := spred_source_l J z hw emb nv nw (kGoodSet_m (.bound 0) (.bound 1) (.bound 2))
    (by decide) ρ τ (Fin.cases se (Fin.cases ce (Fin.cases εe (fun i => Fin.elim0 i))))
  have good := (kGoodSet_iff z rv' lv' nw τ (.bound 0) (.bound 1) (.bound 2)).mp
    (stransfer.mp ((kGoodSet_iff z rv lv nv ρ (.bound 0) (.bound 1) (.bound 2)).mpr
      (fun σ ss => (hC₀ σ).trans ⟨And.right,fun h => ⟨ss,h⟩⟩)))
  have cU := (trace C₀).mpr ⟨csub,C,ce,(good a aSpace).mpr aSmall⟩
  have cW := (map.member_l J z hw src dst ce ue).mp cU
  have compW := derived_filter_image_complete_of_pointwise_fixed z hw rv lv rv' lv' src dst map
    se aSpace ue (high.1.mem high.2.1) νe νfix trace
  refine ⟨Y,Space,W,C,hY,hSpace,ultW,compW,wfW,cW,?_,ftransfer.mp fine⟩
  intro σ σC
  have σs := (map.subset_l z hw tv tw src dst ce se).mp csub σ σC
  obtain ⟨Q,hQ,nQ⟩ := (good σ σs).mp σC
  exact ⟨Q,hQ,fun ⟨g,gi⟩ => nQ ⟨g,(co_inj0_iff_l K).mpr gi⟩⟩


/-- Strengthening of the simultaneous 3.6 family. One threshold
above λ works for all actual requested completeness degrees ν<λ:
every sufficiently complete filter on an ordinal extends to an
actual fully well-founded ν-complete ultrafilter, and one wellordered
family witnesses all extensions for that degree. -/
theorem wellordered_high_full_extensions_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ ν, M.mem ν lam → ∀ δ ε, M.IsOrdinal δ → M.mem ω δ →
        M.IsOrdinal ε → M.mem b ε →
          ∃ L r τ, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧
            M.Equinumerous J L τ ∧
            (∀ U, M.mem U L → Maximal_d (ℳ := M) δ U ∧
              OrdComplete z ν U ∧ (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U)) ∧
            (∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
              ∃ U, M.mem U L ∧ M.MemberSubset F U) := by
  let K := ZF.modelsKP z
  obtain ⟨h,oh,lh,source⟩ := uniform_highSmallSourceBound z hw rb
  obtain ⟨Z,rZ⟩ := ZF.v_exists_l J z oh
  obtainₛ PZ,pZ := ⟪𝒫(Z)⟫
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber z J PZ
  obtainₛ H,hH := ⟪{κ,h}⟫
  obtain ⟨b,ob,lb,upper⟩ := ordinal_member_bound z rb.1 H
  have kb := upper κ ((hH κ).mpr (.inl rfl)) hκ.1
  refine ⟨b,ob,lb,fun ν νl δ ε od wδ oe bε => ?_⟩
  obtain ⟨θ,θh,high⟩ := source ν νl
  obtain ⟨A,rA⟩ := ZF.v_exists_l J z high.1
  obtainₛ PA,pA := ⟪𝒫(A)⟫
  have sub : M.MemberSubset A Z := ZF.v_mono_l J z rA rZ (oh.transitive θ θh)
  have papz : M.MemberSubset PA PZ := fun B BP => (pZ B).mpr (fun x xb => sub x ((pA B).mp BP x xb))
  have no : ¬ M.CardinalLessOrEqual J ε PA := by
    rintro ⟨f,fi⟩
    obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J (oe.transitive κ (oe.transitive b bε κ kb))
    obtain ⟨q,qi⟩ := ZF.exists_inclusionInjection z J papz
    obtain ⟨m,mi⟩ := ZF.exists_compositionInjection z J fi qi
    exact hκ.not_cardinalLessOrEqual K (ZF.exists_compositionInjection z J gi mi)
  obtain ⟨ξ,oξ,δξ,full⟩ := uniform_reduced_wellfounded_test_bound z od
  obtain ⟨Y,Space,W,C,hY,_,wult,compl,wf,cW,small,fine⟩ :=
    fine_complete_wellfounded_source_of_high_bound z hw high rA pA no oξ
  obtain ⟨L,r,τ,ord,oτ,eq,members,ext⟩ :=
    wellordered_extensions_of_fine_source_at z od oe hY wult compl (oξ.transitive δ δξ) wf cW small fine
  exact ⟨L,r,τ,ord,oτ,eq,fun U ul => by
    obtain ⟨u,uc,uw⟩ := members U ul
    exact ⟨u,uc,full U u.1.1 uw⟩,ext⟩

#print axioms fine_complete_wellfounded_source_of_high_bound
#print axioms wellordered_high_full_extensions_of_rankBerkeley
end Goldberg.Internal
