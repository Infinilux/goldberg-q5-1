import Goldberg.Q52ReducedPower
import Goldberg.Q52MeasureSelection

/-! Full countable-sample reduced powers above a rank Berkeley.
The carrier is the actual X=[δ]^ω, not an ordinal coding of X.
An elementary rank map fixing δ fixes the original filter extension
and a large set of actual samples, by Q52MeasureSelection. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section SampleWeakBad
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate RpSampleBad / rpSampleBad_m[𝒞] (ω lam δ γ) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ ω ∈ δ ∧ Formula.satisfies_isRegularCardinal_iff(δ) ∧
    Formula.satisfies_isOrdinal_iff(γ) ∧
    ∃ X S F G P r η q β, Presented(ω,δ,X,S,F) ∧ KetMaximal(X,G) ∧ F ⊆ G ∧
      KetReducedWf(X,γ,G) ∧ RpTwoChart(X,γ,G,P,r,η,q,β) ∧
      (lam ∈ β ∨ lam = β)⟫

set_predicate RpLeastSampleBad / rpLeastSampleBad_m[𝒞] (ω lam δ γ) in M using I :=
  ⟪RpSampleBad(ω,lam,δ,γ) ∧
    (∀ l ∈ lam, ¬ ∃ d g, RpSampleBad(ω,l,d,g)) ∧
    (∀ d ∈ δ, ¬ ∃ g, RpSampleBad(ω,lam,d,g)) ∧
      ∀ g ∈ γ, ¬ RpSampleBad(ω,lam,δ,g)⟫
end SampleWeakBad

include z in
private theorem sample_rp_least_bounded {p : M.Domain → Prop} {a : M.Domain}
    (oa : M.IsOrdinal a) (pa : p a)
    (sep : ∀ u, ∃ S, ∀ x, M.mem x S ↔ M.mem x u ∧ p x) :
    ∃ b, p b ∧ ∀ x, M.mem x b → ¬ p x := by
  obtainₛ u,hu := ⟪succₛ(a)⟫
  have ou := KP.successor_isOrdinal (ZF.modelsKP z) oa hu
  obtain ⟨S,hS⟩ := sep u
  obtain ⟨b,hb,min⟩ := ou.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨a,(hS a).mpr ⟨hu.predecessor_mem,pa⟩⟩
  obtain ⟨bu,pb⟩ := (hS b).mp hb
  refine ⟨b,pb,fun x xb px => ?_⟩
  rcases min x ((hS x).mpr ⟨ou.transitive b bu x xb,px⟩) with eq | bx
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ xb)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((ou.mem bu).transitive x xb b bx)

include z in
private theorem sample_rp_minima_equal {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e | ab | ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

include z in
private theorem sample_rp_pack_parameters (w : M.Domain) (xs : List M.Domain) :
    ∃ p, ∀ H, M.TransitiveSet H → M.mem p H → ∀ x ∈ xs, M.mem x H := by
  induction xs with
  | nil => exact ⟨w,fun _ _ _ _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtainₛ t,ht := ⟪{x,p}⟫
    refine ⟨t,fun H tr tH y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact tr t tH y ((ht y).mpr (.inl rfl))
    · exact hp H tr (tr t tH p ((ht p).mpr (.inr rfl))) y h


theorem rp_sample_least_bad_exists {ω : M.Domain} (h : ∃ l d g, RpSampleBad J ω l d g) :
    ∃ l d g, RpLeastSampleBad J ω l d g := by
  obtain ⟨l₀,d₀,g₀,h₀⟩ := h
  obtain ⟨l,⟨d₁,g₁,h₁⟩,ml⟩ := sample_rp_least_bounded z h₀.1.1
    (show ∃ d g, RpSampleBad J ω l₀ d g from ⟨d₀,g₀,h₀⟩) (fun u => by
      obtainₛ S,hS := ⟪l ∈ u | ∃ d g, RpSampleBad(ω,l,d,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨d,⟨g₂,h₂⟩,md⟩ := sample_rp_least_bounded z h₁.2.2.1.1.1
    (show ∃ g, RpSampleBad J ω l d₁ g from ⟨g₁,h₁⟩) (fun u => by
      obtainₛ S,hS := ⟪d ∈ u | ∃ g, RpSampleBad(ω,l,d,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨g,h,mg⟩ := sample_rp_least_bounded z h₂.2.2.2.1 h₂ (fun u => by
    obtainₛ S,hS := ⟪g ∈ u | RpSampleBad(ω,l,d,g)⟫ using J
    exact ⟨S,hS⟩)
  exact ⟨l,d,g,h,ml,md,mg⟩

theorem rp_sample_least_bad_unique {ω l d g L D G : M.Domain}
    (h : RpLeastSampleBad J ω l d g) (t : RpLeastSampleBad J ω L D G) :
    l = L ∧ d = D ∧ g = G := by
  obtain ⟨h,ml,md,mg⟩ := h
  obtain ⟨t,mL,mD,mG⟩ := t
  obtain rfl := sample_rp_minima_equal z h.1.1 t.1.1 ⟨d,g,h⟩ ⟨D,G,t⟩ ml mL
  obtain rfl := sample_rp_minima_equal z h.2.2.1.1.1 t.2.2.1.1.1 ⟨g,h⟩ ⟨G,t⟩ md mD
  exact ⟨rfl,rfl,sample_rp_minima_equal z h.2.2.2.1 t.2.2.2.1 h t mg mG⟩

noncomputable abbrev rpLeastSampleBadFormula : Formula 1 4 :=
  rpLeastSampleBad_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)

private theorem rpLeastSampleBad_closed : rpLeastSampleBadFormula.FreeClosed :=
  rpLeastSampleBad_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) rfl rfl rfl rfl

private theorem rpSampleTwoChart_closed : rpTwoChartFormula.FreeClosed :=
  rpTwoChart_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) rfl rfl rfl rfl rfl rfl rfl rfl

/-- No large weak ordinal chart can occur for a well-founded reduced
power of a proper ultrafilter extending the full sample basis.
Notice that δ is an ordinal, but X itself need not be wellorderable. -/
theorem rp_sample_no_large_weak_class {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ ∃ l d g, RpSampleBad J ω l d g := by
  intro bad
  obtain ⟨l,d,g,least⟩ := rp_sample_least_bad_exists z bad
  obtain ⟨rb,wd,reg,og,X,S,F,G,P,r,η,q,β,pres,ult,ext,wf,twoChart,large⟩ := least.1
  have p := (presented_iff J).mp pres
  have uf : Maximal_d (ℳ := M) X G := ult
  have redWf := (ketReducedWf_iff z).mp wf
  obtain ⟨R,T,ch,wc⟩ := twoChart
  have od := reg.1.1
  let ps : List M.Domain := [l,d,g,X,S,F,G,P,r,η,q,β]
  obtain ⟨p₀,hp₀⟩ := sample_rp_pack_parameters z ω ps
  let qb : Lr_formula := ⟨4,rpLeastSampleBadFormula,rpLeastSampleBad_closed⟩
  let qc : Lr_formula := ⟨8,rpTwoChartFormula,rpSampleTwoChart_closed⟩
  obtain ⟨α,V,rk,lim,pV,ref⟩ := ZF.lr_finite_l J z [qb,qc] p₀
  have tr := v_transitive_l J rk
  have loc := hp₀ V tr pV
  have lV : M.mem l V := loc l (by simp [ps])
  have dV : M.mem d V := loc d (by simp [ps])
  have gV : M.mem g V := loc g (by simp [ps])
  have PV : M.mem P V := loc P (by simp [ps])
  have rV : M.mem r V := loc r (by simp [ps])
  have ηV : M.mem η V := loc η (by simp [ps])
  have qV : M.mem q V := loc q (by simp [ps])
  have βV : M.mem β V := loc β (by simp [ps])
  have lα := ZF.v_ordinal_height_l z rk rb.1 lV
  obtain ⟨c,R₀,j,k,k',src,map,wk,kl,ke,moved,ok,fixed⟩ := rb.2.2 ω rb.2.1 α V lα rk
  obtain ⟨l',_,le⟩ := map.1.1.2.2 l lV
  obtain ⟨d',_,de⟩ := map.1.1.2.2 d dV
  obtain ⟨g',_,ge⟩ := map.1.1.2.2 g gV
  let env (ll dd gg : M.Domain) : Env M 4 :=
    ⟨Fin.cases ω (Fin.cases ll (Fin.cases dd (fun _ => gg))),fun _ => ω⟩
  have transfer := graph_reflected_transfer z hw tr src map rpLeastSampleBadFormula
    rpLeastSampleBad_closed (ref qb (by simp)) (env l d g) (env l' d' g')
    (Fin.cases (fixed ω wk) (Fin.cases le (Fin.cases de (fun _ => ge))))
  rw [rpLeastSampleBad_sat_l J z.1,rpLeastSampleBad_sat_l J z.1] at transfer
  obtain ⟨el,ed,eg⟩ := rp_sample_least_bad_unique z least (transfer.mp least)
  have df : Rd_entry_d d d j := ed.symm ▸ de
  have gf : Rd_entry_d g g j := eg.symm ▸ ge
  /- Here the carrier-specific theorem replaces the ordinal Ketonen
     argument. It preserves the actual ultrafilter, not a pushforward. -/
  obtain ⟨Xfix,Gfix,B,BG,points⟩ :=
    smap_fixes_sample_ultrafilter z hw wd reg rk lim src map df p uf.1 uf.2.1 ext
  obtain ⟨P',_,Pe⟩ := map.1.1.2.2 P PV
  obtain ⟨r',_,re⟩ := map.1.1.2.2 r rV
  obtain ⟨η',_,ηe⟩ := map.1.1.2.2 η ηV
  obtain ⟨q',_,qe⟩ := map.1.1.2.2 q qV
  obtain ⟨β',_,be⟩ := map.1.1.2.2 β βV
  let envC (SS rr ee qq bb : M.Domain) : Env M 8 :=
    ⟨Fin.cases X (Fin.cases g (Fin.cases G (Fin.cases SS (Fin.cases rr (Fin.cases ee
      (Fin.cases qq (fun _ => bb))))))),fun _ => X⟩
  have ctrans := graph_reflected_transfer z hw tr src map rpTwoChartFormula rpSampleTwoChart_closed
    (ref qc (by simp)) (envC P r η q β) (envC P' r' η' q' β')
    (Fin.cases Xfix (Fin.cases gf (Fin.cases Gfix (Fin.cases Pe (Fin.cases re (Fin.cases ηe
      (Fin.cases qe (fun _ => be))))))))
  rw [rpTwoChart_sat_l J z.1,rpTwoChart_sat_l J z.1] at ctrans
  obtain ⟨eP,er,eη,eq,eb⟩ := rp_two_chart_unique z redWf uf.1
    ⟨R,T,ch,wc⟩ (ctrans.mp ⟨R,T,ch,wc⟩)
  have βk := rp_weak_rank_below_crit z hw rk src map gV ch wc uf (eP.symm ▸ Pe)
    (eq.symm ▸ qe) (eb.symm ▸ be) BG points ok ke moved
  have βl := rb.1.transitive k kl β βk
  exact large.elim (fun lb => KP.mem_irrefl_d (ZF.modelsKP z) l (rb.1.transitive β βl l lb))
    (fun e => KP.mem_irrefl_d (ZF.modelsKP z) l ((z.1.eq_of_same_members l β e).symm ▸ βl))

theorem rp_sample_weak_class_bound
    {ω lam δ γ X S F G P R r η T q β : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ) (og : M.IsOrdinal γ)
    (pres : Presentation J ω δ X S F) (ult : Maximal_d (ℳ := M) X G)
    (ext : M.MemberSubset F G) (wf : ReducedWellFoundedOn z X γ G)
    (ch : RpReducedChart J X γ G P R r η) (wc : RpWeakChart J G P r T q β) :
    M.mem β lam := by
  have p := (presented_iff J).mpr pres
  have red := (ketReducedWf_iff z).mpr wf
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) wc.2.1 rb.1 with e | lt | gt
  · exact (rp_sample_no_large_weak_class z hw ⟨lam,δ,γ,rb,wd,reg,og,X,S,F,G,P,r,η,q,β,
      p,ult,ext,red,⟨R,T,ch,wc⟩,.inr (e ▸ fun _ => Iff.rfl)⟩).elim
  · exact lt
  · exact (rp_sample_no_large_weak_class z hw ⟨lam,δ,γ,rb,wd,reg,og,X,S,F,G,P,r,η,q,β,
      p,ult,ext,red,⟨R,T,ch,wc⟩,.inl gt⟩).elim

/-- Actual full-sample analogue of Adkisson--Ben Neria Theorem 2.
Only the reduced power at the particular ordinal range must be
well-founded. The full (possibly nonwellorderable) sample carrier and
its ultrafilter are retained. -/
theorem rp_sample_reduced_power_bound
    {ω lam δ γ X S F G : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (ig : M.IsInfiniteCardinal J ω γ) (lg : M.mem lam γ)
    (pres : Presentation J ω δ X S F) (ult : Maximal_d (ℳ := M) X G)
    (ext : M.MemberSubset F G) (wf : ReducedWellFoundedOn z X γ G) :
    ∃ P R r η H f, RpReducedChart J X γ G P R r η ∧
      M.IsFunctionSpace J H γ γ ∧ M.IsSetFunctionFromTo J f H η ∧
      M.IsSetSurjectiveOnto J f H η := by
  let kp := ZF.modelsKP z
  have og := ig.1.1
  obtain ⟨P,R,r,η,ch⟩ := rp_reduced_chart_exists z wf
  obtain ⟨T,q,β,wc⟩ := rp_weak_chart_exists z ch ult.1
  have bLam := rp_sample_weak_class_bound z hw rb wd reg og pres ult ext wf ch wc
  have bγ := og.transitive lam lg β bLam
  have eγ := og.transitive lam lg ω rb.2.1
  obtain ⟨H,Q,h,space,prod,hf,onto⟩ := rp_weak_chart_surjection z ch wc og eγ ult
  obtainₛ (point) constMap,cf,read := ⟪x ∈ X ↦ a ∈ γ | a = ω⟫ using J
  have cP := (ch.1 constMap).mpr (fn0_of_function_l kp cf)
  obtain ⟨v,vη,cv⟩ := (fn0_function_l kp ch.2.2.2.1).2.2 constMap cP
  obtain ⟨Hf,funf,ontof⟩ := rp_absorb_weak_index z hw ig (og.transitive β bγ) eγ
    space prod hf onto v vη
  exact ⟨P,R,r,η,H,Hf,ch,space,funf,ontof⟩

/-- The full original sample atom of Q5.1 satisfies the hypothesis of
the reduced-power bound by its actual small-parameter ASC proof of
well-foundedness. There is no assumption that the full carrier admits
an ordinal wellordering or has been pushed forward to an ordinal. -/
theorem rp_actual_sample_atom_bound
    {ω lam θ Vθ Pθ κ δ γ X S F A G : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (wθ : M.mem ω θ) (asc : AlmostSupercompactLimit z ω θ)
    (rθ : V_d J θ Vθ) (pθ : M.IsPowerSetOf Pθ Vθ)
    (hart : M.IsHartogsNumber J κ Pθ) (κδ : M.mem κ δ)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (ig : M.IsInfiniteCardinal J ω γ) (lg : M.mem lam γ)
    (pres : Presentation J ω δ X S F)
    (ult : Maximal_d (ℳ := M) X G) (aG : M.mem A G)
    (generated : ∀ B, M.mem B G ↔ M.MemberSubset B X ∧
      ∃ U, M.mem U F ∧ ∀ x, M.mem x U → M.mem x A → M.mem x B) :
    ∃ P R r η H h, RpReducedChart J X γ G P R r η ∧
      M.IsFunctionSpace J H γ γ ∧ M.IsSetFunctionFromTo J h H η ∧
      M.IsSetSurjectiveOnto J h H η := by
  have ext : M.MemberSubset F G := fun B BF => (generated B).mpr
    ⟨pres.filter.1 B BF,B,BF,fun _ h _ => h⟩
  have wf := sample_atom_full_wellfounded_of_asc z hw wθ asc rθ pθ hart κδ wd reg pres ult aG generated ig.1.1
  exact rp_sample_reduced_power_bound z hw rb wd reg ig lg pres ult ext wf

/-- Changing a function on one point excluded by a large set preserves
its ordinary reduced rank. The new graph is actual and is not selected
from any family of equivalence classes. -/
theorem rp_rank_class_overwrite
    {D γ W P R r η x b f a C : M.Domain}
    (chart : RpReducedChart J D γ W P R r η)
    (ult : Maximal_d (ℳ := M) D W)
    (fa : M.PairMember J f a r) (xD : M.mem x D) (bγ : M.mem b γ)
    (CW : M.mem C W) (notC : ¬ M.mem x C) :
    ∃ g, M.PairMember J g a r ∧ M.PairMember J x b g := by
  let kp := ZF.modelsKP z
  have fr := fn0_function_l kp chart.2.2.2.1
  have ff := fn0_function_l kp ((chart.1 f).mp (fr.input_mem_of_pairMember fa))
  obtainₛ g,gf,read := ⟪y ∈ D ↦ v ∈ γ |
    (y = x ∧ v = b) ∨ (y ≠ x ∧ rd_entry0_sat_l(y,v,f))⟫ using J
  case total =>
    intro y yD
    by_cases e : y = x
    · exact ⟨b,.inl ⟨e,rfl⟩⟩
    · obtain ⟨v,_,yv⟩ := ff.2.2 y yD
      exact ⟨v,.inr ⟨e,yv⟩⟩
  case unique =>
    intro y _ v w hv hw
    rcases hv with ⟨yx,rfl⟩ | ⟨yx,yv⟩
    · rcases hw with ⟨_,rfl⟩ | ⟨ny,_⟩
      · rfl
      · exact (ny yx).elim
    · rcases hw with ⟨e,rfl⟩ | ⟨_,yw⟩
      · exact (yx e).elim
      · exact ff.1.2 y v w yv yw
  case bound =>
    intro y v _ h
    exact h.elim (fun h => h.2.symm ▸ bγ) (fun h => ff.output_mem_of_pairMember h.2)
  have gP := (chart.1 g).mpr (fn0_of_function_l kp gf)
  obtain ⟨d,_,gd⟩ := fr.2.2 g gP
  have same : EqualMod (M := M) W f g := by
    refine ⟨C,CW,fun y yC => ?_⟩
    have yD := ult.1.1 C CW y yC
    obtain ⟨v,_,yv⟩ := ff.2.2 y yD
    exact ⟨v,yv,(read y v).mpr ⟨yD,.inr ⟨fun e => notC (e ▸ yC),yv⟩⟩⟩
  have eq := rp_chart_rank_equal_of_equalMod z chart ult fa gd same
  exact ⟨g,eq.symm ▸ gd,(read x b).mpr ⟨xD,.inl ⟨rfl,rfl⟩⟩⟩

/-- Even a single ordinary reduced ordinal class of a full sample
ultrafilter has *every* pointwise value at each actual sample.
Consequently a bound on the number of quotient classes cannot by
itself supply the thin pointwise fibres needed for uniformization. -/
theorem rp_sample_raw_class_pointwise_full
    {ω δ γ X S F G P R r η x a b : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal J δ)
    (pres : Presentation J ω δ X S F) (ult : Maximal_d (ℳ := M) X G)
    (ext : M.MemberSubset F G)
    (chart : RpReducedChart J X γ G P R r η)
    (xX : M.mem x X) (aη : M.mem a η) (bγ : M.mem b γ) :
    ∃ g, M.PairMember J g a r ∧ M.PairMember J x b g := by
  obtain ⟨f,_,fa⟩ := chart.2.2.2.2.1 a aη
  obtain ⟨m,mf,un,_⟩ := sample_min_unbounded_source z hw reg pres ult ext
  obtain ⟨v,vδ,xv⟩ := mf.2.2 x xX
  obtain ⟨C,CG,read⟩ := un v vδ
  have no : ¬ M.mem x C := by
    intro xC
    obtain ⟨w,xw,vw⟩ := read x xC
    exact KP.mem_irrefl_d (ZF.modelsKP z) v ((mf.1.2 x w v xw xv) ▸ vw)
  exact rp_rank_class_overwrite z chart ult fa xX bγ CG no

/-- The actual sparse-family obstruction extends to the full sample
carrier too. The hypothesis is a real κ-sparse family of members of G,
not the mere existence of cofinal γ-sequences at seed values. -/
theorem rp_sample_no_long_sparse_family {ω lam δ κ ρ X S F W h : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (pres : Presentation J ω δ X S F) (ext : M.MemberSubset F W)
    (ik : M.IsInfiniteCardinal J ω κ) (lk : M.mem lam κ)
    (oρ : M.IsOrdinal ρ) (kρ : M.mem κ ρ)
    (ult : Maximal_d (ℳ := M) X W)
    (wf : ReducedWellFoundedOn z X κ W)
    (hf : M.IsSetFunctionFromTo J h ρ W)
    (sparse : ∀ x B, M.mem x X → M.MemberSubset B ρ →
      (∀ i, M.mem i B → ∃ A, M.mem A W ∧ M.PairMember J i A h ∧ M.mem x A) →
      ¬ M.CardinalLessOrEqual J κ B) :
    ∃ F g, M.IsFunctionSpace J F κ κ ∧ M.IsSetFunctionFromTo J g F ρ ∧
      M.IsSetSurjectiveOnto J g F ρ := by
  obtain ⟨S,R,r,η,F,g,ch,space,gf,onto⟩ := rp_sample_reduced_power_bound z hw rb wd reg ik lk pres ult ext wf
  obtain ⟨G,Gi,_⟩ := rp_sparse_family_long_sequence z ik.1.1 oρ ult hf ch sparse
  obtainₛ H,Hf,Hread := ⟪a ∈ η ↦ i ∈ ρ |
    rd_entry0_sat_l(i,a,G) ∨ (i = κ ∧ ∀ j, ¬ rd_entry0_sat_l(j,a,G))⟫ using J
  case total =>
    intro a aη
    by_cases h : ∃ i, Rd_entry_d i a G
    · obtain ⟨i,ia⟩ := h; exact ⟨i,.inl ia⟩
    · exact ⟨κ,.inr ⟨rfl,fun i ia => h ⟨i,ia⟩⟩⟩
  case unique =>
    intro a _ i j hi hj
    rcases hi with hi | ⟨rfl,no⟩
    · rcases hj with hj | ⟨rfl,no⟩
      · exact Gi.2 i j a hi hj
      · exact (no i hi).elim
    · rcases hj with hj | ⟨rfl,_⟩
      · exact (no j hj).elim
      · rfl
  case bound =>
    intro a i _ hi
    exact hi.elim Gi.1.input_mem_of_pairMember (fun h => h.1.symm ▸ kρ)
  have Honto : M.IsSetSurjectiveOnto J H η ρ := by
    intro i iρ
    obtain ⟨a,aη,ia⟩ := Gi.1.2.2 i iρ
    exact ⟨a,aη,(Hread a i).mpr ⟨aη,.inl ia⟩⟩
  obtain ⟨k,kf,read⟩ := ZF.exists_compositionFunction z J gf Hf
  exact ⟨F,k,space,kf,fun i iρ => by
    obtain ⟨a,aη,ai⟩ := Honto i iρ
    obtain ⟨x,xF,xa⟩ := onto a aη
    exact ⟨x,xF,(read x i).mpr ⟨xF,a,xa,ai⟩⟩⟩

#print axioms rp_sample_least_bad_exists
#print axioms rp_sample_least_bad_unique
#print axioms rp_sample_no_large_weak_class
#print axioms rp_sample_weak_class_bound
#print axioms rp_sample_reduced_power_bound
#print axioms rp_actual_sample_atom_bound
#print axioms rp_rank_class_overwrite
#print axioms rp_sample_raw_class_pointwise_full
#print axioms rp_sample_no_long_sparse_family
end Goldberg.Internal
