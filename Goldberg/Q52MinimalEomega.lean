import Goldberg.Q52UnifiedRegressive
import Goldberg.Q52CanonicalStratumPush
import Goldberg.Q52SparseClubCompleteness
import Goldberg.Q52MeasureSelection
import Goldberg.Q52ClubRoundingRank

/-! A Ketonen-minimal fully complete ordinary E_omega atom at a high
singular ASC successor either is normal, or normalizes strictly below
it to a measure concentrated on a bounded low cofinality stratum.
Lifting well-founded high E_omega atoms back along the latter stratum
uses actual canonical row filters and the small fixed-stratum cover,
not a choice of cofinal ladders. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate PrincipalOrdinalFilter / principalOrdinalFilter_m (δ b U) in M :=
  ⟪∀ A, A ∈ U ↔ A ⊆ δ ∧ b ∈ A⟫

include z in
theorem principal_ordinal_filter_exists {δ b : M.Domain} (bd : M.mem b δ) :
    ∃ U, PrincipalOrdinalFilter (M := M) δ b U ∧ KetWfFilter (M := M) δ U := by
  let kp := ZF.modelsKP z
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtainₛ T,tr := ⟪A ∈ P | b ∈ A⟫
  have p : PrincipalOrdinalFilter (M := M) δ b T := fun A =>
    (tr A).trans ⟨fun h => ⟨(pow A).mp h.1,h.2⟩,fun h => ⟨(pow A).mpr h.1,h.2⟩⟩
  refine ⟨T,p,⟨fun A AT => ((p A).mp AT).1,
    (p δ).mpr ⟨fun _ h => h,bd⟩,?_,?_⟩,
    fun A AT => ⟨b,((p A).mp AT).2⟩,?_⟩
  · intro A B AT ab bδ
    exact (p B).mpr ⟨bδ,ab b ((p A).mp AT).2⟩
  · intro A B AT BT
    obtainₛ C,cr := ⟪x ∈ A | x ∈ B⟫
    exact ⟨C,(p C).mpr ⟨fun x xc => ((p A).mp AT).1 x ((cr x).mp xc).1,
      (cr b).mpr ⟨((p A).mp AT).2,((p B).mp BT).2⟩⟩,
      fun x xc => ((cr x).mp xc).1,fun x xc => ((cr x).mp xc).2⟩
  · intro ξ oξ
    apply (ketReducedWf_iff z).mpr
    intro S sf ne
    obtainₛ V,vr := ⟪v ∈ ξ | ∃ f ∈ S, rd_entry0_sat_l(b,v,f)⟫ using J
    obtain ⟨f,fS⟩ := ne
    obtain ⟨y,yξ,by'⟩ := (sf f fS).2.2 b bd
    obtain ⟨v,vV,least⟩ := oξ.least_eq_l z.1 (fun v vV => ((vr v).mp vV).1)
      ⟨y,(vr y).mpr ⟨yξ,f,fS,by'⟩⟩
    obtain ⟨vξ,g,gS,bv⟩ := (vr v).mp vV
    refine ⟨g,gS,fun h hS below => ?_⟩
    obtain ⟨A,AT,at'⟩ := below
    obtain ⟨w,t,bw,bt,wt⟩ := at' b ((p A).mp AT).2
    have wv : M.mem w v := (sf g gS).1.2 b t v bt bv ▸ wt
    have wV := (vr w).mpr ⟨(sf h hS).output_mem_of_pairMember bw,h,hS,bw⟩
    rcases least w wV with eq | vw
    · exact KP.mem_irrefl_d kp v (eq ▸ wv)
    · exact KP.mem_irrefl_d kp v ((oξ.mem vξ).transitive w wv v vw)

/-- The ordinary push by a genuinely regressive source map is strictly
Ketonen-below the source. Principal row filters are actual internal
sets, and their full reduced well-foundedness is proved above. -/
theorem regressive_push_strict_ketonen {δ K U W f A : M.Domain}
    (om : M.IsOrdinal δ) (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V)
    (ul : Maximal_d (ℳ := M) δ U)
    (ff : M.IsSetFunctionFromTo J f δ δ) (push : Fi_push_d J δ f U W)
    (AU : M.mem A U) (rf : ∀ a y, M.mem a A → M.PairMember J a y f → M.mem y a) :
    KetLt (M := M) K W U := by
  let kp := ZF.modelsKP z
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ V ∈ K | ∃ b ∈ δ, rd_entry0_sat_l(a,b,f) ∧ PrincipalOrdinalFilter(δ,b,V)⟫ using J
  case total =>
    intro a aA
    obtain ⟨b,bd,ab⟩ := ff.2.2 a (ul.1.1 A AU a aA)
    obtain ⟨V,pv,wv⟩ := principal_ordinal_filter_exists z bd
    exact ⟨V,b,bd,ab,pv⟩
  case unique =>
    intro a _ V W hV hW
    obtain ⟨b,_,ab,pv⟩ := hV
    obtain ⟨c,_,ac,pw⟩ := hW
    obtain rfl := ff.1.2 a b c ab ac
    exact z.1.eq_of_same_members V W (fun B => (pv B).trans (pw B).symm)
  case bound =>
    intro a V _ hV
    obtain ⟨b,bd,_,pv⟩ := hV
    obtain ⟨T,pt,wt⟩ := principal_ordinal_filter_exists z bd
    have eq := z.1.eq_of_same_members V T (fun B => (pv B).trans (pt B).symm)
    exact eq.symm ▸ (allK T).mpr wt
  refine ⟨A,h,AU,fn0_of_function_l kp hf,?_,?_⟩
  · intro a aA V _ av
    obtain ⟨b,_,ab,pv⟩ := ((hr a V).mp av).2
    exact (pv a).mpr ⟨om.transitive a (ul.1.1 A AU a aA),rf a b aA ab⟩
  · intro B BW
    obtain ⟨bm,L,LU,lr⟩ := (push B).mp BW
    obtain ⟨C,CU,cL,cA⟩ := ul.1.2.2.2 L A LU AU
    refine ⟨C,CU,fun a aC => ?_⟩
    obtain ⟨V,_,av⟩ := hf.2.2 a (cA a aC)
    obtain ⟨b,_,ab,pv⟩ := ((hr a V).mp av).2
    obtain ⟨c,cB,ac⟩ := (lr a).mp (cL a aC)
    exact ⟨V,av,(pv B).mpr ⟨bm,ff.1.2 a c b ac ab ▸ cB⟩⟩


/-- Normalization of a nonnormal fully complete ordinary E_omega ultra
keeps the normal image a strict Ketonen predecessor. -/
theorem nonnormal_fully_complete_strict_normal_predecessor
    {ω μ U E K : M.Domain} (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal J μ)
    (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V)
    (UK : M.mem U K) (ul : Maximal_d (ℳ := M) μ U)
    (comp : OrdComplete z μ U)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a)
    (EU : M.mem E U)
    (bad : ¬ OrdNormal z μ U) :
    ∃ W, M.mem W K ∧ Maximal_d (ℳ := M) μ W ∧ OrdComplete z μ W ∧
      OrdNormal z μ W ∧ (∀ C, Oc_club_d μ C → M.mem C W) ∧ KetLt (M := M) K W U := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  obtain ⟨f,tf⟩ := nonnormal_total_unbounded_regressive z hw wm reg ul comp bad
  have ff := fn0_function_l kp tf.1
  obtainₛ I,ifn,ir := ⟪a ∈ μ ↦ b ∈ μ | a = b⟫
  have fbelow : BelowMod (M := M) U f I := ⟨E,EU,fun a aE => by
    have am := ((Edef a).mp aE).1
    obtain ⟨b,bm,ab⟩ := ff.2.2 a am
    obtain ⟨t,tt⟩ := (show M.IsLimitOrdinal a from ((Edef a).mp aE).2.hasCofinalSequence.choose_spec.isLimitOrdinal).2.1
    refine ⟨b,a,ab,(ir a a).mpr ⟨am,rfl⟩,tf.2.1 a am b bm ab ⟨t,tt,tt⟩⟩⟩
  have fu : UnboundedMod (M := M) μ U f := fun b bm => by
    obtain ⟨A,AU,read⟩ := tf.2.2 b bm
    exact ⟨A,AU,fun a aa => by obtain ⟨y,_,ay,by'⟩ := read a aa; exact ⟨y,ay,by'⟩⟩
  obtain ⟨P,pow⟩ := ZF.exists_functionSpace z J μ μ
  obtainₛ S,sr := ⟪g ∈ P | UnboundedMod(μ,U,g) ∧ BelowMod(U,g,I)⟫ using J
  have wf := (ketReducedWf_iff z).mp (((allK U).mp UK).2.2 μ om)
  obtain ⟨h,hS,min⟩ := wf S (fun g gS => (pow g).mp ((sr g).mp gS).1)
    ⟨f,(sr f).mpr ⟨(pow f).mpr ff,fu,fbelow⟩⟩
  have hf := (pow h).mp ((sr h).mp hS).1
  obtain ⟨hu,hbelow⟩ := ((sr h).mp hS).2
  have hstrong : ∀ g, M.IsSetFunctionFromTo J g μ μ → BelowMod (M := M) U g h → LargeConstant (M := M) U g := by
    intro g gf gh
    have notunbd : ¬ UnboundedMod (M := M) μ U g := by
      intro gu
      have gh' := gh
      obtain ⟨A,AU,at'⟩ := gh'
      obtain ⟨B,BU,bt⟩ := hbelow
      obtain ⟨C,CU,cA,cB⟩ := ul.1.2.2.2 A B AU BU
      have gi : BelowMod (M := M) U g I := by
        refine ⟨C,CU,fun a ac => ?_⟩
        obtain ⟨v,w,av,aw,vw⟩ := at' a (cA a ac)
        obtain ⟨w',y,aw',ay,wy⟩ := bt a (cB a ac)
        have ve := hf.1.2 a w w' aw aw'
        exact ⟨v,y,av,ay,(om.mem (ifn.output_mem_of_pairMember ay)).transitive w (ve.symm ▸ wy) v vw⟩
      exact min g ((sr g).mpr ⟨(pow g).mpr gf,gu,gi⟩) gh
    obtain ⟨A,b,AU,bμ,bd⟩ := source_not_unboundedMod_bounded z reg ul gf notunbd
    obtain ⟨v,B,_,BU,br⟩ := source_bounded_mod_constant z ul comp gf bμ AU bd
    exact ⟨B,BU,v,br⟩
  obtain ⟨W,push,wult,normal,clubs⟩ := normal_measure_from_full_source_seed z reg ul hf hu hstrong
  have wcomp := push_ordinal_complete z hf push ul.1 comp
  have wwf : KetWfFilter (M := M) μ W := ⟨wult.1,wult.2.1,fun ξ oξ =>
    (ketReducedWf_iff z).mpr (push_reduced_wellfounded z hf push
      ((ketReducedWf_iff z).mp (((allK U).mp UK).2.2 ξ oξ)))⟩
  obtain ⟨A,AU,ab⟩ := hbelow
  have down a y (aa : M.mem a A) (ay : M.PairMember J a y h) : M.mem y a := by
    obtain ⟨v,w,av,aw,vw⟩ := ab a aa
    exact hf.1.2 a v y av ay ▸ ((ir a w).mp aw).2.symm ▸ vw
  exact ⟨W,(allK W).mpr wwf,wult,wcomp,normal,clubs,
    regressive_push_strict_ketonen z om allK ul hf push AU down⟩


/-- Any ordinary club ultrafilter concentrating on E_omega is captured
by the small fixed-stratum decomposition as soon as its completeness
exceeds the length of that decomposition. The capture upgrades it to
an actual atom; full completeness then follows from the successor's
existing atom theorem, not from the completeness of the local rows. -/
theorem short_complete_Eomega_ultra_is_atom
    {ω μ q v W E : M.Domain}
    (cover : StratumCoverColor J ω μ v) (vq : M.mem v q)
    (wu : Maximal_d (ℳ := M) μ W) (complete : OrdComplete z q W)
    (clubs : ∀ C, Oc_club_d μ C → M.mem C W)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a)
    (EW : M.mem E W) :
    ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A W := by
  obtain ⟨C,f,P,cc,pow,ff,cv,rows⟩ := stratum_cover_color_rows z cover
  obtain ⟨B,BW,bE,bC⟩ := wu.1.2.2.2 E C EW (clubs C cc)
  obtain ⟨i,A,iv,ia,AW⟩ := complete_ultra_selects_actual_cover z wu complete vq pow ff BW
    (fun a aB => cv a (bC a aB) ((Edef a).mp (bE a aB)).2)
  have atom := (rows i A iv ia).resolve_right (fun empty => by
    obtain ⟨a,aA⟩ := wu.2.1 A AW
    exact empty a aA)
  exact ⟨A,⟨atom.1,fun a aA => (atom.2.1 a aA).hasCofinalSequence.choose_spec.isLimitOrdinal,
    atom.2.2⟩,ordinary_club_extension_equals_atom wu.1 wu.2.1 clubs AW atom.2.2⟩

/-- Canonical local ladder push converts a high cofinality stratum into
E_omega using one actual high E_omega club atom. The completeness
retained by the limit is only q, not the full μ. -/
theorem canonical_high_stratum_to_Eomega_predecessor
    {ω μ γ q K W X D T E : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (wg : M.mem ω γ)
    (reg : M.IsRegularCardinal J μ) (rg : M.IsRegularCardinal J γ)
    (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) (WK : M.mem W K)
    (wu : Maximal_d (ℳ := M) μ W) (wc : OrdComplete z μ W)
    (wclub : ∀ C, Oc_club_d μ C → M.mem C W)
    (XW : M.mem X W) (Xcf : ∀ a, M.mem a X → M.IsCofinality J γ a)
    (du : Maximal_d (ℳ := M) γ D) (dc : OrdComplete z q D)
    (dwf : KetWfFilter (M := M) γ D)
    (dclub : ∀ C, Oc_club_d γ C → M.mem C D)
    (qm : M.MemberSubset q μ)
    (TD : M.mem T D) (Tcf : ∀ a, M.mem a T → M.IsCofinality J ω a)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a) :
    ∃ V, M.mem V K ∧ Maximal_d (ℳ := M) μ V ∧ OrdComplete z q V ∧
      (∀ C, Oc_club_d μ C → M.mem C V) ∧ M.mem E V ∧ KetLt (M := M) K V W := by
  obtain ⟨K',h,V,k',hh,row,lim,vwf,lt⟩ := canonical_stratum_ketonen_predecessor z hw wg rg
    reg.1.1 (wu.1.1 X XW) Xcf du dclub dwf ((allK W).mp WK) XW
  have eq : K' = K := z.1.eq_of_same_members K' K (fun T => (k' T).trans (allK T).symm)
  subst K'
  have vu := canonical_limit_maximal z wu XW hh (fun a V av => (row a V av).2.1) lim vwf
  have rows a V (av : M.PairMember J a V h) := (row a V av).1
  have vc := stratum_limit_complete z wu.1 XW
    (fun i f iq iff' => wc i f (qm i iq) iff') hh (fun a V av => by
      obtain ⟨⟨f,fc,_,pv⟩,uv,_⟩ := row a V av
      have am := wu.1.1 X XW a (hh.input_mem_of_pairMember av)
      exact ⟨uv.1,push_ordinal_complete z (fc.isSetFunctionFromTo.mono_target_l J (reg.1.1.transitive a am))
        pv du.1 dc⟩) lim
  have vclub := canonical_limit_contains_clubs z hw wg rg wm reg du dclub wu.1 wclub XW Xcf hh rows lim
  obtain ⟨Y,yV,ycf⟩ := stratum_limit_transfers_fixed_cofinality z reg.1.1 du.1 wu.1 XW hh rows TD Tcf lim
  have eV := vu.1.2.2.1 Y E yV (fun y yy => (Edef y).mpr ⟨vu.1.1 Y yV y yy,ycf y yy⟩)
    (fun y ye => ((Edef y).mp ye).1)
  exact ⟨V,(allK V).mpr vwf,vu,vc,vclub,eV,lt⟩


/-- Uniform low-cofinality reduction for Ketonen-minimal E_omega atom
normalization at every sufficiently high singular ASC successor.
A fixed high threshold q suffices for descending back to E_omega from
all γ≥q. The conclusion deliberately leaves γ<q as a genuine case;
it neither asserts normality of the minimal atom nor Mahloness. -/
theorem eventual_minimal_Eomega_normal_or_low_stratum
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ q, M.IsOrdinal q ∧ M.mem lam q ∧
      ∀ η μ, M.mem q η → M.IsSingularCardinal J η →
      AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
      M.IsRegularCardinal J μ ∧ ∃ L K E U,
        (∀ V, M.mem V L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A V) ∧
        (∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) ∧
        (∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a) ∧
        M.mem U L ∧ M.mem E U ∧
        (∀ V, M.mem V L → M.mem E V → ¬ KetLt (M := M) K V U) ∧
        (OrdNormal z μ U ∨
          ∀ C, Oc_club_d μ C → (∀ a, M.mem a C → ¬ M.IsRegularCardinal J a) →
          ∃ W γ X, M.mem W K ∧ Maximal_d (ℳ := M) μ W ∧ OrdComplete z μ W ∧
            OrdNormal z μ W ∧ (∀ C, Oc_club_d μ C → M.mem C W) ∧
            KetLt (M := M) K W U ∧ M.IsRegularCardinal J γ ∧ M.mem γ q ∧
            γ ≠ ω ∧ M.mem X W ∧ ∀ a, M.mem a X → M.IsCofinality J γ a) := by
  obtain ⟨d,od,ld,atoms⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtain ⟨c,oc,_,part⟩ := eventual_singular_asc_successor_atom_partition z hw rb
  obtain ⟨f,of,_,full⟩ := stratum_high_wellfounded_threshold z hw rb
  obtain ⟨s,os,_,cover⟩ := stratum_cover_color_below_rankBerkeley z hw rb
  obtainₛ P,p := ⟪{d,c}⟫
  obtain ⟨b,ob,fb,up⟩ := ordinal_member_bound z of P
  have db := up d ((p d).mpr (.inl rfl)) od
  have cb := up c ((p c).mpr (.inr rfl)) oc
  obtainₛ T,t := ⟪{s,s}⟫
  obtain ⟨k,ok,bk,up'⟩ := ordinal_member_bound z ob T
  have sk := up' s ((t s).mpr (.inl rfl)) os
  obtain ⟨q,kq,oq,aq⟩ := asc_unbounded_of_ordinary z hw rb ok
  have bq := oq.transitive k kq b bk
  have dq := oq.transitive b bq d db
  have cq := oq.transitive b bq c cb
  have fq := oq.transitive b bq f fb
  have sq := oq.transitive k kq s sk
  have lq := oq.transitive d dq lam ld
  have wq := oq.transitive lam lq ω rb.2.1
  have wr : M.IsRegularCardinal J ω := by
    let lw := hw.isLimitOrdinal (ZF.modelsKP z)
    exact (ZF.cf_omega_countable_l J z hw).mpr
      ⟨ω,⟨lw,fun _ h => h,fun n => ⟨fun nω => lw.2.2 n nω,
        fun ⟨i,iw,ni⟩ => lw.1.transitive i iw n ni⟩⟩,
        ZF.exists_inclusionInjection z J (show M.MemberSubset ω ω from fun _ h => h)⟩
  refine ⟨q,oq,lq,fun η μ qη sing asc succ => ?_⟩
  have oe := sing.1.1
  have qμ := succ.1.1.transitive η succ.2.1 q qη
  obtain ⟨reg,L,_,P',_,_,_,_,spec,_,all,_,_,_,_,_,_,_,_⟩ := part η μ
    (oe.transitive q qη c cq) sing asc succ
  have om := reg.1.1
  have wμ := om.transitive q qμ ω wq
  have getWf (V : M.Domain) (vL : M.mem V L) : KetWfFilter (M := M) μ V :=
    full μ μ V om wμ om (om.transitive q qμ f fq) (all V vL).1 (all V vL).2.1
  obtainₛ E,er := ⟪a ∈ μ | isCof(ω,a)⟫ using J
  have est : Oc_stationary_d μ E := ⟨fun a ae => ((er a).mp ae).1,fun C cc => by
    obtain ⟨a,ac,cf⟩ := club_meets_prescribed_cofinality_zf z reg wr wμ cc
    exact ⟨a,(er a).mpr ⟨cc.1.1 a ac,cf⟩,ac⟩⟩
  obtain ⟨A,aE,ast,atm⟩ := atoms μ reg (om.transitive q qμ d dq) E est
  obtain ⟨U₀,sl⟩ := oc_slice_exists_l z μ A
  have uL := (spec U₀).mpr ⟨A,⟨ast,fun a aa => ((er a).mp (aE a aa)).2.hasCofinalSequence.choose_spec.isLimitOrdinal,atm⟩,sl⟩
  have eU := (sl E).mpr ⟨est.1,μ,oc_self_club_l reg.isLimitOrdinal,fun a aa _ => aE a aa⟩
  obtain ⟨K,kr⟩ := ketonen_filter_space z μ
  obtainₛ B,br := ⟪V ∈ L | E ∈ V⟫
  obtain ⟨U,UB,min⟩ := ketonen_minimal_in_set z om kr
    (fun V vB => (kr V).mpr (getWf V ((br V).mp vB).1)) ⟨U₀,(br U₀).mpr ⟨uL,eU⟩⟩
  obtain ⟨UL,EU⟩ := (br U).mp UB
  obtain ⟨uu,uc,uclub⟩ := all U UL
  have UK := (kr U).mpr (getWf U UL)
  have minimal V (vL : M.mem V L) (eV : M.mem E V) := min V ((br V).mpr ⟨vL,eV⟩)
  refine ⟨reg,L,K,E,U,spec,kr,er,UL,EU,minimal,?_⟩
  by_cases normal : OrdNormal z μ U
  · exact .inl normal
  right
  obtain ⟨W,WK,wu,wc,norm,wclub,lt⟩ := nonnormal_fully_complete_strict_normal_predecessor z hw wμ reg kr UK uu uc er EU normal
  intro C cc bad
  obtain ⟨γ,X,gμ,XW,_,ax⟩ := constant_cofinality_on_bad_club z hw wμ reg norm wclub cc bad
  have Xcf a (ha : M.mem a X) := (ax a ha).2
  obtain ⟨a,aa⟩ := wu.2.1 X XW
  have rg := (Xcf a aa).isRegularCardinal z J
  obtain ⟨v,⟨vl,vcov⟩,_⟩ := cover μ reg (om.transitive q qμ s sq) ω wr wμ
  have vq := oq.transitive lam lq v vl
  have vμ := om.transitive q qμ v vq
  have neq : γ ≠ ω := by
    intro eq
    have eW : M.mem E W := wu.1.2.2.1 X E XW (fun a ax' => (er a).mpr
      ⟨wu.1.1 X XW a ax',eq ▸ Xcf a ax'⟩) est.1
    obtain ⟨A,atom,sl'⟩ := short_complete_Eomega_ultra_is_atom z vcov vμ wu wc wclub er eW
    exact minimal W ((spec W).mpr ⟨A,atom,sl'⟩) eW lt
  have gq : M.mem γ q := by
    apply Classical.byContradiction
    intro ng
    have qg : M.MemberSubset q γ := by
      rcases om.compare_eq_l z.1 qμ gμ with eq | lt' | gt
      · exact eq ▸ fun _ h => h
      · exact rg.1.1.transitive q lt'
      · exact (ng gt).elim
    have wg := qg ω wq
    obtainₛ S,sr := ⟪a ∈ γ | isCof(ω,a)⟫ using J
    have st : Oc_stationary_d γ S := ⟨fun a aS => ((sr a).mp aS).1,fun C cc => by
      obtain ⟨a,ac,cf⟩ := club_meets_prescribed_cofinality_zf z rg wr wg cc
      exact ⟨a,(sr a).mpr ⟨cc.1.1 a ac,cf⟩,ac⟩⟩
    obtain ⟨A,aS,ast,atm⟩ := atoms γ rg (qg d dq) S st
    obtain ⟨D,sl⟩ := oc_slice_exists_l z γ A
    have du := stationary_atom_slice_maximal z hw wg rg ast atm sl
    have dc := high_ordinary_atom_complete_at_threshold z hw oq wq aq rg qg sl
    have dwf := full γ q D rg.1.1 wg oq fq du dc
    have dclub B (bc : Oc_club_d γ B) := (sl B).mpr ⟨bc.1.1,B,bc,fun _ _ h => h⟩
    have SD := (sl S).mpr ⟨st.1,γ,oc_self_club_l rg.isLimitOrdinal,fun a aa _ => aS a aa⟩
    obtain ⟨V,VK,vu,vcomp,vclub,eV,vt⟩ := canonical_high_stratum_to_Eomega_predecessor z hw wμ wg reg rg kr WK wu wc wclub XW Xcf
      du dc dwf dclub (om.transitive q qμ) SD (fun a aS => ((sr a).mp aS).2) er
    obtain ⟨B',atom,sl'⟩ := short_complete_Eomega_ultra_is_atom z vcov vq vu vcomp vclub er eV
    have VL := (spec V).mpr ⟨B',atom,sl'⟩
    obtain ⟨A',h,wh⟩ := lt
    obtain ⟨B',k,vw⟩ := vt
    obtain ⟨C',l,wit,_⟩ := ketonen_compose_witness z om kr UK uu.1.2.1 wh vw
    exact minimal V VL eV ⟨C',l,wit⟩
  exact ⟨W,γ,X,WK,wu,wc,norm,wclub,lt,rg,gq,neq,XW,Xcf⟩


/-- Any attained maximum of the club-rounding ranks would give a true
ordinary-club E_omega pushforward strictly below the source atom.
For each target club C, shrinking the maximizing club to its intersection
with C does not change the reduced ordinal class. No simultaneous choice
of such refinements is used. -/
theorem club_rounding_maximum_contradicts_minimal_Eomega
    {ω μ L K E U f zero T R r θ v D d : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal J μ) (zm : M.mem zero μ)
    (allL : ∀ V, M.mem V L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A V)
    (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V)
    (minimal : ∀ V, M.mem V L → M.mem E V → ¬ KetLt (M := M) K V U)
    (ul : Maximal_d (ℳ := M) μ U) (complete : OrdComplete z μ U)
    (clubs : ∀ C, Oc_club_d μ C → M.mem C U)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a) (EU : M.mem E U)
    (ff : M.IsSetFunctionFromTo J f μ μ)
    (rf : ∀ a y, M.mem a E → M.PairMember J a y f → M.mem y a)
    (chart : RpReducedChart J μ μ U T R r θ)
    (cover : StratumCoverColor J ω μ v) (vμ : M.mem v μ)
    (dc : Oc_club_d μ D) (dr : RoundRank (M := M) μ E D f zero r d)
    (maximal : ∀ C t, Oc_club_d μ C → RoundRank (M := M) μ E C f zero r t →
      t = d ∨ M.mem t d) : False := by
  let kp := ZF.modelsKP z
  obtain ⟨g,rg,gd⟩ := dr
  have gf := fn0_function_l kp rg.1
  obtain ⟨W,push,wu⟩ := fi_push_ultra_l J z gf ul
  have wc := push_ordinal_complete z gf push ul.1 complete
  have transfer B (bm : M.MemberSubset B μ) A (AU : M.mem A U)
      (read : ∀ a y, M.mem a A → M.PairMember J a y g → M.mem y B) : M.mem B W := by
    obtain ⟨P,pr⟩ := YesMetaZFC.SetTheory.Combinatorics.fe_pull_exists_l J z gf B
    have PU := ul.1.2.2.1 A P AU (fun a aA => by
      obtain ⟨y,_,ay⟩ := gf.2.2 a (ul.1.1 A AU a aA)
      exact (pr a).mpr ⟨y,read a y aA ay,ay⟩)
      (fun a aP => by obtain ⟨y,_,ay⟩ := (pr a).mp aP; exact gf.input_mem_of_pairMember ay)
    exact (push B).mpr ⟨bm,P,PU,pr⟩
  have wclub : ∀ C, Oc_club_d μ C → M.mem C W := by
    intro C cc
    obtain ⟨Q,qc,qr⟩ := oc_inter_club_l J z hw wm reg dc cc
    have qD : M.MemberSubset Q D := fun a aq => ((qr a).mp aq).1
    have qC : M.MemberSubset Q C := fun a aq => ((qr a).mp aq).2
    obtain ⟨t,tθ,tr⟩ := round_rank_exists z reg.1.1 zm qc.1.1 chart
    have cmp := round_rank_monotone z hw wm reg ul clubs Edef EU dc qc qD ff rf chart ⟨g,rg,gd⟩ tr
    have eq : d = t := by
      rcases cmp with eq | dt
      · exact eq
      · rcases maximal Q t qc tr with eq | td
        · exact (KP.mem_irrefl_d kp d (eq ▸ dt)).elim
        · exact (KP.mem_irrefl_d kp t ((chart.2.2.1.mem tθ).transitive d dt t td)).elim
    obtain ⟨h,rh,ht⟩ := tr
    obtain ⟨A,AU,agree⟩ := (rp_chart_rank_eq_iff z chart reg.1.1 ul gd ht).mp eq
    obtain ⟨B,BU,candidates⟩ := round_graph_candidates_large z hw wm reg ul clubs Edef EU qc ff rf rh
    obtain ⟨L,LU,lA,lB⟩ := ul.1.2.2.2 A B AU BU
    refine transfer C cc.1.1 L LU (fun a y aL ay => ?_)
    obtain ⟨w,aw,aw'⟩ := agree a (lA a aL)
    exact gf.1.2 a w y aw ay ▸ qC w (candidates a (lB a aL) w aw').1
  obtain ⟨A,AU,cand⟩ := round_graph_candidates_large z hw wm reg ul clubs Edef EU dc ff rf rg
  have eW := transfer E (fun a ae => ((Edef a).mp ae).1) A AU
    (fun a y aa ay => (cand a aa y ay).2.1)
  obtain ⟨B,atom,sl⟩ := short_complete_Eomega_ultra_is_atom z cover vμ wu wc wclub Edef eW
  exact minimal W ((allL W).mpr ⟨B,atom,sl⟩) eW (regressive_push_strict_ketonen z reg.1.1 allK ul gf push AU
    (fun a y aa ay => (cand a aa y ay).2.2.1))


/-- In the actual minimal E_omega atom case the supremum exists internally,
is not attained, lies at or below the ordinal class of the identity, and
has no internal cofinal sequence of length < μ. In particular a
cofinality-ω target under the countable-sample factor cannot be pulled
back just from ordinal reduced-power well-foundedness. -/
theorem minimal_Eomega_club_rounding_supremum
    {ω η μ L K F E U f zero T R r θ v : M.Domain}
    (hw : M.IsOmega ω) (wη : M.mem ω η) (sing : M.IsSingularCardinal J η)
    (asc : AlmostSupercompactLimit z ω η) (succ : M.IsCardinalSuccessor J μ η)
    (reg : M.IsRegularCardinal J μ) (zm : M.mem zero μ)
    (allL : ∀ V, M.mem V L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A V)
    (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V)
    (minimal : ∀ V, M.mem V L → M.mem E V → ¬ KetLt (M := M) K V U)
    (ul : Maximal_d (ℳ := M) μ U) (completeU : OrdComplete z μ U)
    (clubs : ∀ C, Oc_club_d μ C → M.mem C U)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a) (EU : M.mem E U)
    (ff : M.IsSetFunctionFromTo J f μ μ)
    (rf : ∀ a y, M.mem a E → M.PairMember J a y f → M.mem y a)
    (chart : RpReducedChart J μ μ U T R r θ)
    (cover : StratumCoverColor J ω μ v) (vμ : M.mem v μ)
    (read : Oc_club_filter_d μ F) (completeF : OrdComplete z μ F) :
    ∃ ξ I k, M.IsLimitOrdinal ξ ∧ M.MemberSubset μ ξ ∧
      M.IsSetFunctionFromTo J I μ μ ∧ (∀ a b, M.PairMember J a b I ↔ M.mem a μ ∧ a = b) ∧
      M.PairMember J I k r ∧ M.MemberSubset ξ k ∧
      (∀ C t, Oc_club_d μ C → RoundRank (M := M) μ E C f zero r t → M.mem t ξ) ∧
      (∀ b, M.mem b ξ → ∃ C t, Oc_club_d μ C ∧ RoundRank (M := M) μ E C f zero r t ∧ M.mem b t) ∧
      ∀ κ h, M.mem κ μ → ¬ M.IsCofinalOrdinalSequence J h κ ξ := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have wm := om.transitive η succ.2.1 ω wη
  have oθ := chart.2.2.1
  have rankBound C t (cr : RoundRank (M := M) μ E C f zero r t) : M.mem t θ := by
    obtain ⟨g,rg,gt⟩ := cr
    exact (fn0_function_l kp chart.2.2.2.1).output_mem_of_pairMember gt
  have higher C t (cc : Oc_club_d μ C) (cr : RoundRank (M := M) μ E C f zero r t) :
      ∃ D d, Oc_club_d μ D ∧ RoundRank (M := M) μ E D f zero r d ∧ M.mem t d := by
    apply Classical.byContradiction
    intro no
    apply club_rounding_maximum_contradicts_minimal_Eomega z hw wm reg zm allL allK minimal ul completeU clubs Edef EU ff rf chart cover vμ cc cr
    intro D d dc dr
    rcases oθ.compare_eq_l z.1 (rankBound D d dr) (rankBound C t cr) with eq | dt | td
    · exact .inl eq
    · exact .inr dt
    · exact (no ⟨D,d,dc,dr,td⟩).elim
  obtainₛ ξ,xr := ⟪b ∈ θ | ∃ C t, Oc_club_d(μ,C) ∧ RoundRank(μ,E,C,f,zero,r,t) ∧ b ∈ t⟫ using J
  have xθ : M.MemberSubset ξ θ := fun b bx => ((xr b).mp bx).1
  have trans : M.TransitiveSet ξ := by
    intro b bx a ab
    obtain ⟨_,C,t,cc,cr,bt⟩ := (xr b).mp bx
    exact (xr a).mpr ⟨oθ.transitive b (xθ b bx) a ab,C,t,cc,cr,
      (oθ.mem (rankBound C t cr)).transitive b bt a ab⟩
  have lin := oθ.wellOrder.linear
  have ox : M.IsOrdinal ξ := ⟨trans,⟨⟨fun x xx => lin.irrefl x (xθ x xx),
    fun a ax b bx c cx => lin.trans a (xθ a ax) b (xθ b bx) c (xθ c cx),
    fun a ax b bx => lin.compare a (xθ a ax) b (xθ b bx)⟩,
    fun A sub ne => oθ.wellOrder.least A (fun a aa => xθ a (sub a aa)) ne⟩⟩
  have upper C t (cc : Oc_club_d μ C) (cr : RoundRank (M := M) μ E C f zero r t) : M.mem t ξ := by
    obtain ⟨D,d,dc,dr,td⟩ := higher C t cc cr
    exact (xr t).mpr ⟨rankBound C t cr,D,d,dc,dr,td⟩
  have cofinalRanks b (bx : M.mem b ξ) := ((xr b).mp bx).2
  have lim : M.IsLimitOrdinal ξ := by
    refine ⟨ox,?_,?_⟩
    · have dc := oc_self_club_l reg.isLimitOrdinal
      obtain ⟨d,_,dr⟩ := round_rank_exists z om zm dc.1.1 chart
      exact ⟨d,upper μ d dc dr⟩
    · intro b bx
      obtain ⟨C,t,cc,cr,bt⟩ := cofinalRanks b bx
      exact ⟨t,upper C t cc cr,bt⟩
  have short : ∀ κ h, M.mem κ μ → ¬ M.IsCofinalOrdinalSequence J h κ ξ := by
    intro κ h km co
    exact club_rounding_rank_no_short_limit_sup z hw wη sing asc succ reg zm ul clubs Edef EU ff rf chart read completeF upper km co
      (fun i v iv => cofinalRanks v (co.isSetFunctionFromTo.output_mem_of_pairMember iv))
  have mx : M.MemberSubset μ ξ := by
    rcases KP.ordinal_trichotomy_l kp om ox with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact ox.transitive μ lt
    · obtain ⟨h,co⟩ := lim.hasCofinalOrdinalSequence_self z J
      exact (short ξ h gt co).elim
  obtainₛ I,ifn,ir := ⟪a ∈ μ ↦ b ∈ μ | a = b⟫
  obtain ⟨k,kθ,ik⟩ := (fn0_function_l kp chart.2.2.2.1).2.2 I ((chart.1 I).mpr (fn0_of_function_l kp ifn))
  have below C t (cc : Oc_club_d μ C) (cr : RoundRank (M := M) μ E C f zero r t) : M.mem t k := by
    obtain ⟨g,rg,gt⟩ := cr
    obtain ⟨A,AU,cand⟩ := round_graph_candidates_large z hw wm reg ul clubs Edef EU cc ff rf rg
    refine rp_chart_rank_below z chart gt ik ⟨A,AU,fun a aa => ?_⟩
    have am := ul.1.1 A AU a aa
    obtain ⟨y,_,ay⟩ := (fn0_function_l kp rg.1).2.2 a am
    exact ⟨y,a,ay,(ir a a).mpr ⟨am,rfl⟩,(cand a aa y ay).2.2.1⟩
  refine ⟨ξ,I,k,lim,mx,ifn,ir,ik,?_ ,upper,cofinalRanks,short⟩
  intro b bx
  obtain ⟨C,t,cc,cr,bt⟩ := cofinalRanks b bx
  exact (oθ.mem kθ).transitive t (below C t cc cr) b bt

#print axioms principal_ordinal_filter_exists
#print axioms regressive_push_strict_ketonen
#print axioms nonnormal_fully_complete_strict_normal_predecessor
#print axioms short_complete_Eomega_ultra_is_atom
#print axioms canonical_high_stratum_to_Eomega_predecessor
#print axioms eventual_minimal_Eomega_normal_or_low_stratum
#print axioms club_rounding_maximum_contradicts_minimal_Eomega
#print axioms minimal_Eomega_club_rounding_supremum
end Goldberg.Internal
