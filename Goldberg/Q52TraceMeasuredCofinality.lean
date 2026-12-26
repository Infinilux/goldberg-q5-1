import Goldberg.Q52MinimalTraceExtension
import Goldberg.Q52CanonicalStratumPush

/-! Lower the exceptional local regular-gap strata: a fixed fully
well-founded club ultrafilter on their cofinality suffices, independently
of how small its completeness is. All row choices are canonical. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate MeasuredLocalChoice / measuredLocalChoice_m[𝒞] (δ a r L wo b V) in M using I :=
  ⟪V ∈ L ∧ ∃ θ ∈ r, Formula.satisfies_isRegularCardinal_iff(θ) ∧ b ∈ θ ∧
    (∀ t ∈ θ, b ∈ t → ¬ Formula.satisfies_isRegularCardinal_iff(t)) ∧
    ∃ F, Q52LocalCofFilter(δ,a,θ,F) ∧ F ⊆ V ∧
      ∀ W ∈ L, F ⊆ W → (V = W ∨ rd_entry0_sat_l(V,W,wo))⟫

set_predicate MeasuredTraceRow / measuredTraceRow_m[𝒞] (q D δ a L wo T) in M using I :=
  ⟪∃ r s W, isCof(r,a) ∧ Q52RegularSup(r,s) ∧ StratumLadderPush(q,s,D,s,W) ∧
    ∀ X, X ∈ T ↔ X ⊆ δ ∧ ∃ B ∈ W, ∀ b ∈ B, ∃ V ∈ L,
      MeasuredLocalChoice(δ,a,r,L,wo,b,V) ∧ X ∈ V⟫
end

private theorem measured_local_choice_unique {δ a r L wo b V W : M.Domain}
    (orr : M.IsOrdinal r) (ord : M.IsSetCodedWellOrder J wo L)
    (vl : M.mem V L) (wl : M.mem W L)
    (v : MeasuredLocalChoice J δ a r L wo b V)
    (w : MeasuredLocalChoice J δ a r L wo b W) : V = W := by
  obtain ⟨_,t,tr,rt,bt,tmin,F,fread,fv,vmin⟩ := v
  obtain ⟨_,s,sr,rs,bs,smin,G,gread,gw,wmin⟩ := w
  have ts : t = s := by
    rcases orr.compare_eq_l z.1 tr sr with eq | lt | gt
    · exact eq
    · exact (smin t lt bt rt).elim
    · exact (tmin s gt bs rs).elim
  subst s
  have fg := z.1.eq_of_same_members F G (fun X => (fread X).trans (gread X).symm)
  subst G
  rcases vmin W wl gw with eq | lt
  · exact z.1.eq_of_same_members V W (fun x => eq x)
  · rcases wmin V vl fv with eq | gt
    · exact (z.1.eq_of_same_members W V (fun x => eq x)).symm
    · exact (ord.irrefl vl (ord.trans vl wl vl lt gt)).elim

private theorem measured_local_choice_exists {ω ε δ a r s L wo b : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal ε) (we : M.mem ω ε)
    (asc : AlmostSupercompactLimit z ω ε) (od : M.IsOrdinal δ) (ad : M.mem a δ)
    (cf : M.IsCofinality J r a) (er : M.mem ε r) (rs : Q52RegularSup J r s)
    (ord : M.IsSetCodedWellOrder J wo L) (bs : M.mem b s)
    (ext : ∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
      ∃ V, M.mem V L ∧ M.MemberSubset F V) :
    ∃ V, M.mem V L ∧ MeasuredLocalChoice J δ a r L wo b V := by
  obtainₛ R,hR := ⟪t ∈ r | Formula.satisfies_isRegularCardinal_iff(t) ∧ b ∈ t⟫ using J
  obtain ⟨u,ur,ru,bu⟩ := (rs b).mp bs
  obtain ⟨θ,θR,min⟩ := cf.1.1.least_eq_l z.1 (fun t ht => ((hR t).mp ht).1)
    ⟨u,(hR u).mpr ⟨ur,ru,bu⟩⟩
  obtain ⟨tr,rt,bt⟩ := (hR θ).mp θR
  have least : ∀ t, M.mem t θ → M.mem b t → ¬ M.IsRegularCardinal J t := by
    intro t tθ bT rT
    have tR := (hR t).mpr ⟨cf.1.1.transitive θ tr t tθ,rT,bT⟩
    rcases min t tR with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) θ (eq ▸ tθ)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) θ ((cf.1.1.mem tr).transitive t tθ θ lt)
  obtain ⟨F,fread,ff,fp,fc,_⟩ := local_cofinality_filter_complete z hw oe we asc od ad cf er rt tr
  obtain ⟨V,vl,fv⟩ := ext F ff fp fc
  obtainₛ S,readS := ⟪W ∈ L | F ⊆ W⟫
  obtain ⟨T,ts,tm⟩ := ord.least S (fun p ps => ((readS p).mp ps).1) ⟨V,(readS V).mpr ⟨vl,fv⟩⟩
  obtain ⟨tl,ft⟩ := (readS T).mp ts
  exact ⟨T,tl,tl,θ,tr,rt,bt,least,F,fread,ft,fun W wl fw => tm W ((readS W).mpr ⟨wl,fw⟩)⟩

private theorem measured_push_wf {q D s W : M.Domain}
    (dw : KetWfFilter (M := M) q D) (wm : Maximal_d (ℳ := M) s W)
    (push : StratumLadderPush J q s D s W) : KetWfFilter (M := M) s W := by
  obtain ⟨f,fc,_,p⟩ := push
  exact ⟨wm.1,wm.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr
    (push_reduced_wellfounded z fc.isSetFunctionFromTo p ((ketReducedWf_iff z).mp (dw.2.2 ξ oξ)))⟩

private theorem measured_push_tail {ω q D s W b : M.Domain}
    (hw : M.IsOmega ω) (wq : M.mem ω q)
    (cf : M.IsCofinality J q s) (du : Maximal_d (ℳ := M) q D)
    (clubs : ∀ C, Oc_club_d q C → M.mem C D)
    (push : StratumLadderPush J q s D s W)
    (bs : M.mem b s) :
    ∃ B, M.mem B W ∧ ∀ t, M.mem t B → M.mem b t := by
  obtain ⟨_,fc⟩ := cf.hasCofinalSequence
  obtainₛ B,br := ⟪t ∈ s | b ∈ t⟫
  obtain ⟨f,ff,fn,sel⟩ := ZF.cf_normal_cofinal_l J z cf
    (fun t ht => ((br t).mp ht).1) (fun t ts => by
      rcases fc.isLimitOrdinal.1.compare_eq_l z.1 ts bs with eq | lt | gt
      · obtain ⟨v,vs,bv⟩ := fc.isLimitOrdinal.2.2 b bs
        exact ⟨v,(br v).mpr ⟨vs,bv⟩,eq ▸ bv⟩
      · obtain ⟨v,vs,bv⟩ := fc.isLimitOrdinal.2.2 b bs
        exact ⟨v,(br v).mpr ⟨vs,bv⟩,(fc.isLimitOrdinal.1.mem vs).transitive b bv t lt⟩
      · obtain ⟨v,vs,tv⟩ := fc.isLimitOrdinal.2.2 t ts
        exact ⟨v,(br v).mpr ⟨vs,(fc.isLimitOrdinal.1.mem vs).transitive t tv b gt⟩,tv⟩)
  obtain ⟨V,pv,_⟩ := fi_push_ultra_l J z ff.isSetFunctionFromTo du
  have eq := stratum_ladder_push_unique z hw wq (cf.isRegularCardinal z J)
    (fun _ h => h) du.1 clubs push (show StratumLadderPush J q s D s V from ⟨f,ff,fn,pv⟩)
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via ff.isSetFunctionFromTo
  have closedB : Oc_closed_d s B := ⟨fun t ht => ((br t).mp ht).1,fun v vs hits => by
    obtain ⟨t,tv,tB⟩ := hits.1
    exact (br v).mpr ⟨vs,(fc.isLimitOrdinal.1.mem vs).transitive t tv b ((br t).mp tB).2⟩⟩
  have sb := oc_normal_range_subset_l J z ff fn rr closedB sel
  refine ⟨B,eq.symm ▸ (pv B).mpr ⟨fun t ht => ((br t).mp ht).1,q,du.1.2.1,fun i => ⟨?_,?_⟩⟩,
    fun t tb => ((br t).mp tb).2⟩
  · intro iq
    obtain ⟨y,_,iy⟩ := ff.isSetFunctionFromTo.2.2 i iq
    exact ⟨y,sb y ((rr y).mpr ⟨i,iy⟩),iy⟩
  · rintro ⟨y,_,iy⟩
    exact ff.isSetFunctionFromTo.input_mem_of_pairMember iy

private theorem measured_trace_row_unique {ω q D δ a L wo T T' : M.Domain}
    (hw : M.IsOmega ω) (wq : M.mem ω q) (rq : M.IsRegularCardinal J q)
    (df : IsFilter_d (ℳ := M) q D) (clubs : ∀ C, Oc_club_d q C → M.mem C D)
    (t : MeasuredTraceRow J q D δ a L wo T)
    (t' : MeasuredTraceRow J q D δ a L wo T') : T = T' := by
  obtain ⟨r,s,W,cf,rs,wp,tr⟩ := t
  obtain ⟨r',s',W',cf',rs',wp',tr'⟩ := t'
  obtain rfl := cf.eq cf'
  have eqs := z.1.eq_of_same_members s s' (fun x => (rs x).trans (rs' x).symm)
  subst s'
  obtain rfl := stratum_ladder_push_unique z hw wq rq (fun _ h => h) df clubs wp wp'
  exact z.1.eq_of_same_members T T' (fun X => (tr X).trans (tr' X).symm)

private theorem measured_trace_row_exists {ω ε δ a r s q D L wo : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal ε) (we : M.mem ω ε)
    (asc : AlmostSupercompactLimit z ω ε) (od : M.IsOrdinal δ) (ad : M.mem a δ)
    (cf : M.IsCofinality J r a) (er : M.mem ε r) (rs : Q52RegularSup J r s)
    (cs : M.IsCofinality J q s) (wq : M.mem ω q)
    (dw : KetWfFilter (M := M) q D) (du : Maximal_d (ℳ := M) q D)
    (clubs : ∀ C, Oc_club_d q C → M.mem C D)
    (ord : M.IsSetCodedWellOrder J wo L)
    (full : ∀ V, M.mem V L → KetWfFilter (M := M) δ V ∧ Maximal_d (ℳ := M) δ V)
    (ext : ∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
      ∃ V, M.mem V L ∧ M.MemberSubset F V) :
    ∃ T, MeasuredTraceRow J q D δ a L wo T ∧
      KetWfFilter (M := M) δ T ∧ Maximal_d (ℳ := M) δ T ∧ M.mem a T ∧
      ∀ b X C, M.mem b s → M.MemberSubset X δ → Oc_club_d a C →
        (∀ x, M.mem x C → Q52TraceTail J b x → M.mem x X) → M.mem X T := by
  obtain ⟨W,wp,wu,_⟩ := stratum_ladder_push_exists z (fun _ h => h) cs du
  have ww := measured_push_wf z dw wu wp
  obtainₛ h,hf,hr := ⟪b ∈ s ↦ V ∈ L | MeasuredLocalChoice(δ,a,r,L,wo,b,V)⟫ using J
  case total =>
    intro b bs
    obtain ⟨V,_,choice⟩ := measured_local_choice_exists z hw oe we asc od ad cf er rs ord bs ext
    exact ⟨V,choice⟩
  case unique =>
    intro b _ V W v w
    exact measured_local_choice_unique z cf.1.1 ord v.1 w.1 v w
  case bound =>
    intro b V _ v
    exact v.1
  have rows (i : M.Domain) (is : M.mem i s) :
      ∃ V, M.PairMember J i V h ∧ KetWfFilter (M := M) δ V := by
    obtain ⟨V,vl,iv⟩ := hf.2.2 i is
    exact ⟨V,iv,(full V vl).1⟩
  obtain ⟨T,lim,tw⟩ := ketonen_limit_exists z ww wu.1.2.1 rows hf.1
  have tu := ketonen_limit_maximal z ww wu wu.1.2.1 rows
    (fun _ V _ iv => (full V (hf.output_mem_of_pairMember iv)).2) hf.1 lim
  have read (X : M.Domain) : M.mem X T ↔ M.MemberSubset X δ ∧
      ∃ B, M.mem B W ∧ ∀ i, M.mem i B → ∃ V, M.mem V L ∧
        MeasuredLocalChoice J δ a r L wo i V ∧ M.mem X V := by
    constructor
    · intro xt
      obtain ⟨xd,B,BW,all⟩ := (lim X).mp xt
      exact ⟨xd,B,BW,fun i ib => by
        obtain ⟨V,iv,xv⟩ := all i ib
        exact ⟨V,hf.output_mem_of_pairMember iv,((hr i V).mp iv).2,xv⟩⟩
    · rintro ⟨xd,B,BW,all⟩
      refine (lim X).mpr ⟨xd,B,BW,fun i ib => ?_⟩
      obtain ⟨V,vl,c,xv⟩ := all i ib
      have is := ww.1.1 B BW i ib
      obtain ⟨W',wl,iw⟩ := hf.2.2 i is
      have eq := measured_local_choice_unique z cf.1.1 ord vl wl c ((hr i W').mp iw).2
      exact ⟨V,eq.symm ▸ iw,xv⟩
  obtain ⟨_,seq⟩ := cf.hasCofinalSequence
  have wr := (cf.isRegularCardinal z J).1.1.transitive ε er ω we
  have wa : M.mem ω a := (cf.minimal (seq.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq ▸ wr) (fun ra => seq.isLimitOrdinal.1.transitive r ra ω wr)
  obtain ⟨C,cc,_⟩ := oc_tail_club_l (ZF.modelsKP z) seq.isLimitOrdinal wa
  have at' : M.mem a T := (read a).mpr ⟨od.transitive a ad,s,wu.1.2.1,fun i is => by
    obtain ⟨V,vl,choice⟩ := measured_local_choice_exists z hw oe we asc od ad cf er rs ord is ext
    have original := choice
    obtain ⟨_,θ,_,_,_,_,F,fr,fv,_⟩ := choice
    exact ⟨V,vl,original,fv a ((fr a).mpr ⟨od.transitive a ad,C,cc,fun x xc _ => cc.1.1 x xc⟩)⟩⟩
  refine ⟨T,⟨r,s,W,cf,rs,wp,read⟩,tw,tu,at',fun b X C bs xd cc base => ?_⟩
  obtain ⟨B,BW,gt⟩ := measured_push_tail z hw wq cs du clubs wp bs
  refine (read X).mpr ⟨xd,B,BW,fun i ib => ?_⟩
  have is := ww.1.1 B BW i ib
  obtain ⟨V,vl,choice⟩ := measured_local_choice_exists z hw oe we asc od ad cf er rs ord is ext
  have original := choice
  obtain ⟨_,θ,θr,rt,iθ,_,F,fr,fv,_⟩ := choice
  have bθ := rt.1.1.transitive i iθ b (gt i ib)
  have xf := (fr X).mpr ⟨xd,C,cc,fun x xc cfx => base x xc ⟨θ,bθ,cfx⟩⟩
  exact ⟨V,vl,original,fv X xf⟩

/-- A minimal fully-WF ultrafilter extending the exact trace cannot
concentrate on local regular suprema of one fixed cofinality carrying a
fully-WF ordinary-club ultrafilter. This genuinely rules out even
cofinalities smaller than the row-extension threshold when such a
measure exists; no completeness of that fixed measure beyond WF is
used. -/
theorem minimal_trace_no_measured_regular_sup_stratum
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F U K A q D, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ U →
        Maximal_d (ℳ := M) δ U → M.MemberSubset F U →
        (∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V) →
        (∀ V, KetWfFilter (M := M) δ V → Maximal_d (ℳ := M) δ V →
          M.MemberSubset F V → ¬ KetLt (M := M) K V U) →
        M.mem A U → M.mem ω q → M.IsRegularCardinal J q →
        KetWfFilter (M := M) q D → Maximal_d (ℳ := M) q D →
        (∀ C, Oc_club_d q C → M.mem C D) →
        (∀ a, M.mem a A → ∃ r s, M.IsCofinality J r a ∧ M.mem ε r ∧
          Q52RegularSup J r s ∧ M.IsCofinality J q s) → False := by
  obtain ⟨c,oc,lc,ext⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,ce,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb oc
  have le := oe.transitive c ce lam lc
  have we := oe.transitive lam le ω rb.2.1
  refine ⟨ε,oe,le,fun δ F U K A q D reg eδ read uwf uult extF allK min AU wq rq dw du clubs strata => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε eδ ω we
  obtain ⟨L,wo,τ,ν,ord,_,_,_,all,extensions⟩ := ext δ ε od wd oe ce
  have full (V : M.Domain) (vl : M.mem V L) :
      KetWfFilter (M := M) δ V ∧ Maximal_d (ℳ := M) δ V :=
    ⟨⟨(all V vl).1.1,(all V vl).1.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr ((all V vl).2.2 ξ oξ)⟩,
      (all V vl).1⟩
  have row (a : M.Domain) (aa : M.mem a A) :
      ∃ T, MeasuredTraceRow J q D δ a L wo T ∧ KetWfFilter (M := M) δ T ∧
        Maximal_d (ℳ := M) δ T ∧ M.mem a T := by
    obtain ⟨r,s,cf,er,rs,cs⟩ := strata a aa
    obtain ⟨T,tr,tw,tu,at',_⟩ := measured_trace_row_exists z hw oe we asc od
      (uwf.1.1 A AU a aa) cf er rs cs wq dw du clubs ord full extensions
    exact ⟨T,tr,tw,tu,at'⟩
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ T ∈ K | MeasuredTraceRow(q,D,δ,a,L,wo,T) ∧ T ∈ K⟫ using J
  case total =>
    intro a aa
    obtain ⟨T,tr,tw,_,_⟩ := row a aa
    exact ⟨T,tr,(allK T).mpr tw⟩
  case unique =>
    intro a _ T T' t t'
    exact measured_trace_row_unique z hw wq rq dw.1 clubs t.1 t'.1
  have rows (a : M.Domain) (aa : M.mem a A) :
      ∃ T, M.PairMember J a T h ∧ KetWfFilter (M := M) δ T := by
    obtain ⟨T,tk,at'⟩ := hf.2.2 a aa
    exact ⟨T,at',(allK T).mp tk⟩
  have row_eq (a T V : M.Domain) (at' : M.PairMember J a T h)
      (v : MeasuredTraceRow J q D δ a L wo V) : V = T :=
    measured_trace_row_unique z hw wq rq dw.1 clubs v ((hr a T).mp at').2.1
  have maxRows (a T : M.Domain) (aa : M.mem a A) (at' : M.PairMember J a T h) :
      Maximal_d (ℳ := M) δ T := by
    obtain ⟨V,v,_,vu,_⟩ := row a aa
    exact row_eq a T V at' v ▸ vu
  obtain ⟨V,lim,vwf⟩ := ketonen_limit_exists z uwf AU rows hf.1
  have vult := ketonen_limit_maximal z uwf uult AU rows maxRows hf.1 lim
  have lt : KetLt (M := M) K V U := by
    refine ⟨A,h,AU,fn0_of_function_l (ZF.modelsKP z) hf,?_,fun X xv => ((lim X).mp xv).2⟩
    intro a aa T _ at'
    obtain ⟨W,w,_,_,aw⟩ := row a aa
    exact row_eq a T W at' w ▸ aw
  have fp : Proper_d F := fun X XF => uwf.2.1 X (extF X XF)
  have fv : M.MemberSubset F V := by
    intro X XF
    obtain ⟨xd,b,bd,C,cc,base⟩ := (read X).mp XF
    obtain ⟨θ,θδ,bθ,rt⟩ := proper_trace_regulars_unbounded z wd reg fp read b bd
    obtain ⟨cl,tails⟩ := trace_filter_contains z wd reg read
    obtain ⟨S,SF,sr⟩ := tails θ θδ
    obtain ⟨J₀,jc,jr⟩ := accumulation_club_of_unbounded_cf z hw wd reg cc.1.1 cc.2
    obtain ⟨B,BU,ba,bs⟩ := uwf.1.2.2.2 A S AU (extF S SF)
    obtain ⟨H,HU,hb,hj⟩ := uwf.1.2.2.2 B J₀ BU (extF J₀ (cl J₀ jc))
    refine (lim X).mpr ⟨xd,H,HU,fun a ah => ?_⟩
    have aa := ba a (hb a ah)
    obtain ⟨r,s,cf,er,rs,cs⟩ := strata a aa
    obtain ⟨ad,r',θr,cf'⟩ := (sr a).mp (bs a (hb a ah))
    obtain rfl := cf.eq cf'
    have bS := (rs b).mpr ⟨θ,θr,rt,bθ⟩
    obtain ⟨_,acc⟩ := (jr a).mp (hj a ah)
    obtainₛ Ca,car := ⟪x ∈ C | x ∈ a⟫
    have ca : Oc_club_d a Ca := ⟨⟨fun x xc => ((car x).mp xc).2,fun t ta ac => by
      have tc := cc.1.2 t (od.transitive a ad t ta) ⟨
        ac.1.imp (fun x h => ⟨h.1,((car x).mp h.2).1⟩),
        fun u ut => (ac.2 u ut).imp (fun x h => ⟨h.1,h.2.1,((car x).mp h.2.2).1⟩)⟩
      exact (car t).mpr ⟨tc,ta⟩⟩,
      fun v va => by
        obtain ⟨x,xa,vx,xc⟩ := acc.2 v va
        exact ⟨x,(car x).mpr ⟨xc,xa⟩,vx⟩⟩
    obtain ⟨W,wr,_,_,_,holds⟩ := measured_trace_row_exists z hw oe we asc od ad
      cf er rs cs wq dw du clubs ord full extensions
    obtain ⟨T,_,at'⟩ := hf.2.2 a aa
    have xW := holds b X Ca bS xd ca (fun x xc tail => base x ((car x).mp xc).1 tail)
    exact ⟨T,at',row_eq a T W at' wr ▸ xW⟩
  exact min V vwf vult fv lt

#print axioms minimal_trace_no_measured_regular_sup_stratum
section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate VariableMeasuredTraceRow / variableMeasuredTraceRow_m[𝒞] (g δ a L wo T) in M using I :=
  ⟪∃ r s q D, isCof(r,a) ∧ Q52RegularSup(r,s) ∧ isCof(q,s) ∧
    rd_entry0_sat_l(q,D,g) ∧ MeasuredTraceRow(q,D,δ,a,L,wo,T)⟫
end

private theorem variable_measured_trace_row_unique {ω g δ a L wo T T' : M.Domain}
    (hw : M.IsOmega ω) (gf : M.IsSetFunction J g)
    (valid : ∀ q D, M.PairMember J q D g → M.mem ω q ∧ M.IsRegularCardinal J q ∧
      KetWfFilter (M := M) q D ∧ Maximal_d (ℳ := M) q D ∧
      (∀ C, Oc_club_d q C → M.mem C D))
    (t : VariableMeasuredTraceRow J g δ a L wo T)
    (t' : VariableMeasuredTraceRow J g δ a L wo T') : T = T' := by
  obtain ⟨r,s,q,D,cf,rs,cs,qd,tr⟩ := t
  obtain ⟨r',s',q',D',cf',rs',cs',qd',tr'⟩ := t'
  obtain rfl := cf.eq cf'
  have eqs := z.1.eq_of_same_members s s' (fun x => (rs x).trans (rs' x).symm)
  subst s'
  obtain rfl := cs.eq cs'
  obtain rfl := gf.2 q D D' qd qd'
  obtain ⟨wq,rq,dw,_,clubs⟩ := valid q D qd
  exact measured_trace_row_unique z hw wq rq dw.1 clubs tr tr'

/-- The initial minimal ultrafilter need not choose a single q-fiber.
One actual table of measured cofinalities suffices on a large set. -/
theorem minimal_trace_no_variable_measured_regular_sup
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F U K A g, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ U →
        Maximal_d (ℳ := M) δ U → M.MemberSubset F U →
        (∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V) →
        (∀ V, KetWfFilter (M := M) δ V → Maximal_d (ℳ := M) δ V →
          M.MemberSubset F V → ¬ KetLt (M := M) K V U) →
        M.mem A U → M.IsSetFunction J g →
        (∀ q D, M.PairMember J q D g → M.mem ω q ∧ M.IsRegularCardinal J q ∧
          KetWfFilter (M := M) q D ∧ Maximal_d (ℳ := M) q D ∧
          (∀ C, Oc_club_d q C → M.mem C D)) →
        (∀ a, M.mem a A → ∃ r s q D, M.IsCofinality J r a ∧ M.mem ε r ∧
          Q52RegularSup J r s ∧ M.IsCofinality J q s ∧ M.PairMember J q D g) → False := by
  obtain ⟨c,oc,lc,ext⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,ce,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb oc
  have le := oe.transitive c ce lam lc
  have we := oe.transitive lam le ω rb.2.1
  refine ⟨ε,oe,le,fun δ F U K A g reg eδ read uwf uult extF allK min AU gf valid strata => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε eδ ω we
  obtain ⟨L,wo,τ,ν,ord,_,_,_,all,extensions⟩ := ext δ ε od wd oe ce
  have full (V : M.Domain) (vl : M.mem V L) :
      KetWfFilter (M := M) δ V ∧ Maximal_d (ℳ := M) δ V :=
    ⟨⟨(all V vl).1.1,(all V vl).1.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr ((all V vl).2.2 ξ oξ)⟩,
      (all V vl).1⟩
  have row (a : M.Domain) (aa : M.mem a A) :
      ∃ T, VariableMeasuredTraceRow J g δ a L wo T ∧ KetWfFilter (M := M) δ T ∧
        Maximal_d (ℳ := M) δ T ∧ M.mem a T := by
    obtain ⟨r,s,q,D,cf,er,rs,cs,qd⟩ := strata a aa
    obtain ⟨wq,_,dw,du,clubs⟩ := valid q D qd
    obtain ⟨T,tr,tw,tu,at',_⟩ := measured_trace_row_exists z hw oe we asc od
      (uwf.1.1 A AU a aa) cf er rs cs wq dw du clubs ord full extensions
    exact ⟨T,⟨r,s,q,D,cf,rs,cs,qd,tr⟩,tw,tu,at'⟩
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ T ∈ K | VariableMeasuredTraceRow(g,δ,a,L,wo,T) ∧ T ∈ K⟫ using J
  case total =>
    intro a aa
    obtain ⟨T,tr,tw,_,_⟩ := row a aa
    exact ⟨T,tr,(allK T).mpr tw⟩
  case unique =>
    intro a _ T T' t t'
    exact variable_measured_trace_row_unique z hw gf valid t.1 t'.1
  have rows (a : M.Domain) (aa : M.mem a A) :
      ∃ T, M.PairMember J a T h ∧ KetWfFilter (M := M) δ T := by
    obtain ⟨T,tk,at'⟩ := hf.2.2 a aa
    exact ⟨T,at',(allK T).mp tk⟩
  have row_eq (a T V : M.Domain) (at' : M.PairMember J a T h)
      (v : VariableMeasuredTraceRow J g δ a L wo V) : V = T :=
    variable_measured_trace_row_unique z hw gf valid v ((hr a T).mp at').2.1
  have maxRows (a T : M.Domain) (aa : M.mem a A) (at' : M.PairMember J a T h) :
      Maximal_d (ℳ := M) δ T := by
    obtain ⟨V,v,_,vu,_⟩ := row a aa
    exact row_eq a T V at' v ▸ vu
  obtain ⟨V,lim,vwf⟩ := ketonen_limit_exists z uwf AU rows hf.1
  have vult := ketonen_limit_maximal z uwf uult AU rows maxRows hf.1 lim
  have lt : KetLt (M := M) K V U := by
    refine ⟨A,h,AU,fn0_of_function_l (ZF.modelsKP z) hf,?_,fun X xv => ((lim X).mp xv).2⟩
    intro a aa T _ at'
    obtain ⟨W,w,_,_,aw⟩ := row a aa
    exact row_eq a T W at' w ▸ aw
  have fp : Proper_d F := fun X XF => uwf.2.1 X (extF X XF)
  have fv : M.MemberSubset F V := by
    intro X XF
    obtain ⟨xd,b,bd,C,cc,base⟩ := (read X).mp XF
    obtain ⟨θ,θδ,bθ,rt⟩ := proper_trace_regulars_unbounded z wd reg fp read b bd
    obtain ⟨cl,tails⟩ := trace_filter_contains z wd reg read
    obtain ⟨S,SF,sr⟩ := tails θ θδ
    obtain ⟨J₀,jc,jr⟩ := accumulation_club_of_unbounded_cf z hw wd reg cc.1.1 cc.2
    obtain ⟨B,BU,ba,bs⟩ := uwf.1.2.2.2 A S AU (extF S SF)
    obtain ⟨H,HU,hb,hj⟩ := uwf.1.2.2.2 B J₀ BU (extF J₀ (cl J₀ jc))
    refine (lim X).mpr ⟨xd,H,HU,fun a ah => ?_⟩
    have aa := ba a (hb a ah)
    obtain ⟨r,s,q,D,cf,er,rs,cs,qd⟩ := strata a aa
    obtain ⟨ad,r',θr,cf'⟩ := (sr a).mp (bs a (hb a ah))
    obtain rfl := cf.eq cf'
    have bS := (rs b).mpr ⟨θ,θr,rt,bθ⟩
    obtain ⟨_,acc⟩ := (jr a).mp (hj a ah)
    obtainₛ Ca,car := ⟪x ∈ C | x ∈ a⟫
    have ca : Oc_club_d a Ca := ⟨⟨fun x xc => ((car x).mp xc).2,fun t ta ac => by
      have tc := cc.1.2 t (od.transitive a ad t ta) ⟨
        ac.1.imp (fun x h => ⟨h.1,((car x).mp h.2).1⟩),
        fun u ut => (ac.2 u ut).imp (fun x h => ⟨h.1,h.2.1,((car x).mp h.2.2).1⟩)⟩
      exact (car t).mpr ⟨tc,ta⟩⟩,
      fun v va => by
        obtain ⟨x,xa,vx,xc⟩ := acc.2 v va
        exact ⟨x,(car x).mpr ⟨xc,xa⟩,vx⟩⟩
    obtain ⟨wq,_,dw,du,clubs⟩ := valid q D qd
    obtain ⟨W,wr,_,_,_,holds⟩ := measured_trace_row_exists z hw oe we asc od ad
      cf er rs cs wq dw du clubs ord full extensions
    obtain ⟨T,_,at'⟩ := hf.2.2 a aa
    have xW := holds b X Ca bS xd ca (fun x xc tail => base x ((car x).mp xc).1 tail)
    exact ⟨T,at',row_eq a T W at' ⟨r,s,q,D,cf,rs,cs,qd,wr⟩ ▸ xW⟩
  exact min V vwf vult fv lt

#print axioms minimal_trace_no_variable_measured_regular_sup

end Goldberg.Internal
