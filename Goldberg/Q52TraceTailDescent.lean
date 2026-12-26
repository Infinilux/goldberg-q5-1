import Goldberg.Q52TraceLocalDescent

/-! A sharper local descent not needing a choice of regular strata:
use every cofinality tail below a canonical local supremum whose
cofinality is larger than a uniform ASC threshold. This treats both
the regular-predecessor case and singular gaps of large cofinality. -/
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
set_predicate Q52LocalTailBase / q52LocalTailBase_m[𝒞] (a b X) in M using I :=
  ⟪∃ C, Oc_club_d(a,C) ∧ ∀ x ∈ C, Q52TraceTail(b,x) → x ∈ X⟫
set_predicate Q52LocalTailFilter / q52LocalTailFilter_m[𝒞] (δ a s F) in M using I :=
  ⟪∀ X, X ∈ F ↔ X ⊆ δ ∧ ∃ b ∈ s, Q52LocalTailBase(a,b,X)⟫
private set_predicate LocalTailLeastRow / localTailLeastRow_m[𝒞] (a s f i b) in M using I :=
  ⟪∃ X, rd_entry0_sat_l(i,X,f) ∧ b ∈ s ∧ Q52LocalTailBase(a,b,X) ∧
    ∀ c ∈ b, ¬ Q52LocalTailBase(a,c,X)⟫
private set_predicate LocalTailRow / localTailRow_m[𝒞] (a b f i B) in M using I :=
  ⟪∃ X, rd_entry0_sat_l(i,X,f) ∧ ∀ x, x ∈ B ↔ x ∈ a ∧ (Q52TraceTail(b,x) → x ∈ X)⟫
end

private theorem local_tail_mono {b c x : M.Domain}
    (bc : b = c ∨ M.mem b c) (h : Q52TraceTail J c x) : Q52TraceTail J b x := by
  obtain ⟨k,ck,cf⟩ := h
  exact ⟨k,bc.elim (fun e => e.symm ▸ ck) (fun e => cf.1.1.transitive c ck b e),cf⟩

/-- Canonical local truncated trace filter. Properness only needs
cofinalities of points in a to be attainable above every b<s;
ε-completeness uses both cf(a)>ε and cf(s)>ε. -/
theorem local_tail_filter_complete
    {ω ε δ a r s q : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal ε) (we : M.mem ω ε)
    (asc : AlmostSupercompactLimit z ω ε)
    (od : M.IsOrdinal δ) (ad : M.mem a δ)
    (cf : M.IsCofinality J r a) (er : M.mem ε r)
    (cs : M.IsCofinality J q s) (eq : M.mem ε q)
    (attain : ∀ b, M.mem b s → ∃ θ, M.IsRegularCardinal J θ ∧ M.mem b θ ∧ M.mem θ r) :
    ∃ F, Q52LocalTailFilter J δ a s F ∧ IsFilter_d (ℳ := M) δ F ∧ Proper_d F ∧
      OrdComplete z ε F ∧ M.mem a F := by
  have rr := cf.isRegularCardinal z J
  have rq := cs.isRegularCardinal z J
  obtain ⟨g,hg⟩ := cf.hasCofinalSequence
  obtain ⟨t,ht⟩ := cs.hasCofinalSequence
  have la := hg.isLimitOrdinal
  have ls := ht.isLimitOrdinal
  have wr := rr.1.1.transitive ε er ω we
  have wq := rq.1.1.transitive ε eq ω we
  have wa : M.mem ω a := (cf.minimal (la.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq ▸ wr) (fun ra => la.1.transitive r ra ω wr)
  have ws : M.mem ω s := (cs.minimal (ls.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq ▸ wq) (fun qs => ls.1.transitive q qs ω wq)
  obtainₛ P,pP := ⟪𝒫(δ)⟫
  obtainₛ F,fF := ⟪X ∈ P | ∃ b ∈ s, Q52LocalTailBase(a,b,X)⟫ using J
  have read : Q52LocalTailFilter J δ a s F := fun X => (fF X).trans
    ⟨fun ⟨xp,h⟩ => ⟨(pP X).mp xp,h⟩,fun ⟨xd,h⟩ => ⟨(pP X).mpr xd,h⟩⟩
  obtain ⟨C,cc,_⟩ := oc_tail_club_l (ZF.modelsKP z) la wa
  have af : M.mem a F := (read a).mpr ⟨od.transitive a ad,ω,ws,C,cc,fun x xc _ => cc.1.1 x xc⟩
  refine ⟨F,read,⟨fun X xf => ((read X).mp xf).1,
    (read δ).mpr ⟨fun _ h => h,ω,ws,C,cc,fun x xc _ => od.transitive a ad x (cc.1.1 x xc)⟩,?_,?_⟩,
    ?_,?_,af⟩
  · intro X Y xf xy yd
    obtain ⟨_,b,bs,C,cc,hC⟩ := (read X).mp xf
    exact (read Y).mpr ⟨yd,b,bs,C,cc,fun x xc tail => xy x (hC x xc tail)⟩
  · intro X Y xf yf
    obtain ⟨xd,b,bs,C,cc,hC⟩ := (read X).mp xf
    obtain ⟨_,c,cs',D,dc,hD⟩ := (read Y).mp yf
    obtain ⟨m,ms,bm,cm⟩ : ∃ m, M.mem m s ∧ (b=m ∨ M.mem b m) ∧ (c=m ∨ M.mem c m) := by
      rcases ls.1.compare_eq_l z.1 bs cs' with eq | lt | gt
      · exact ⟨c,cs',.inl eq,.inl rfl⟩
      · exact ⟨c,cs',.inr lt,.inl rfl⟩
      · exact ⟨b,bs,.inl rfl,.inr gt⟩
    obtain ⟨E,ec,hE⟩ := club_intersection_at_uncountable_cf z hw wr cf cc dc
    obtainₛ B,hB := ⟪x ∈ X | x ∈ Y⟫
    exact ⟨B,(read B).mpr ⟨fun x xb => xd x ((hB x).mp xb).1,m,ms,E,ec,fun x xe tail =>
      (hB x).mpr ⟨hC x ((hE x).mp xe).1 (local_tail_mono z bm tail),
        hD x ((hE x).mp xe).2 (local_tail_mono z cm tail)⟩⟩,
      fun x xb => ((hB x).mp xb).1,fun x xb => ((hB x).mp xb).2⟩
  · intro X xf
    obtain ⟨_,b,bs,C,cc,hC⟩ := (read X).mp xf
    obtain ⟨θ,rt,bθ,θr⟩ := attain b bs
    obtain ⟨x,xc,cfx⟩ := club_hits_smaller_cofinality z rt cf θr cc
    exact ⟨x,hC x xc ⟨θ,bθ,cfx⟩⟩
  · intro γ f γε ff
    obtainₛ m,mf,mr := ⟪i ∈ γ ↦ b ∈ s | LocalTailLeastRow(a,s,f,i,b)⟫ using J
    case total =>
      intro i ig
      obtain ⟨X,xF,ix⟩ := ff.2.2 i ig
      obtain ⟨_,b,bs,base⟩ := (read X).mp xF
      obtainₛ T,hT := ⟪c ∈ s | Q52LocalTailBase(a,c,X)⟫ using J
      obtain ⟨c,ct,min⟩ := ls.1.least_eq_l z.1 (fun c ct => ((hT c).mp ct).1)
        ⟨b,(hT b).mpr ⟨bs,base⟩⟩
      obtain ⟨cs,cb⟩ := (hT c).mp ct
      exact ⟨c,X,ix,cs,cb,fun d dc db => by
        rcases min d ((hT d).mpr ⟨ls.1.transitive c cs d dc,db⟩) with eq | lt
        · exact KP.mem_irrefl_d (ZF.modelsKP z) c (eq ▸ dc)
        · exact KP.mem_irrefl_d (ZF.modelsKP z) c ((ls.1.mem cs).transitive d dc c lt)⟩
    case unique =>
      intro i _ b c hb hc
      obtain ⟨X,ix,bs,bb,bmin⟩ := hb
      obtain ⟨Y,iy,cs,cb,cmin⟩ := hc
      obtain rfl := ff.1.2 i X Y ix iy
      rcases ls.1.compare_eq_l z.1 bs cs with eq | lt | gt
      · exact eq
      · exact (cmin b lt bb).elim
      · exact (bmin c gt cb).elim
    case bound =>
      intro i b _ h
      exact h.choose_spec.2.1
    have γq := rq.1.1.transitive ε eq γ γε
    have idx : BoundedIndex J γ s := boundedIndex_of_cofinality z cs (fun g gf => by
      obtainₛ D,rd := ⟪ranₛ(g)⟫ using J
      obtain ⟨c,hc,upper⟩ := (rq.range_bounded_of_domain_mem z J γq gf rd).exists_bound
      obtain ⟨d,hd,cd⟩ := rq.isLimitOrdinal.2.2 c hc
      exact ⟨d,hd,fun i y iy => (upper y ((rd y).mpr ⟨i,iy⟩)).elim
        (fun eq => eq.symm ▸ cd) (fun yc => (rq.1.1.mem hd).transitive c cd y yc)⟩)
    obtain ⟨b,bs,up⟩ := idx m mf
    obtainₛ Q,pQ := ⟪𝒫(a)⟫
    obtainₛ h,hf,hr := ⟪i ∈ γ ↦ B ∈ Q | LocalTailRow(a,b,f,i,B)⟫ using J
    case total =>
      intro i ig
      obtain ⟨X,_,ix⟩ := ff.2.2 i ig
      obtainₛ B,bB := ⟪x ∈ a | Q52TraceTail(b,x) → x ∈ X⟫ using J
      exact ⟨B,X,ix,bB⟩
    case unique =>
      intro i _ B C b c
      obtain ⟨X,ix,bx⟩ := b
      obtain ⟨Y,iy,cy⟩ := c
      obtain rfl := ff.1.2 i X Y ix iy
      exact z.1.eq_of_same_members B C (fun x => (bx x).trans (cy x).symm)
    case bound =>
      intro i B _ h
      obtain ⟨X,ix,br⟩ := h
      exact (pQ B).mpr (fun x xb => ((br x).mp xb).1)
    have pos (i B : M.Domain) (ib : M.PairMember J i B h) :
        ∃ C, Oc_club_d a C ∧ M.MemberSubset C B := by
      obtain ⟨X,ix,br⟩ := ((hr i B).mp ib).2
      obtain ⟨c,_,ic⟩ := mf.2.2 i (hf.input_mem_of_pairMember ib)
      obtain ⟨Y,iy,_,⟨C,cc,hC⟩,_⟩ := ((mr i c).mp ic).2
      obtain rfl := ff.1.2 i X Y ix iy
      exact ⟨C,cc,fun x xc => (br x).mpr ⟨cc.1.1 x xc,
        fun tail => hC x xc (local_tail_mono z (.inr (up i c ic)) tail)⟩⟩
    obtain ⟨C,cc,all⟩ := ordinaryClub_etaComplete_of_asc z hw oe we asc cf
      (rr.1.1.transitive ε er) pQ γε hf pos
    obtainₛ X,xX := ⟪x ∈ C | Q52TraceTail(b,x)⟫ using J
    refine ⟨X,(read X).mpr ⟨fun x xx => od.transitive a ad x (cc.1.1 x ((xX x).mp xx).1),
      b,bs,C,cc,fun x xc tail => (xX x).mpr ⟨xc,tail⟩⟩,fun i B ig ib x xx => ?_⟩
    obtain ⟨T,_,it⟩ := hf.2.2 i ig
    obtain ⟨Y,iy,tr⟩ := ((hr i T).mp it).2
    obtain rfl := ff.1.2 i B Y ib iy
    exact ((tr x).mp (all i T it x ((xX x).mp xx).1)).2 ((xX x).mp xx).2

#print axioms local_tail_filter_complete
section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate TraceLocalTailRow / traceLocalTailRow_m[𝒞] (δ f a D) in M using I :=
  ⟪∃ θ, rd_entry0_sat_l(a,θ,f) ∧ Q52LocalTailFilter(δ,a,θ,D)⟫
end

/-- No actual unbounded map into high-cofinality local trace
bounds can exist on a large set for the exact fully well-founded
global trace filter. Each local bound attains every smaller regular
cofinality threshold in its carrier. -/
theorem trace_no_unbounded_high_local_sup_map
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F A f, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ F →
        M.mem A F → M.IsSetFunctionFromTo J f A δ →
        (∀ a θ, M.PairMember J a θ f →
          ∃ r q, M.IsCofinality J r a ∧ M.mem ε r ∧
            M.IsCofinality J q θ ∧ M.mem ε q ∧
            ∀ b, M.mem b θ → ∃ t, M.IsRegularCardinal J t ∧ M.mem b t ∧ M.mem t r) →
        (∀ b, M.mem b δ → ∃ B, M.mem B F ∧ M.MemberSubset B A ∧
          ∀ a θ, M.mem a B → M.PairMember J a θ f → M.mem b θ) → False := by
  obtain ⟨b,ob,lb,ext⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,be,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  have le := oe.transitive b be lam lb
  have we := oe.transitive lam le ω rb.2.1
  refine ⟨ε,oe,le,fun δ F A f reg εδ read fwf AF fn hlocal unbounded => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε εδ ω we
  obtain ⟨L,s,τ,ν,_,_,_,_,all,extensions⟩ := ext δ ε od wd oe be
  obtain ⟨K,allK⟩ := ketonen_filter_space z δ
  have row (a : M.Domain) (aa : M.mem a A) : ∃ D, TraceLocalTailRow J δ f a D ∧
      KetWfFilter (M := M) δ D ∧ M.mem a D := by
    obtain ⟨θ,_,aθ⟩ := fn.2.2 a aa
    obtain ⟨r,q,cf,er,cs,eq,attain⟩ := hlocal a θ aθ
    obtain ⟨D,dr,df,dp,dc,ad⟩ := local_tail_filter_complete z hw oe we asc od
      (fwf.1.1 A AF a aa) cf er cs eq attain
    obtain ⟨U,ul,du⟩ := extensions D df dp dc
    have dWF : KetWfFilter (M := M) δ D := by
      refine ⟨df,dp,fun ξ oξ => (ketReducedWf_iff z).mpr ?_⟩
      intro S sf ne
      obtain ⟨v,vs,min⟩ := (all U ul).2.2 ξ oξ S sf ne
      exact ⟨v,vs,fun g gs ⟨B,bd,br⟩ => min g gs ⟨B,du B bd,br⟩⟩
    exact ⟨D,⟨θ,aθ,dr⟩,dWF,ad⟩
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ D ∈ K | TraceLocalTailRow(δ,f,a,D) ∧ a ∈ D ∧ D ∈ K⟫ using J
  case total =>
    intro a aa
    obtain ⟨D,dr,dw,ad⟩ := row a aa
    exact ⟨D,dr,ad,(allK D).mpr dw⟩
  case unique =>
    intro a _ D T hD hT
    obtain ⟨θ,aθ,dr⟩ := hD.1
    obtain ⟨θ',aθ',tr⟩ := hT.1
    obtain rfl := fn.1.2 a θ θ' aθ aθ'
    exact z.1.eq_of_same_members D T (fun X => (dr X).trans (tr X).symm)
  have lt : KetLt (M := M) K F F := by
    refine ⟨A,h,AF,fn0_of_function_l (ZF.modelsKP z) hf,
      (fun a _ D _ ah => ((hr a D).mp ah).2.2.1),?_⟩
    intro X XF
    obtain ⟨xd,b,bd,C,cc,base⟩ := read X |>.mp XF
    obtain ⟨B,BF,ba,under⟩ := unbounded b bd
    obtain ⟨J₀,jc,jr⟩ := accumulation_club_of_unbounded_cf z hw wd reg cc.1.1 cc.2
    obtain ⟨clubs,_⟩ := trace_filter_contains z wd reg read
    obtain ⟨H,HF,ha,hJ⟩ := fwf.1.2.2.2 B J₀ BF (clubs J₀ jc)
    refine ⟨H,HF,fun a aa => ?_⟩
    obtain ⟨D,_,ah⟩ := hf.2.2 a (ba a (ha a aa))
    obtain ⟨θ,aθ,dr⟩ := ((hr a D).mp ah).2.1
    have bθ := under a θ (ha a aa) aθ
    obtain ⟨ad,acc⟩ := (jr a).mp (hJ a aa)
    obtainₛ T,tT := ⟪x ∈ C | x ∈ a⟫
    have tc : Oc_club_d a T := ⟨⟨fun x xt => ((tT x).mp xt).2,fun v va av => by
      have vc := cc.1.2 v (od.transitive a ad v va) ⟨
        av.1.imp (fun x h => ⟨h.1,((tT x).mp h.2).1⟩),
        fun u uv => (av.2 u uv).imp (fun x h => ⟨h.1,h.2.1,((tT x).mp h.2.2).1⟩)⟩
      exact (tT v).mpr ⟨vc,va⟩⟩,
      fun v va => by
        obtain ⟨x,xa,vx,xc⟩ := acc.2 v va
        exact ⟨x,(tT x).mpr ⟨xc,xa⟩,vx⟩⟩
    exact ⟨D,ah,(dr X).mpr ⟨xd,b,bθ,T,tc,fun x xt tail => base x ((tT x).mp xt).1 tail⟩⟩
  obtainₛ S,sS := ⟪{F,F}⟫
  have sk : M.MemberSubset S K := fun U us => ((sS U).mp us).elim
    (fun eq => eq.symm ▸ (allK F).mpr fwf) (fun eq => eq.symm ▸ (allK F).mpr fwf)
  obtain ⟨U,us,min⟩ := ketonen_minimal_in_set z od allK sk ⟨F,(sS F).mpr (.inl rfl)⟩
  have eq : U = F := ((sS U).mp us).elim id id
  subst U
  exact min F us lt

#print axioms trace_no_unbounded_high_local_sup_map

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52RegularSup / q52RegularSup_m[𝒞] (r s) in M using I :=
  ⟪∀ x, x ∈ s ↔ ∃ θ ∈ r, Formula.satisfies_isRegularCardinal_iff(θ) ∧ x ∈ θ⟫
set_predicate Q52HighLocalSup / q52HighLocalSup_m[𝒞] (ε a s) in M using I :=
  ⟪∃ r q, isCof(r,a) ∧ ε ∈ r ∧ Q52RegularSup(r,s) ∧ isCof(q,s) ∧ ε ∈ q⟫
end

/-- The actual supremum of the regular cardinals strictly below r. -/
theorem regular_sup_exists {r : M.Domain} (o : M.IsOrdinal r) :
    ∃ s, M.IsOrdinal s ∧ M.MemberSubset s r ∧ Q52RegularSup J r s := by
  obtainₛ T,hT := ⟪θ ∈ r | Formula.satisfies_isRegularCardinal_iff(θ)⟫ using J
  obtainₛ s,hs := ⟪⋃T⟫
  have os := Structure.IsOrdinal.of_union (ZF.modelsKP z) hs
    (fun θ ht => ((hT θ).mp ht).2.1.1)
  have sr : M.MemberSubset s r := fun x xs => by
    obtain ⟨θ,θT,xθ⟩ := (hs x).mp xs
    exact o.transitive θ ((hT θ).mp θT).1 x xθ
  exact ⟨s,os,sr,fun x => (hs x).trans ⟨fun ⟨θ,θT,xθ⟩ =>
    ⟨θ,((hT θ).mp θT).1,((hT θ).mp θT).2,xθ⟩,fun ⟨θ,θr,reg,xθ⟩ => ⟨θ,(hT θ).mpr ⟨θr,reg⟩,xθ⟩⟩⟩

/-- If the regular supremum is nonzero, it is a limit ordinal: a
union of actual regular cardinals, with no choice of a cofinal
sequence. -/
theorem regular_sup_limit {r s : M.Domain} (os : M.IsOrdinal s)
    (read : Q52RegularSup J r s) (ne : ∃ x, M.mem x s) : M.IsLimitOrdinal s := by
  refine ⟨os,ne,fun x xs => ?_⟩
  obtain ⟨θ,θr,rt,xθ⟩ := (read x).mp xs
  obtain ⟨y,yθ,xy⟩ := rt.isLimitOrdinal.2.2 x xθ
  exact ⟨y,(read y).mpr ⟨θ,θr,rt,yθ⟩,xy⟩

/-- A proper fully well-founded global trace cannot concentrate on
cofinalities whose preceding regular supremum has high cofinality.
The actual canonical supremum graph would yield strict self-descent. -/
theorem trace_not_large_high_cofinality_regular_sup
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F A, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ F →
        (∀ a, M.mem a A → ∃ s, Q52HighLocalSup J ε a s) → ¬ M.mem A F := by
  obtain ⟨ε,oe,le,descent⟩ := trace_no_unbounded_high_local_sup_map z hw rb
  refine ⟨ε,oe,le,fun δ F A reg εδ read fwf high AF => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε εδ ω (oe.transitive lam le ω rb.2.1)
  obtainₛ f,ff,fr := ⟪a ∈ A ↦ s ∈ δ | Q52HighLocalSup(ε,a,s)⟫ using J
  case unique =>
    intro a _ s t hs ht
    obtain ⟨r,q,cf,er,sr,cs,eq⟩ := hs
    obtain ⟨r',q',cf',er',sr',cs',eq'⟩ := ht
    obtain rfl := cf.eq cf'
    exact z.1.eq_of_same_members s t (fun x => (sr x).trans (sr' x).symm)
  case bound =>
    intro a s aa hs
    obtain ⟨r,q,cf,er,sr,cs,eq⟩ := hs
    have ad := fwf.1.1 A AF a aa
    obtain ⟨g,hg⟩ := cf.hasCofinalSequence
    have rd := (cf.minimal (hg.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
      (fun e => e.symm ▸ ad) (fun ra => od.transitive a ad r ra)
    have sub : M.MemberSubset s r := fun x xs => by
      obtain ⟨θ,θr,rt,xθ⟩ := (sr x).mp xs
      exact (od.mem rd).transitive θ θr x xθ
    obtain ⟨g',hg'⟩ := cs.hasCofinalSequence
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) hg'.isLimitOrdinal.1 (od.mem rd) with eq | lt | gt
    · exact eq.symm ▸ rd
    · exact od.transitive r rd s lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) r (sub r gt)).elim
  refine descent δ F A f reg εδ read fwf AF ff (fun a s as => ?_) (fun b bd => ?_)
  · obtain ⟨r,q,cf,er,sr,cs,eq⟩ := ((fr a s).mp as).2
    exact ⟨r,q,cf,er,cs,eq,fun b bs => by
      obtain ⟨θ,θr,rt,bθ⟩ := (sr b).mp bs
      exact ⟨θ,rt,bθ,θr⟩⟩
  · obtain ⟨θ,θδ,bθ,rt⟩ := proper_trace_regulars_unbounded z wd reg fwf.2.1 read b bd
    obtain ⟨_,tails⟩ := trace_filter_contains z wd reg read
    obtain ⟨T,TF,tr⟩ := tails θ θδ
    obtain ⟨B,BF,ba,bt⟩ := fwf.1.2.2.2 A T AF TF
    refine ⟨B,BF,ba,fun a s ab as => ?_⟩
    obtain ⟨r,q,cf,er,sr,cs,eq⟩ := ((fr a s).mp as).2
    obtain ⟨r',θr',cf'⟩ := ((tr a).mp (bt a ab)).2
    obtain rfl := cf.eq cf'
    exact (sr b).mpr ⟨θ,θr',rt,bθ⟩

#print axioms trace_no_unbounded_high_local_sup_map
#print axioms trace_not_large_high_cofinality_regular_sup

/-- The supremum of actual regular cardinals is a cardinal,
including the case that it is not attained. -/
theorem regular_sup_isCardinal {r s : M.Domain} (os : M.IsOrdinal s)
    (read : Q52RegularSup J r s) : M.IsCardinal J s := by
  refine ⟨os,fun t ts eq => ?_⟩
  obtain ⟨θ,θr,rt,tθ⟩ := (read t).mp ts
  have θs : M.MemberSubset θ s := fun x xθ => (read x).mpr ⟨θ,θr,rt,xθ⟩
  obtain ⟨g,gi⟩ := eq.symm z J
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection z J θs
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J (rt.1.1.transitive t tθ)
  exact rt.isCardinal.2 t tθ (ZF.equinumerous_of_cardinalLessOrEqual z J ⟨h,hi⟩
    (ZF.exists_compositionInjection z J fi gi.1))

/-- Every large set of a proper fully well-founded trace contains,
above any prescribed bound, a true cofinality r immediately above
a nonregular limit cardinal s of regular cardinals, with cf(s) at
most the one fixed high ASC threshold. This identifies the precise
small-cofinality obstruction left after the local Ketonen descent.

It does not claim that r is necessarily the successor cardinal
of s, only that no regular cardinal lies strictly between them. -/
theorem trace_small_cofinality_regular_gap_unbounded
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ F →
        ∀ b B, M.mem b δ → M.mem B F →
          ∃ a r s q, M.mem a B ∧ M.IsCofinality J r a ∧
            Q52RegularSup J r s ∧ M.IsCardinal J s ∧ M.mem s r ∧ M.mem b s ∧ M.mem ε s ∧
            M.IsCofinality J q s ∧ (q = ε ∨ M.mem q ε) ∧ ¬ M.IsRegularCardinal J s ∧
            (∀ t, M.mem t r → M.IsRegularCardinal J t → t = s ∨ M.mem t s) := by
  obtain ⟨ε,oe,le,no⟩ := trace_not_large_high_cofinality_regular_sup z hw rb
  refine ⟨ε,oe,le,fun δ F reg εδ read fwf b B bd BF => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε εδ ω (oe.transitive lam le ω rb.2.1)
  obtainₛ A,hA := ⟪a ∈ δ | ∃ s, Q52HighLocalSup(ε,a,s)⟫ using J
  have nA := no δ F A reg εδ read fwf (fun a aa => ((hA a).mp aa).2)
  obtain ⟨c,cd,bc,εc⟩ : ∃ c, M.mem c δ ∧ (b=c ∨ M.mem b c) ∧ (ε=c ∨ M.mem ε c) := by
    rcases od.compare_eq_l z.1 bd εδ with eq | lt | gt
    · exact ⟨ε,εδ,.inl eq,.inl rfl⟩
    · exact ⟨ε,εδ,.inr lt,.inl rfl⟩
    · exact ⟨b,bd,.inl rfl,.inr gt⟩
  obtain ⟨θ,θδ,cθ,rt⟩ := proper_trace_regulars_unbounded z wd reg fwf.2.1 read c cd
  have bθ := bc.elim (fun e => e.symm ▸ cθ) (fun lt => rt.1.1.transitive c cθ b lt)
  have εθ := εc.elim (fun e => e.symm ▸ cθ) (fun lt => rt.1.1.transitive c cθ ε lt)
  obtain ⟨_,tails⟩ := trace_filter_contains z wd reg read
  obtain ⟨T,tf,tr⟩ := tails θ θδ
  obtain ⟨H,hf,hb,ht⟩ := fwf.1.2.2.2 B T BF tf
  obtain ⟨a,ah,na⟩ : ∃ a, M.mem a H ∧ ¬ M.mem a A := by
    apply Classical.byContradiction
    intro none
    exact nA (fwf.1.2.2.1 H A hf (fun a ah => Classical.byContradiction (fun n => none ⟨a,ah,n⟩))
      (fun a aa => ((hA a).mp aa).1))
  obtain ⟨ad,r,θr,cf⟩ := (tr a).mp (ht a ah)
  have er := cf.1.1.transitive θ θr ε εθ
  obtain ⟨s,os,sr,readS⟩ := regular_sup_exists z cf.1.1
  have bs := (readS b).mpr ⟨θ,θr,rt,bθ⟩
  have es := (readS ε).mpr ⟨θ,θr,rt,εθ⟩
  have ls := regular_sup_limit z os readS ⟨ε,es⟩
  obtain ⟨q,cfs⟩ := ZF.cofinality_exists_l J z ls
  have qe : q=ε ∨ M.mem q ε := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cfs.1.1 oe with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exact (na ((hA a).mpr ⟨ad,s,r,q,cf,er,readS,cfs,gt⟩)).elim
  have ns : ¬ M.IsRegularCardinal J s := fun rs => by
    have e := cfs.eq rs
    exact qe.elim (fun eq => KP.mem_irrefl_d (ZF.modelsKP z) ε ((e.symm.trans eq) ▸ es))
      (fun lt => KP.mem_irrefl_d (ZF.modelsKP z) ε (oe.transitive s (e ▸ lt) ε es))
  have sR : M.mem s r := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) os cf.1.1 with eq | lt | gt
    · exact (ns (eq.symm ▸ cf.isRegularCardinal z J)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) r (sr r gt)).elim
  refine ⟨a,r,s,q,hb a ah,cf,readS,regular_sup_isCardinal z os readS,sR,bs,es,cfs,qe,ns,?_⟩
  intro t tr rt
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rt.1.1 os with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) s ((readS s).mpr ⟨t,tr,rt,gt⟩)).elim

#print axioms trace_small_cofinality_regular_gap_unbounded
end Goldberg.Internal
