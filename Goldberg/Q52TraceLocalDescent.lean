import Goldberg.Q52TraceProperness

/-! Local strict Ketonen descent for trace filters. A genuinely
unbounded actual regular-valued map strictly below the cofinality
at the large points would produce a proper fully well-founded
local filter table and force the original trace filter below itself.
The local filter is canonical, so no family of choices of ultrafilters
is used. -/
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
set_predicate Q52LocalCofFilter / q52LocalCofFilter_m[𝒞] (δ a θ F) in M using I :=
  ⟪∀ X, X ∈ F ↔ X ⊆ δ ∧ ∃ C, Oc_club_d(a,C) ∧ ∀ x ∈ C, isCof(θ,x) → x ∈ X⟫
private set_predicate LocalCofRow / localCofRow_m[𝒞] (a θ f i B) in M using I :=
  ⟪∃ X, rd_entry0_sat_l(i,X,f) ∧ ∀ x, x ∈ B ↔ x ∈ a ∧ (isCof(θ,x) → x ∈ X)⟫
end

/-- Canonical ordinary-club filter at a limit ordinal, restricted
to a single genuine cofinality stratum θ<cf(a), viewed as a filter
on the full original carrier δ. It is proper and ε-complete
whenever ε is ASC and below cf(a). -/
theorem local_cofinality_filter_complete
    {ω ε δ a r θ : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal ε) (we : M.mem ω ε)
    (asc : AlmostSupercompactLimit z ω ε)
    (od : M.IsOrdinal δ) (ad : M.mem a δ)
    (cf : M.IsCofinality J r a) (er : M.mem ε r) (rt : M.IsRegularCardinal J θ) (tr : M.mem θ r) :
    ∃ F, Q52LocalCofFilter J δ a θ F ∧ IsFilter_d (ℳ := M) δ F ∧ Proper_d F ∧
      OrdComplete z ε F ∧ M.mem a F := by
  have rr := cf.isRegularCardinal z J
  obtain ⟨g,hg⟩ := cf.hasCofinalSequence
  have la := hg.isLimitOrdinal
  have wr := rr.1.1.transitive ε er ω we
  have wa : M.mem ω a := (cf.minimal (la.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq ▸ wr) (fun ra => la.1.transitive r ra ω wr)
  obtainₛ P,pP := ⟪𝒫(δ)⟫
  obtainₛ F,fF := ⟪X ∈ P | ∃ C, Oc_club_d(a,C) ∧ ∀ x ∈ C, isCof(θ,x) → x ∈ X⟫ using J
  have read : Q52LocalCofFilter J δ a θ F := fun X => (fF X).trans
    ⟨fun ⟨xp,h⟩ => ⟨(pP X).mp xp,h⟩,fun ⟨xd,h⟩ => ⟨(pP X).mpr xd,h⟩⟩
  obtain ⟨C,cc,_⟩ := oc_tail_club_l (ZF.modelsKP z) la wa
  have af : M.mem a F := (read a).mpr ⟨od.transitive a ad,C,cc,fun x xc _ => cc.1.1 x xc⟩
  refine ⟨F,read,⟨fun X xf => ((read X).mp xf).1,
    (read δ).mpr ⟨fun _ h => h,C,cc,fun x xc _ => od.transitive a ad x (cc.1.1 x xc)⟩,?_,?_⟩,
    ?_,?_,af⟩
  · intro X Y xf xy yd
    obtain ⟨_,C,cc,hC⟩ := (read X).mp xf
    exact (read Y).mpr ⟨yd,C,cc,fun x xc cfθ => xy x (hC x xc cfθ)⟩
  · intro X Y xf yf
    obtain ⟨xd,C,cc,hC⟩ := (read X).mp xf
    obtain ⟨_,D,dc,hD⟩ := (read Y).mp yf
    obtain ⟨E,ec,hE⟩ := club_intersection_at_uncountable_cf z hw wr cf cc dc
    obtainₛ B,hB := ⟪x ∈ X | x ∈ Y⟫
    exact ⟨B,(read B).mpr ⟨fun x xb => xd x ((hB x).mp xb).1,E,ec,fun x xe cfθ =>
      (hB x).mpr ⟨hC x ((hE x).mp xe).1 cfθ,hD x ((hE x).mp xe).2 cfθ⟩⟩,
      fun x xb => ((hB x).mp xb).1,fun x xb => ((hB x).mp xb).2⟩
  · intro X xf
    obtain ⟨_,C,cc,hC⟩ := (read X).mp xf
    obtain ⟨x,xc,cfx⟩ := club_hits_smaller_cofinality z rt cf tr cc
    exact ⟨x,hC x xc cfx⟩
  · intro γ f γε ff
    obtainₛ Q,pQ := ⟪𝒫(a)⟫
    obtainₛ m,mf,mr := ⟪i ∈ γ ↦ B ∈ Q | LocalCofRow(a,θ,f,i,B)⟫ using J
    case total =>
      intro i ig
      obtain ⟨X,_,ix⟩ := ff.2.2 i ig
      obtainₛ B,bB := ⟪x ∈ a | isCof(θ,x) → x ∈ X⟫ using J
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
    have pos (i B : M.Domain) (ib : M.PairMember J i B m) :
        ∃ C, Oc_club_d a C ∧ M.MemberSubset C B := by
      obtain ⟨X,ix,br⟩ := ((mr i B).mp ib).2
      obtain ⟨_,C,cc,hC⟩ := (read X).mp (ff.output_mem_of_pairMember ix)
      exact ⟨C,cc,fun x xc => (br x).mpr ⟨cc.1.1 x xc,hC x xc⟩⟩
    obtain ⟨C,cc,all⟩ := ordinaryClub_etaComplete_of_asc z hw oe we asc cf
      (rr.1.1.transitive ε er) pQ γε mf pos
    obtainₛ X,xX := ⟪x ∈ C | isCof(θ,x)⟫ using J
    refine ⟨X,(read X).mpr ⟨fun x xx => od.transitive a ad x (cc.1.1 x ((xX x).mp xx).1),
      C,cc,fun x xc cfθ => (xX x).mpr ⟨xc,cfθ⟩⟩,fun i B ig ib x xx => ?_⟩
    obtain ⟨T,_,it⟩ := mf.2.2 i ig
    obtain ⟨Y,iy,tr⟩ := ((mr i T).mp it).2
    obtain rfl := ff.1.2 i B Y ib iy
    exact ((tr x).mp (all i T it x ((xX x).mp xx).1)).2 ((xX x).mp xx).2

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate TraceLocalRow / traceLocalRow_m[𝒞] (δ f a D) in M using I :=
  ⟪∃ θ, rd_entry0_sat_l(a,θ,f) ∧ Q52LocalCofFilter(δ,a,θ,D)⟫
end

/-- No actual unbounded map into regular cardinals below the original
cofinalities can exist on a large set for a fully well-founded
trace filter at the high ASC threshold. This is a true strict
Ketonen self-descent, not a pushforward that loses the traces. -/
theorem trace_no_unbounded_lower_regular_map
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F A f, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ F →
        M.mem A F → M.IsSetFunctionFromTo J f A δ →
        (∀ a θ, M.PairMember J a θ f → M.IsRegularCardinal J θ ∧
          ∃ r, M.IsCofinality J r a ∧ M.mem ε r ∧ M.mem θ r) →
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
  have row (a : M.Domain) (aa : M.mem a A) : ∃ D, TraceLocalRow J δ f a D ∧
      KetWfFilter (M := M) δ D ∧ M.mem a D := by
    obtain ⟨θ,_,aθ⟩ := fn.2.2 a aa
    obtain ⟨rt,r,cf,er,tr⟩ := hlocal a θ aθ
    obtain ⟨D,dr,df,dp,dc,ad⟩ := local_cofinality_filter_complete z hw oe we asc od
      (fwf.1.1 A AF a aa) cf er rt tr
    obtain ⟨U,ul,du⟩ := extensions D df dp dc
    have dWF : KetWfFilter (M := M) δ D := by
      refine ⟨df,dp,fun ξ oξ => (ketReducedWf_iff z).mpr ?_⟩
      intro S sf ne
      obtain ⟨v,vs,min⟩ := (all U ul).2.2 ξ oξ S sf ne
      exact ⟨v,vs,fun g gs ⟨B,bd,br⟩ => min g gs ⟨B,du B bd,br⟩⟩
    exact ⟨D,⟨θ,aθ,dr⟩,dWF,ad⟩
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ D ∈ K | TraceLocalRow(δ,f,a,D) ∧ a ∈ D ∧ D ∈ K⟫ using J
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
    exact ⟨D,ah,(dr X).mpr ⟨xd,T,tc,fun x xt cfθ => base x ((tT x).mp xt).1 ⟨θ,bθ,cfθ⟩⟩⟩
  obtainₛ S,sS := ⟪{F,F}⟫
  have sk : M.MemberSubset S K := fun U us => ((sS U).mp us).elim
    (fun eq => eq.symm ▸ (allK F).mpr fwf) (fun eq => eq.symm ▸ (allK F).mpr fwf)
  obtain ⟨U,us,min⟩ := ketonen_minimal_in_set z od allK sk ⟨F,(sS F).mpr (.inl rfl)⟩
  have eq : U = F := ((sS U).mp us).elim id id
  subst U
  exact min F us lt

#print axioms local_cofinality_filter_complete
#print axioms trace_no_unbounded_lower_regular_map
end Goldberg.Internal
