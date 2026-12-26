import Goldberg.Q52GapPushforward
import Goldberg.Q52TraceMeasuredCofinality

/-! Variable cofinality in the original exact trace filter. We need no
table selecting a measure on each cofinality: a single existential row
witness suffices to verify the canonical local tail filter. -/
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
private set_predicate CanonicalLocalTraceRow / canonicalLocalTraceRow_m[𝒞] (δ a T) in M using I :=
  ⟪∃ r s, isCof(r,a) ∧ Q52RegularSup(r,s) ∧ Q52LocalTailFilter(δ,a,s,T)⟫
set_predicate Q52MeasuredCof / q52MeasuredCof_m[𝒞] (ω q) in M using I :=
  ⟪ω ∈ q ∧ Formula.satisfies_isRegularCardinal_iff(q) ∧
    ∃ D, KetWfFilter(q,D) ∧ maximal_sat_d(q,D) ∧
      ∀ C, Oc_club_d(q,C) → C ∈ D⟫
set_predicate Q52LocalGoodCof / q52LocalGoodCof_m[𝒞] (ω ε a) in M using I :=
  ⟪∃ r s q, isCof(r,a) ∧ ε ∈ r ∧ Q52RegularSup(r,s) ∧
    isCof(q,s) ∧ (ε ∈ q ∨ Q52MeasuredCof(ω,q))⟫
end

/-- A large support of canonical fully well-founded local tail filters
would force the original F strictly below itself. Each local proof may
use unrelated existential witnesses; only the canonical filters are
assembled into the actual row graph. -/
theorem trace_no_large_canonical_tail_rows
    {ω δ F A : M.Domain} (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Q52ExactTraceFilter J δ F)
    (fwf : KetWfFilter (M := M) δ F)
    (row : ∀ a, M.mem a A → ∃ r s T, M.IsCofinality J r a ∧
      Q52RegularSup J r s ∧ Q52LocalTailFilter J δ a s T ∧
      KetWfFilter (M := M) δ T ∧ M.mem a T) :
    ¬ M.mem A F := by
  intro AF
  have od := reg.1.1
  obtain ⟨K,allK⟩ := ketonen_filter_space z δ
  obtainₛ (point) h,hf,hr := ⟪a ∈ A ↦ T ∈ K | CanonicalLocalTraceRow(δ,a,T) ∧ a ∈ T ∧ T ∈ K⟫ using J
  case total =>
    intro a aa
    obtain ⟨r,s,T,cf,rs,tr,tw,at'⟩ := row a aa
    exact ⟨T,⟨r,s,cf,rs,tr⟩,at',(allK T).mpr tw⟩
  case unique =>
    intro a _ T V t v
    obtain ⟨⟨r,s,cf,sr,tr⟩,_,_⟩ := t
    obtain ⟨⟨r',s',cf',sr',tr'⟩,_,_⟩ := v
    obtain rfl := cf.eq cf'
    obtain rfl := z.1.eq_of_same_members s s' (fun x => (sr x).trans (sr' x).symm)
    exact z.1.eq_of_same_members T V (fun X => (tr X).trans (tr' X).symm)
  have lt : KetLt (M := M) K F F := by
    refine ⟨A,h,AF,fn0_of_function_l (ZF.modelsKP z) hf,
      (fun a _ T _ ah => ((hr a T).mp ah).2.2.1),?_⟩
    intro X XF
    obtain ⟨xd,b,bd,C,cc,base⟩ := (read X).mp XF
    obtain ⟨θ,θδ,bθ,rt⟩ := proper_trace_regulars_unbounded z wδ reg fwf.2.1 read b bd
    obtain ⟨clubs,tails⟩ := trace_filter_contains z wδ reg read
    obtain ⟨R,RF,rr⟩ := tails θ θδ
    obtain ⟨B,BF,ba,bR⟩ := fwf.1.2.2.2 A R AF RF
    obtain ⟨J₀,jc,jr⟩ := accumulation_club_of_unbounded_cf z hw wδ reg cc.1.1 cc.2
    obtain ⟨H,HF,ha,hJ⟩ := fwf.1.2.2.2 B J₀ BF (clubs J₀ jc)
    refine ⟨H,HF,fun a aa => ?_⟩
    obtain ⟨T,_,ah⟩ := hf.2.2 a (ba a (ha a aa))
    obtain ⟨r,s,cf,sr,tr⟩ := ((hr a T).mp ah).2.1
    obtain ⟨_,r',θr,cf'⟩ := (rr a).mp (bR a (ha a aa))
    obtain rfl := cf.eq cf'
    have bs := (sr b).mpr ⟨θ,θr,rt,bθ⟩
    obtain ⟨ad,acc⟩ := (jr a).mp (hJ a aa)
    obtainₛ L,lL := ⟪x ∈ C | x ∈ a⟫
    have lc : Oc_club_d a L := ⟨⟨fun x xl => ((lL x).mp xl).2,fun v va av => by
      have vc := cc.1.2 v (od.transitive a ad v va) ⟨
        av.1.imp (fun x h => ⟨h.1,((lL x).mp h.2).1⟩),
        fun u uv => (av.2 u uv).imp (fun x h => ⟨h.1,h.2.1,((lL x).mp h.2.2).1⟩)⟩
      exact (lL v).mpr ⟨vc,va⟩⟩,
      fun v va => by
        obtain ⟨x,xa,vx,xc⟩ := acc.2 v va
        exact ⟨x,(lL x).mpr ⟨xc,xa⟩,vx⟩⟩
    exact ⟨T,ah,(tr X).mpr ⟨xd,b,bs,L,lc,fun x xl tail => base x ((lL x).mp xl).1 tail⟩⟩
  obtainₛ S,sS := ⟪{F,F}⟫
  have sk : M.MemberSubset S K := fun U us => ((sS U).mp us).elim
    (fun eq => eq.symm ▸ (allK F).mpr fwf) (fun eq => eq.symm ▸ (allK F).mpr fwf)
  obtain ⟨U,us,min⟩ := ketonen_minimal_in_set z od allK sk ⟨F,(sS F).mpr (.inl rfl)⟩
  have eq : U = F := ((sS U).mp us).elim id id
  subst U
  exact min F us lt

#print axioms trace_no_large_canonical_tail_rows

private theorem trace_local_tail_mono {b c x : M.Domain}
    (bc : b = c ∨ M.mem b c) (h : Q52TraceTail J c x) : Q52TraceTail J b x := by
  obtain ⟨k,ck,cf⟩ := h
  exact ⟨k,bc.elim (fun e => e.symm ▸ ck) (fun e => cf.1.1.transitive c ck b e),cf⟩

/-- Given any fully WF extension of all local bases, the canonical
truncated trace is fully WF. Only finite intersections are used,
not high completeness of the preceding regular supremum. -/
theorem canonical_tail_filter_of_measured_row
    {ω δ a r s q U : M.Domain} (hw : M.IsOmega ω)
    (od : M.IsOrdinal δ) (ad : M.mem a δ)
    (cf : M.IsCofinality J r a) (wr : M.mem ω r)
    (cs : M.IsCofinality J q s) (wq : M.mem ω q)
    (uwf : KetWfFilter (M := M) δ U)
    (contains : ∀ b X C, M.mem b s → M.MemberSubset X δ → Oc_club_d a C →
       (∀ x, M.mem x C → Q52TraceTail J b x → M.mem x X) → M.mem X U) :
    ∃ F, Q52LocalTailFilter J δ a s F ∧ KetWfFilter (M := M) δ F ∧ M.mem a F := by
  obtain ⟨g,hg⟩ := cf.hasCofinalSequence
  obtain ⟨t,ht⟩ := cs.hasCofinalSequence
  have la := hg.isLimitOrdinal
  have ls := ht.isLimitOrdinal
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
  have sub : M.MemberSubset F U := fun X XF => by
    obtain ⟨xd,b,bs,C,cc,hC⟩ := (read X).mp XF
    exact contains b X C bs xd cc hC
  refine ⟨F,read,⟨⟨fun X xf => ((read X).mp xf).1,
    (read δ).mpr ⟨fun _ h => h,ω,ws,C,cc,fun x xc _ => od.transitive a ad x (cc.1.1 x xc)⟩,?_,?_⟩,
    fun X XF => uwf.2.1 X (sub X XF),?_⟩,af⟩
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
      (hB x).mpr ⟨hC x ((hE x).mp xe).1 (trace_local_tail_mono z bm tail),
        hD x ((hE x).mp xe).2 (trace_local_tail_mono z cm tail)⟩⟩,
      fun x xb => ((hB x).mp xb).1,fun x xb => ((hB x).mp xb).2⟩
  · intro ξ oξ S sf ne
    obtain ⟨v,vs,min⟩ := uwf.2.2 ξ oξ S sf ne
    exact ⟨v,vs,fun g gs ⟨B,BF,br⟩ => min g gs ⟨B,sub B BF,br⟩⟩

/-- Remove both high-cofinality and pointwise measured-cofinality
branches, without choosing a measure as a function of q. The remaining
exception is unbounded in every original F-large set. -/
theorem trace_unmeasured_small_cofinality_gap_unbounded
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ F →
        ∀ b B, M.mem b δ → M.mem B F →
          ∃ a r s q, M.mem a B ∧ M.IsCofinality J r a ∧
            Q52RegularSup J r s ∧ M.IsCardinal J s ∧ M.mem s r ∧ M.mem b s ∧ M.mem ε s ∧
            M.IsCofinality J q s ∧ (q = ε ∨ M.mem q ε) ∧ ¬ M.IsRegularCardinal J s ∧
            ¬ Q52MeasuredCof J ω q ∧
            (∀ t, M.mem t r → M.IsRegularCardinal J t → t = s ∨ M.mem t s) := by
  obtain ⟨c,oc,lc,ext⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,ce,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb oc
  have le := oe.transitive c ce lam lc
  have we := oe.transitive lam le ω rb.2.1
  refine ⟨ε,oe,le,fun δ F reg εδ read fwf b B bd BF => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε εδ ω we
  obtain ⟨L,wo,τ,ν,ord,_,_,_,all,extensions⟩ := ext δ ε od wd oe ce
  have full (V : M.Domain) (vl : M.mem V L) :
      KetWfFilter (M := M) δ V ∧ Maximal_d (ℳ := M) δ V :=
    ⟨⟨(all V vl).1.1,(all V vl).1.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr ((all V vl).2.2 ξ oξ)⟩,
      (all V vl).1⟩
  obtainₛ A,hA := ⟪a ∈ δ | Q52LocalGoodCof(ω,ε,a)⟫ using J
  have nA : ¬ M.mem A F := trace_no_large_canonical_tail_rows z hw wd reg read fwf
    (fun a aa => by
      obtain ⟨ad,r,s,q,cf,er,sr,cs,good⟩ := (hA a).mp aa
      rcases good with hq | measured
      · obtain ⟨T,tr,tf,tp,tc,at'⟩ := local_tail_filter_complete z hw oe we asc od ad cf er cs hq
          (fun b bs => by obtain ⟨t,tr,rt,bt⟩ := (sr b).mp bs; exact ⟨t,rt,bt,tr⟩)
        obtain ⟨U,ul,tu⟩ := extensions T tf tp tc
        have dWF : KetWfFilter (M := M) δ T := ⟨tf,tp,fun ξ oξ S sf ne => by
          obtain ⟨v,vs,min⟩ := (full U ul).1.2.2 ξ oξ S sf ne
          exact ⟨v,vs,fun g gs ⟨B,BT,br⟩ => min g gs ⟨B,tu B BT,br⟩⟩⟩
        exact ⟨r,s,T,cf,sr,tr,dWF,at'⟩
      · obtain ⟨wq,rq,D,dw,du,clubs⟩ := measured
        obtain ⟨U,_,uwf,_,_,contains⟩ := measured_trace_row_exists z hw oe we asc od ad cf er sr cs wq dw du clubs ord full extensions
        obtain ⟨T,tr,tw,at'⟩ := canonical_tail_filter_of_measured_row z hw od ad cf
          (cf.1.1.transitive ε er ω we) cs wq uwf contains
        exact ⟨r,s,T,cf,sr,tr,tw,at'⟩)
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
    · exact (na ((hA a).mpr ⟨ad,r,s,q,cf,er,readS,cfs,.inl gt⟩)).elim
  have nm : ¬ Q52MeasuredCof J ω q := fun m => na ((hA a).mpr ⟨ad,r,s,q,cf,er,readS,cfs,.inr m⟩)
  have ns : ¬ M.IsRegularCardinal J s := fun rs => by
    have e := cfs.eq rs
    exact qe.elim (fun eq => KP.mem_irrefl_d (ZF.modelsKP z) ε ((e.symm.trans eq) ▸ es))
      (fun lt => KP.mem_irrefl_d (ZF.modelsKP z) ε (oe.transitive s (e ▸ lt) ε es))
  have sR : M.mem s r := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) os cf.1.1 with eq | lt | gt
    · exact (ns (eq.symm ▸ cf.isRegularCardinal z J)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) r (sr r gt)).elim
  refine ⟨a,r,s,q,hb a ah,cf,readS,regular_sup_isCardinal z os readS,sR,bs,es,cfs,qe,ns,nm,?_⟩
  intro t tr rt
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rt.1.1 os with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) s ((readS s).mpr ⟨t,tr,rt,gt⟩)).elim

#print axioms canonical_tail_filter_of_measured_row
#print axioms trace_unmeasured_small_cofinality_gap_unbounded
end Goldberg.Internal
