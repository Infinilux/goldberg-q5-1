import Goldberg.Q52MinimalEomega

/-! A nonattained supremum of club-rounding ranks, when strictly
below the identity rank, itself yields an actual stationary
ultrafilter strictly below the original atom in the Ketonen order.
Its measured cofinality is not asserted to be omega. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private theorem cut_rank_below_mod
    {D μ U S R r θ f g a b : M.Domain}
    (om : M.IsOrdinal μ) (ul : Maximal_d (ℳ := M) D U)
    (chart : RpReducedChart J D μ U S R r θ)
    (fa : M.PairMember J f a r) (gb : M.PairMember J g b r) (lt : M.mem a b) :
    BelowMod (M := M) U f g := by
  let kp := ZF.modelsKP z
  let fr := fn0_function_l kp chart.2.2.2.1
  let ff := fn0_function_l kp ((chart.1 f).mp (fr.input_mem_of_pairMember fa))
  let gf := fn0_function_l kp ((chart.1 g).mp (fr.input_mem_of_pairMember gb))
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ A,ar := ⟪x ∈ D | ∃ y v, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,v,g) ∧ y ∈ v⟫
  obtainₛ B,br := ⟪x ∈ D | x ∉ A⟫
  rcases maximal_decides_d kp pow ul (fun x xa => ((ar x).mp xa).1) br with AU | BU
  · exact ⟨A,AU,fun x xa => ((ar x).mp xa).2⟩
  have le : b = a ∨ M.mem b a :=
    rank_le_of_large_pointwise_le z om ul chart gb fa BU (by
      intro x xb
      have xd := ((br x).mp xb).1
      obtain ⟨y,yμ,xy⟩ := ff.2.2 x xd
      obtain ⟨v,vμ,xv⟩ := gf.2.2 x xd
      refine ⟨v,y,xv,xy,?_⟩
      rcases om.compare_eq_l z.1 vμ yμ with eq | vy | yv
      · exact .inl eq
      · exact .inr vy
      · exact ((((br x).mp xb).2 ((ar x).mpr ⟨xd,y,v,xy,xv,yv⟩))).elim)
  rcases le with eq | ba
  · exact (KP.mem_irrefl_d kp a (eq ▸ lt)).elim
  · have oa := chart.2.2.1.mem (fr.output_mem_of_pairMember fa)
    exact (KP.mem_irrefl_d kp a (oa.transitive b ba a lt)).elim

set_predicate ClubCutUpper / clubCutUpper_m (C h a b) in M :=
  ⟪∀ v ∈ C, ∀ u, rd_entry0_sat_l(a,u,h) → v ∈ u → (v = b ∨ v ∈ b)⟫

set_predicate ClubCutLeast / clubCutLeast_m (μ C h a b) in M :=
  ⟪b ∈ μ ∧ ClubCutUpper(C,h,a,b) ∧ ∀ c ∈ b, ¬ ClubCutUpper(C,h,a,c)⟫

private theorem club_cut_graph_exists {μ C h : M.Domain}
    (om : M.IsOrdinal μ) (hf : M.IsSetFunctionFromTo J h μ μ) :
    ∃ p, M.IsSetFunctionFromTo J p μ μ ∧
      ∀ a b, M.PairMember J a b p → ClubCutLeast (M := M) μ C h a b := by
  let kp := ZF.modelsKP z
  obtainₛ p,pf,pr := ⟪a ∈ μ ↦ b ∈ μ | ClubCutLeast(μ,C,h,a,b)⟫ using J
  case total =>
    intro a am
    obtain ⟨u,um,au⟩ := hf.2.2 a am
    have up : ClubCutUpper (M := M) C h a u := fun v _ w aw vw =>
      .inr ((hf.1.2 a w u aw au) ▸ vw)
    obtainₛ B,br := ⟪b ∈ μ | ClubCutUpper(C,h,a,b)⟫ using J
    obtain ⟨b,bB,min⟩ := om.least_eq_l z.1 (fun c cb => ((br c).mp cb).1)
      ⟨u,(br u).mpr ⟨um,up⟩⟩
    have bm := ((br b).mp bB).1
    refine ⟨b,bm,((br b).mp bB).2,fun c cb hc => ?_⟩
    rcases min c ((br c).mpr ⟨om.transitive b bm c cb,hc⟩) with eq | bc
    · exact KP.mem_irrefl_d kp b (eq ▸ cb)
    · exact KP.mem_irrefl_d kp b ((om.mem bm).transitive c cb b bc)
  case unique =>
    intro a _ b c hb hc
    rcases om.compare_eq_l z.1 hb.1 hc.1 with eq | bc | cb
    · exact eq
    · exact (hc.2.2 b bc hb.2.1).elim
    · exact (hb.2.2 c cb hc.2.1).elim
  case bound =>
    intro a b am hb
    exact hb.1
  exact ⟨p,pf,fun a b ab => ((pr a b).mp ab).2⟩


/-- The strict supremum cut of all club-rounding ranks yields a
stationary predecessor on the very same ordinal. No claim about
the predecessor's cofinality stratum or its normality is made. -/
theorem club_rounding_strict_cut_stationary_predecessor
    {ω μ K E U f zero T R r θ ξ I k : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal J μ) (zm : M.mem zero μ)
    (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) μ V) (UK : M.mem U K)
    (ul : Maximal_d (ℳ := M) μ U) (complete : OrdComplete z μ U)
    (clubs : ∀ C, Oc_club_d μ C → M.mem C U)
    (Edef : ∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a) (EU : M.mem E U)
    (ff : M.IsSetFunctionFromTo J f μ μ)
    (rf : ∀ a y, M.mem a E → M.PairMember J a y f → M.mem y a)
    (chart : RpReducedChart J μ μ U T R r θ)
    (idread : ∀ a b, M.PairMember J a b I ↔ M.mem a μ ∧ a = b)
    (idrank : M.PairMember J I k r) (cut : M.mem ξ k)
    (upper : ∀ C t, Oc_club_d μ C → RoundRank (M := M) μ E C f zero r t → M.mem t ξ)
    (cofinal : ∀ b, M.mem b ξ → ∃ C t, Oc_club_d μ C ∧
      RoundRank (M := M) μ E C f zero r t ∧ M.mem b t) :
    ∃ h W, M.PairMember J h ξ r ∧ Fi_push_d J μ h U W ∧
      M.mem W K ∧ Maximal_d (ℳ := M) μ W ∧ OrdComplete z μ W ∧
      (∀ C, Oc_club_d μ C → M.mem C W) ∧ KetLt (M := M) K W U := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have fr := fn0_function_l kp chart.2.2.2.1
  have oθ := chart.2.2.1
  have ξθ := oθ.transitive k (fr.output_mem_of_pairMember idrank) ξ cut
  obtain ⟨h,hT,hrank⟩ := chart.2.2.2.2.1 ξ ξθ
  have hf := fn0_function_l kp ((chart.1 h).mp hT)
  obtain ⟨W,push,wu⟩ := fi_push_ultra_l J z hf ul
  have wc := push_ordinal_complete z hf push ul.1 complete
  have wwf : KetWfFilter (M := M) μ W := ⟨wu.1,wu.2.1,fun ν oν =>
    (ketReducedWf_iff z).mpr (push_reduced_wellfounded z hf push
      ((ketReducedWf_iff z).mp (((allK U).mp UK).2.2 ν oν)))⟩
  have hbelow := cut_rank_below_mod z om ul chart hrank idrank cut
  have wclub : ∀ C, Oc_club_d μ C → M.mem C W := by
    intro D dc
    apply Classical.byContradiction
    intro notD
    obtain ⟨P,pr⟩ := YesMetaZFC.SetTheory.Combinatorics.fe_pull_exists_l J z hf D
    have pm : M.MemberSubset P μ := fun a aP => by
      obtain ⟨y,_,ay⟩ := (pr a).mp aP
      exact hf.input_mem_of_pairMember ay
    have nPU : ¬ M.mem P U := fun PU => notD ((push D).mpr ⟨dc.1.1,P,PU,pr⟩)
    obtainₛ B,br := ⟪a ∈ μ | a ∉ P⟫
    obtainₛ Pow,pow := ⟪𝒫(μ)⟫
    have BU : M.mem B U := (maximal_decides_d kp pow ul pm br).resolve_left nPU
    have badval a u (aB : M.mem a B) (au : M.PairMember J a u h) : ¬ M.mem u D :=
      fun ud => ((br a).mp aB).2 ((pr a).mpr ⟨u,ud,au⟩)
    obtain ⟨p,pf,least⟩ := club_cut_graph_exists z om hf (C:=D)
    obtain ⟨s,sθ,ps⟩ := fr.2.2 p ((chart.1 p).mpr (fn0_of_function_l kp pf))
    let self := oc_self_club_l reg.isLimitOrdinal
    obtain ⟨t,_,tr⟩ := round_rank_exists z om zm self.1.1 chart
    obtain ⟨g,rg,gt⟩ := tr
    have gh := cut_rank_below_mod z om ul chart gt hrank (upper μ t self ⟨g,rg,gt⟩)
    obtain ⟨A,AU,ag⟩ := gh
    obtain ⟨L,LU,lA,lB⟩ := ul.1.2.2.2 A B AU BU
    have ph : BelowMod (M := M) U p h := by
      refine ⟨L,LU,fun a al => ?_⟩
      obtain ⟨v,u,av,au,vu⟩ := ag a (lA a al)
      have um := hf.output_mem_of_pairMember au
      obtain ⟨b,bm,ab⟩ := pf.2.2 a (hf.input_mem_of_pairMember au)
      have miss := badval a u (lB a al) au
      have bound : ∃ c, M.mem c u ∧ ClubCutUpper (M := M) D h a c := by
        apply Classical.byContradiction
        intro no
        have un : ∀ c, M.mem c u → ∃ x, M.mem x u ∧ M.mem c x ∧ M.mem x D := by
          intro c cu
          apply Classical.byContradiction
          intro nx
          apply no
          refine ⟨c,cu,fun x xD w aw xw => ?_⟩
          have xu := (hf.1.2 a w u aw au) ▸ xw
          rcases (om.mem um).compare_eq_l z.1 xu cu with eq | xc | cx
          · exact .inl (fun _ => eq ▸ Iff.rfl)
          · exact .inr xc
          · exact (nx ⟨x,xu,cx,xD⟩).elim
        obtain ⟨x,xu,_,xD⟩ := un v vu
        exact miss (dc.1.2 u um ⟨⟨x,xu,xD⟩,un⟩)
      obtain ⟨c,cu,cbound⟩ := bound
      have cm := om.transitive u um c cu
      have bb : b = c ∨ M.mem b c := by
        rcases om.compare_eq_l z.1 bm cm with eq | bc | cb
        · exact .inl eq
        · exact .inr bc
        · exact ((least a b ab).2.2 c cb cbound).elim
      exact ⟨b,u,ab,au,bb.elim (fun e => e.symm ▸ cu) (fun bc => (om.mem um).transitive c cu b bc)⟩
    have sx := rp_chart_rank_below z chart ps hrank ph
    obtain ⟨C,t,cc,ctr,st⟩ := cofinal s sx
    obtain ⟨Q,qc,qr⟩ := oc_inter_club_l J z hw wm reg cc dc
    have qC : M.MemberSubset Q C := fun a aq => ((qr a).mp aq).1
    have qD : M.MemberSubset Q D := fun a aq => ((qr a).mp aq).2
    obtain ⟨v,_,vr⟩ := round_rank_exists z om zm qc.1.1 chart
    have tv := round_rank_monotone z hw wm reg ul clubs Edef EU cc qc qC ff rf chart ctr vr
    obtain ⟨j,rj,jv⟩ := vr
    have jh := cut_rank_below_mod z om ul chart jv hrank (upper Q v qc ⟨j,rj,jv⟩)
    obtain ⟨A,AU,aj⟩ := jh
    obtain ⟨B,BU,cand⟩ := round_graph_candidates_large z hw wm reg ul clubs Edef EU qc ff rf rj
    obtain ⟨L,LU,lA,lB⟩ := ul.1.2.2.2 A B AU BU
    have vs := rank_le_of_large_pointwise_le z om ul chart jv ps LU (by
      intro a al
      obtain ⟨w,u,aw,au,wu⟩ := aj a (lA a al)
      obtain ⟨b,_,ab⟩ := pf.2.2 a (hf.input_mem_of_pairMember au)
      have cmp := (least a b ab).2.1 w (qD w (cand a (lB a al) w aw).1) u au wu
      exact ⟨w,b,aw,ab,cmp.elim (fun e => .inl (z.1.eq_of_same_members w b e)) Or.inr⟩)
    have ts : t = s ∨ M.mem t s := by
      rcases tv with eq | lt
      · exact eq ▸ vs
      · rcases vs with eq | le
        · exact .inr (eq ▸ lt)
        · exact .inr ((oθ.mem sθ).transitive v le t lt)
    rcases ts with eq | ts
    · exact KP.mem_irrefl_d kp s (eq ▸ st)
    · exact KP.mem_irrefl_d kp s ((oθ.mem sθ).transitive t ts s st)
  obtain ⟨A,AU,ar⟩ := hbelow
  have down a y (aa : M.mem a A) (ay : M.PairMember J a y h) : M.mem y a := by
    obtain ⟨v,w,av,aw,vw⟩ := ar a aa
    exact hf.1.2 a v y av ay ▸ ((idread a w).mp aw).2.symm ▸ vw
  exact ⟨h,W,hrank,push,(allK W).mpr wwf,wu,wc,wclub,
    regressive_push_strict_ketonen z om allK ul hf push AU down⟩


/-- A normal ultrafilter has no nonidentity ordinal pushforward
on the same ordinal that still contains every ordinary club. -/
theorem normal_club_preserving_push_identity
    {ω μ V W l : M.Domain} (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal J μ)
    (vu : Maximal_d (ℳ := M) μ V) (normal : OrdNormal z μ V)
    (vclub : ∀ C, Oc_club_d μ C → M.mem C V)
    (lf : M.IsSetFunctionFromTo J l μ μ) (lp : Fi_push_d J μ l V W)
    (wclub : ∀ C, Oc_club_d μ C → M.mem C W) :
    ∃ A, M.mem A V ∧ ∀ a y, M.mem a A → M.PairMember J a y l → a = y := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  obtainₛ P,pow := ⟪𝒫(μ)⟫
  obtainₛ B,br := ⟪a ∈ μ | ∃ y ∈ a, rd_entry0_sat_l(a,y,l)⟫
  obtainₛ N,nr := ⟪a ∈ μ | a ∉ B⟫
  have nv : M.mem N V := by
    rcases maximal_decides_d kp pow vu (fun a ab => ((br a).mp ab).1) nr with BV | NV
    · exfalso
      obtainₛ g,gf,gr := ⟪a ∈ B ↦ y ∈ μ | rd_entry0_sat_l(a,y,l)⟫
      case total =>
        intro a ab
        obtain ⟨y,_,ay⟩ := lf.2.2 a ((br a).mp ab).1
        exact ⟨y,ay⟩
      case unique =>
        intro a _ y v ay av
        exact lf.1.2 a y v ay av
      case bound =>
        intro a y _ ay
        exact lf.output_mem_of_pairMember ay
      obtain ⟨b,F,bμ,FV,cn⟩ := normal B g BV gf (by
        intro a y ab ay
        obtain ⟨_,k,ka,ak⟩ := (br a).mp ab
        exact (lf.1.2 a k y ak ((gr a y).mp ay).2) ▸ ka)
      obtain ⟨C,cc,cr⟩ := oc_tail_club_l kp reg.isLimitOrdinal bμ
      obtain ⟨_,L,LV,lr⟩ := (lp C).mp (wclub C cc)
      obtain ⟨A,AV,aF,aL⟩ := vu.1.2.2.2 F L FV LV
      obtain ⟨a,aa⟩ := vu.2.1 A AV
      obtain ⟨v,vC,av⟩ := (lr a).mp (aL a aa)
      have ab := ((gr a b).mp (cn a (aF a aa)).2).2
      have eq := lf.1.2 a v b av ab
      exact KP.mem_irrefl_d kp b (eq ▸ ((cr v).mp vC).2)
    · exact NV
  obtainₛ E,er := ⟪a ∈ μ | rd_entry0_sat_l(a,a,l)⟫
  obtainₛ X,xr := ⟪a ∈ μ | a ∉ E⟫
  rcases maximal_decides_d kp pow vu (fun a ae => ((er a).mp ae).1) xr with EV | XV
  · exact ⟨E,EV,fun a y ae ay => lf.1.2 a a y ((er a).mp ae).2 ay⟩
  · exfalso
    obtain ⟨C,cc,cr⟩ := oc_fn_club_l J z hw wm reg (fn0_of_function_l kp lf)
    obtain ⟨_,L,LV,lr⟩ := (lp C).mp (wclub C cc)
    obtain ⟨A,AV,aN,aX⟩ := vu.1.2.2.2 N X nv XV
    obtain ⟨B,BV,bA,bC⟩ := vu.1.2.2.2 A C AV (vclub C cc)
    obtain ⟨D,DV,dB,dL⟩ := vu.1.2.2.2 B L BV LV
    obtain ⟨a,ad⟩ := vu.2.1 D DV
    obtain ⟨y,yC,ay⟩ := (lr a).mp (dL a ad)
    have aμ := vu.1.1 D DV a ad
    have yμ := lf.output_mem_of_pairMember ay
    rcases om.compare_eq_l z.1 aμ yμ with eq | aylt | yalt
    · exact ((xr a).mp (aX a (bA a (dB a ad)))).2
        ((er a).mpr ⟨aμ,eq.symm ▸ ay⟩)
    · exact KP.mem_irrefl_d kp y (((cr y).mp yC).2.2 a y aylt ay)
    · exact ((nr a).mp (aN a (bA a (dB a ad)))).2
        ((br a).mpr ⟨aμ,y,yalt,ay⟩)

/-- A genuinely higher stationary seed cannot be an ordinal-function
image of a normalizing seed in the same source reduced product.
In particular this applies to a strict stationary rounding cut. -/
theorem stationary_higher_seed_outside_normal_factor
    {ω μ U V W f h l : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal J μ)
    (ul : Maximal_d (ℳ := M) μ U) (vu : Maximal_d (ℳ := M) μ V)
    (normal : OrdNormal z μ V) (vclub : ∀ C, Oc_club_d μ C → M.mem C V)
    (ff : M.IsSetFunctionFromTo J f μ μ) (hf : M.IsSetFunctionFromTo J h μ μ)
    (lf : M.IsSetFunctionFromTo J l μ μ)
    (fp : Fi_push_d J μ f U V) (hp : Fi_push_d J μ h U W)
    (wclub : ∀ C, Oc_club_d μ C → M.mem C W)
    (higher : BelowMod (M := M) U f h) :
    ¬ RpComposeMod (M := M) U f l h := by
  intro comp
  obtain ⟨A,AU,ar⟩ := comp
  obtain ⟨Z,lp,_⟩ := fi_push_ultra_l J z lf vu
  have zclub : ∀ C, Oc_club_d μ C → M.mem C Z := by
    intro C cc
    obtain ⟨_,B,BU,br⟩ := (hp C).mp (wclub C cc)
    obtain ⟨P,pr⟩ := YesMetaZFC.SetTheory.Combinatorics.fe_pull_exists_l J z lf C
    obtain ⟨Q,qr⟩ := YesMetaZFC.SetTheory.Combinatorics.fe_pull_exists_l J z ff P
    obtain ⟨L,LU,lA,lB⟩ := ul.1.2.2.2 A B AU BU
    have QU : M.mem Q U := ul.1.2.2.1 L Q LU (by
      intro a al
      obtain ⟨u,v,au,uv,av⟩ := ar a (lA a al)
      obtain ⟨w,wC,aw⟩ := (br a).mp (lB a al)
      have vc := (hf.1.2 a w v aw av) ▸ wC
      exact (qr a).mpr ⟨u,(pr u).mpr ⟨v,vc,uv⟩,au⟩)
      (fun a aq => by obtain ⟨u,_,au⟩ := (qr a).mp aq; exact ff.input_mem_of_pairMember au)
    have pv : M.mem P V := (fp P).mpr
      ⟨fun u up => by obtain ⟨v,_,uv⟩ := (pr u).mp up; exact lf.input_mem_of_pairMember uv,Q,QU,qr⟩
    exact (lp C).mpr ⟨cc.1.1,P,pv,pr⟩
  obtain ⟨B,BV,br⟩ := normal_club_preserving_push_identity z hw wm reg vu normal vclub lf lp zclub
  obtain ⟨_,C,CU,cr⟩ := (fp B).mp BV
  obtain ⟨D,DU,dr⟩ := higher
  obtain ⟨L,LU,lA,lC⟩ := ul.1.2.2.2 A C AU CU
  obtain ⟨P,PU,pL,pD⟩ := ul.1.2.2.2 L D LU DU
  obtain ⟨a,ap⟩ := ul.2.1 P PU
  obtain ⟨u,v,au,uv,av⟩ := ar a (lA a (pL a ap))
  obtain ⟨w,wB,aw⟩ := (cr a).mp (lC a (pL a ap))
  have uw := ff.1.2 a u w au aw
  have eq := br u v (uw.symm ▸ wB) uv
  obtain ⟨x,y,ax,ay,xy⟩ := dr a (pD a ap)
  have xu := ff.1.2 a x u ax au
  have yv := hf.1.2 a y v ay av
  have uvlt : M.mem u v := xu ▸ yv ▸ xy
  exact KP.mem_irrefl_d (ZF.modelsKP z) u (eq.symm ▸ uvlt)

#print axioms club_rounding_strict_cut_stationary_predecessor
#print axioms normal_club_preserving_push_identity
#print axioms stationary_higher_seed_outside_normal_factor
end Goldberg.Internal

