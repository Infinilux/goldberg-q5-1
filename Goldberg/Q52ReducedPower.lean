import Goldberg.Q52KetonenFixed

/-! Ordinal reduced powers and weak equivalence coding. Every quotient
index and every coding map in this file is a set of the same internal
ZF model. No selection of representatives is used. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate RpSameValue / rpSameValue_m (f x y) in M :=
  ⟪∃ a, rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(y,a,f)⟫

set_predicate RpWeakEq / rpWeakEq_m (W f g) in M :=
  ⟪∃ A ∈ W, ∀ x ∈ A, ∀ y ∈ A,
    (RpSameValue(f,x,y) ↔ RpSameValue(g,x,y))⟫

theorem rp_weak_eq_refl {D W f : M.Domain} (fil : IsFilter_d (ℳ := M) D W) :
    RpWeakEq (M := M) W f f := ⟨D,fil.2.1,fun _ _ _ _ => Iff.rfl⟩

theorem rp_weak_eq_symm {W f g : M.Domain} (h : RpWeakEq (M := M) W f g) :
    RpWeakEq (M := M) W g f := by
  obtain ⟨A,AW,c⟩ := h
  exact ⟨A,AW,fun x hx y hy => (c x hx y hy).symm⟩

theorem rp_weak_eq_trans {D W f g h : M.Domain}
    (fil : IsFilter_d (ℳ := M) D W)
    (fg : RpWeakEq (M := M) W f g) (gh : RpWeakEq (M := M) W g h) :
    RpWeakEq (M := M) W f h := by
  obtain ⟨A,AW,a⟩ := fg
  obtain ⟨B,BW,b⟩ := gh
  obtain ⟨C,CW,ca,cb⟩ := fil.2.2.2 A B AW BW
  exact ⟨C,CW,fun x xc y yc => (a x (ca x xc) y (ca y yc)).trans (b x (cb x xc) y (cb y yc))⟩

theorem rp_weak_eq_of_equalMod {D γ W f g : M.Domain}
    (ff : M.IsSetFunctionFromTo J f D γ) (gf : M.IsSetFunctionFromTo J g D γ)
    (eq : EqualMod (M := M) W f g) : RpWeakEq (M := M) W f g := by
  obtain ⟨A,AW,a⟩ := eq
  refine ⟨A,AW,fun x xa y ya => ?_⟩
  obtain ⟨u,xu,xug⟩ := a x xa
  obtain ⟨v,yv,yvg⟩ := a y ya
  constructor
  · rintro ⟨t,xt,yt⟩
    have e := (ff.1.2 x u t xu xt).trans (ff.1.2 y v t yv yt).symm
    exact ⟨u,xug,e.symm ▸ yvg⟩
  · rintro ⟨t,xt,yt⟩
    have e := (gf.1.2 x u t xug xt).trans (gf.1.2 y v t yvg yt).symm
    exact ⟨u,xu,e.symm ▸ yv⟩

private theorem rp_compare {D δ W f g : M.Domain}
    (od : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D δ) (gf : M.IsSetFunctionFromTo J g D δ) :
    BelowMod W f g ∨ EqualMod W f g ∨ BelowMod W g f := by
  let K := ZF.modelsKP z
  obtainₛ P,hP := ⟪𝒫(D)⟫
  obtainₛ A,hA := ⟪x ∈ D | ∃ y v, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,v,g) ∧ y ∈ v⟫
  obtainₛ C,hC := ⟪x ∈ D | x ∉ A⟫
  rcases maximal_decides_d K hP ult (fun x hx => ((hA x).mp hx).1) hC with AW | CW
  · exact .inl ⟨A,AW,fun x hx => ((hA x).mp hx).2⟩
  obtainₛ B,hB := ⟪x ∈ D | ∃ y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,y,g)⟫
  obtainₛ E,hE := ⟪x ∈ D | x ∉ B⟫
  rcases maximal_decides_d K hP ult (fun x hx => ((hB x).mp hx).1) hE with BW | EW
  · exact .inr (.inl ⟨B,BW,fun x hx => ((hB x).mp hx).2⟩)
  obtain ⟨F,FW,FC,FE⟩ := ult.1.2.2.2 C E CW EW
  refine .inr (.inr ⟨F,FW,fun x xF => ?_⟩)
  have xd := ult.1.1 F FW x xF
  obtain ⟨u,uδ,xu⟩ := ff.2.2 x xd
  obtain ⟨v,vδ,xv⟩ := gf.2.2 x xd
  rcases od.compare_eq_l z.1 uδ vδ with e | uv | vu
  · exact (((hE x).mp (FE x xF)).2 ((hB x).mpr ⟨xd,u,xu,e.symm ▸ xv⟩)).elim
  · exact (((hC x).mp (FC x xF)).2 ((hA x).mpr ⟨xd,u,v,xu,xv,uv⟩)).elim
  · exact ⟨v,u,xv,xu,vu⟩


section Chart
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
/-- The actual ordinal rank of the strict mod-filter relation. -/
set_predicate RpReducedChart / rpReducedChart_m[𝒞] (D γ W S R r η) in M using I :=
  ⟪(∀ f, f ∈ S ↔ fn0_sat_l(D,γ,f)) ∧
    (∀ f g, rd_entry0_sat_l(f,g,R) ↔ f ∈ S ∧ g ∈ S ∧ BelowMod(W,f,g)) ∧
    Formula.satisfies_isOrdinal_iff(η) ∧ fn0_sat_l(S,η,r) ∧ 
    (∀ a ∈ η, ∃ f ∈ S, rd_entry0_sat_l(f,a,r)) ∧ Wr_d(S,R,r)⟫
end Chart

theorem rp_reduced_chart_exists {D γ W : M.Domain}
    (wf : ReducedWellFoundedOn z D γ W) :
    ∃ S R r η, RpReducedChart J D γ W S R r η := by
  let kp := ZF.modelsKP z
  obtain ⟨S,hs⟩ := ZF.exists_functionSpace z J D γ
  have readS f : M.mem f S ↔ Fn0_d D γ f :=
    (hs f).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtainₛ R,hR,rd := ⟪f,g ∈ S | BelowMod(W,f,g)⟫ using J
  have wfR : Wf_rel_d S R := by
    intro Q sub ne
    obtain ⟨f,fQ,m⟩ := wf Q (fun f hf => (hs f).mp (sub f hf)) ne
    exact ⟨f,fQ,fun g gQ gf => m g gQ ((rd g f).mp gf).2.2⟩
  obtain ⟨η,r,oη,rf,on,wr⟩ := wr_exists_l J z wfR
  exact ⟨S,R,r,η,readS,rd,oη,fn0_of_function_l kp rf,on,wr⟩

theorem rp_reduced_chart_unique {D γ W S R r η S' R' r' η' : M.Domain}
    (wf : ReducedWellFoundedOn z D γ W)
    (a : RpReducedChart J D γ W S R r η)
    (b : RpReducedChart J D γ W S' R' r' η') :
    S = S' ∧ r = r' ∧ η = η' := by
  let kp := ZF.modelsKP z
  obtain ⟨hs,hr,oη,rf,on,wr⟩ := a
  obtain ⟨hs',hr',oη',rf',on',wr'⟩ := b
  have e := z.1.eq_of_same_members S S' (fun f => (hs f).trans (hs' f).symm)
  subst S'
  have rr f g : Rd_entry_d f g R ↔ Rd_entry_d f g R' := (hr f g).trans (hr' f g).symm
  have wfR : Wf_rel_d S R := by
    intro Q sub ne
    obtain ⟨f,fQ,m⟩ := wf Q (fun f hf => fn0_function_l kp ((hs f).mp (sub f hf))) ne
    exact ⟨f,fQ,fun g gQ gf => m g gQ ((hr g f).mp gf).2.2⟩
  have wr'' : Wr_d J S R r' := ⟨wr'.1,wr'.2.1,fun f a fa => by
    obtain ⟨oa,ch⟩ := wr'.2.2 f a fa
    refine ⟨oa,fun β => (ch β).trans ?_⟩
    constructor
    · rintro ⟨g,c,gS,gf,gc,t⟩; exact ⟨g,c,gS,(rr g f).mpr gf,gc,t⟩
    · rintro ⟨g,c,gS,gf,gc,t⟩; exact ⟨g,c,gS,(rr g f).mp gf,gc,t⟩⟩
  have re := wr_unique_l J z wfR wr wr''
  subst r'
  exact ⟨rfl,rfl,z.1.eq_of_same_members η η' (fun α => ⟨fun h => by
      obtain ⟨f,_,fa⟩ := on α h
      exact (fn0_function_l kp rf').output_mem_of_pairMember fa,
    fun h => by
      obtain ⟨f,_,fa⟩ := on' α h
      exact (fn0_function_l kp rf).output_mem_of_pairMember fa⟩)⟩

theorem rp_chart_rank_equal_of_equalMod {D γ W S R r η f g a b : M.Domain}
    (chart : RpReducedChart J D γ W S R r η)
    (ult : Maximal_d (ℳ := M) D W)
    (fa : M.PairMember J f a r) (gb : M.PairMember J g b r)
    (eq : EqualMod (M := M) W f g) : a = b := by
  let kp := ZF.modelsKP z
  obtain ⟨hs,hr,oη,rf,on,wr⟩ := chart
  have funr := fn0_function_l kp rf
  have fS := funr.input_mem_of_pairMember fa
  have gS := funr.input_mem_of_pairMember gb
  have transfer (t f g : M.Domain) (fS : M.mem f S)
      (tf : BelowMod (M := M) W t f) (fg : EqualMod (M := M) W f g) :
      BelowMod (M := M) W t g := by
    obtain ⟨A,AW,p⟩ := tf
    obtain ⟨B,BW,q⟩ := fg
    obtain ⟨C,CW,ca,cb⟩ := ult.1.2.2.2 A B AW BW
    have ff := fn0_function_l kp ((hs f).mp fS)
    refine ⟨C,CW,fun x xc => ?_⟩
    obtain ⟨u,v,xu,xv,uv⟩ := p x (ca x xc)
    obtain ⟨v',xf,xg⟩ := q x (cb x xc)
    exact ⟨u,v',xu,xg,(ff.1.2 x v v' xv xf) ▸ uv⟩
  obtain ⟨A,AW,p⟩ := eq
  have eq' : EqualMod (M := M) W g f := ⟨A,AW,fun x xa => by
    obtain ⟨u,p,q⟩ := p x xa; exact ⟨u,q,p⟩⟩
  apply z.1.eq_of_same_members
  intro c
  constructor
  · intro ca
    obtain ⟨t,d,tS,tf,td,cd⟩ := ((wr.2.2 f a fa).2 c).mp ca
    exact ((wr.2.2 g b gb).2 c).mpr ⟨t,d,tS,(hr t g).mpr ⟨tS,gS,
      transfer t f g fS ((hr t f).mp tf).2.2 ⟨A,AW,p⟩⟩,td,cd⟩
  · intro cb
    obtain ⟨t,d,tS,tg,td,cd⟩ := ((wr.2.2 g b gb).2 c).mp cb
    exact ((wr.2.2 f a fa).2 c).mpr ⟨t,d,tS,(hr t f).mpr ⟨tS,fS,
      transfer t g f gS ((hr t g).mp tg).2.2 eq'⟩,td,cd⟩

theorem rp_chart_rank_below {D γ W S R r η f g a b : M.Domain}
    (chart : RpReducedChart J D γ W S R r η)
    (fa : M.PairMember J f a r) (gb : M.PairMember J g b r)
    (lt : BelowMod (M := M) W f g) : M.mem a b := by
  have fr := fn0_function_l (ZF.modelsKP z) chart.2.2.2.1
  have fS := fr.input_mem_of_pairMember fa
  have gS := fr.input_mem_of_pairMember gb
  exact tagged_rank_strict z chart.2.2.2.2.2 fS
    (chart.2.1 f g |>.mpr ⟨fS,gS,lt⟩) fa gb

theorem rp_chart_rank_eq_iff {D γ W S R r η f g a b : M.Domain}
    (chart : RpReducedChart J D γ W S R r η) (og : M.IsOrdinal γ)
    (ult : Maximal_d (ℳ := M) D W)
    (fa : M.PairMember J f a r) (gb : M.PairMember J g b r) :
    a = b ↔ EqualMod (M := M) W f g := by
  constructor
  · intro eq
    have kp := ZF.modelsKP z
    have fr := fn0_function_l kp chart.2.2.2.1
    have ff := fn0_function_l kp ((chart.1 f).mp (fr.input_mem_of_pairMember fa))
    have gf := fn0_function_l kp ((chart.1 g).mp (fr.input_mem_of_pairMember gb))
    rcases rp_compare z og ult ff gf with lt | e | gt
    · have bad := rp_chart_rank_below z chart fa gb lt
      exact (KP.mem_irrefl_d kp b (eq ▸ bad)).elim
    · exact e
    · have bad := rp_chart_rank_below z chart gb fa gt
      exact (KP.mem_irrefl_d kp b (eq ▸ bad)).elim
  · exact rp_chart_rank_equal_of_equalMod z chart ult fa gb

set_predicate RpWeakFloor / rpWeakFloor_m (W S r f a) in M :=
  ⟪∃ g ∈ S, RpWeakEq(W,f,g) ∧ rd_entry0_sat_l(g,a,r) ∧
    ∀ h ∈ S, ∀ b, RpWeakEq(W,f,h) → rd_entry0_sat_l(h,b,r) → b ∉ a⟫

set_predicate RpWeakBelow / rpWeakBelow_m (W S r f g) in M :=
  ⟪∃ a b, RpWeakFloor(W,S,r,f,a) ∧ RpWeakFloor(W,S,r,g,b) ∧ a ∈ b⟫

section WeakChart
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate RpWeakChart / rpWeakChart_m[𝒞] (W S r T q β) in M using I :=
  ⟪(∀ f g, rd_entry0_sat_l(f,g,T) ↔ f ∈ S ∧ g ∈ S ∧ RpWeakBelow(W,S,r,f,g)) ∧
    Formula.satisfies_isOrdinal_iff(β) ∧ fn0_sat_l(S,β,q) ∧
    (∀ a ∈ β, ∃ f ∈ S, rd_entry0_sat_l(f,a,q)) ∧ Wr_d(S,T,q)⟫
end WeakChart

theorem rp_weak_floor_exists {D γ W S R r η f : M.Domain}
    (c : RpReducedChart J D γ W S R r η)
    (fil : IsFilter_d (ℳ := M) D W) (fS : M.mem f S) :
    ∃ a, M.mem a η ∧ RpWeakFloor (M := M) W S r f a := by
  let kp := ZF.modelsKP z
  have fr := fn0_function_l kp c.2.2.2.1
  obtainₛ Q,hQ := ⟪a ∈ η | ∃ g ∈ S, RpWeakEq(W,f,g) ∧ rd_entry0_sat_l(g,a,r)⟫
  obtain ⟨a,aη,fa⟩ := fr.2.2 f fS
  obtain ⟨b,bQ,min⟩ := c.2.2.1.least_eq_l z.1 (fun a aQ => ((hQ a).mp aQ).1)
    ⟨a,(hQ a).mpr ⟨aη,f,fS,rp_weak_eq_refl fil,fa⟩⟩
  obtain ⟨bη,g,gS,fg,gb⟩ := (hQ b).mp bQ
  refine ⟨b,bη,g,gS,fg,gb,fun h hS d fh hd db => ?_⟩
  rcases min d ((hQ d).mpr ⟨fr.output_mem_of_pairMember hd,h,hS,fh,hd⟩) with eq | bd
  · exact KP.mem_irrefl_d kp b (eq ▸ db)
  · exact KP.mem_irrefl_d kp b ((c.2.2.1.mem bη).transitive d db b bd)

theorem rp_weak_floor_unique {D γ W S R r η f a b : M.Domain}
    (c : RpReducedChart J D γ W S R r η)
    (ha : RpWeakFloor (M := M) W S r f a)
    (hb : RpWeakFloor (M := M) W S r f b) : a = b := by
  let fr := fn0_function_l (ZF.modelsKP z) c.2.2.2.1
  obtain ⟨g,gS,fg,ga,ma⟩ := ha
  obtain ⟨h,hS,fh,hb,mb⟩ := hb
  rcases c.2.2.1.compare_eq_l z.1 (fr.output_mem_of_pairMember ga)
    (fr.output_mem_of_pairMember hb) with e | ab | ba
  · exact e
  · exact (mb g gS a fg ga ab).elim
  · exact (ma h hS b fh hb ba).elim

theorem rp_weak_floor_congr {D W S r f g a : M.Domain}
    (fil : IsFilter_d (ℳ := M) D W) (fg : RpWeakEq (M := M) W f g) :
    RpWeakFloor (M := M) W S r f a ↔ RpWeakFloor (M := M) W S r g a := by
  constructor
  · rintro ⟨h,hS,fh,ha,min⟩
    exact ⟨h,hS,rp_weak_eq_trans fil (rp_weak_eq_symm fg) fh,ha,
      fun t tS b gt tb => min t tS b (rp_weak_eq_trans fil fg gt) tb⟩
  · rintro ⟨h,hS,gh,ha,min⟩
    exact ⟨h,hS,rp_weak_eq_trans fil fg gh,ha,
      fun t tS b ft tb => min t tS b (rp_weak_eq_trans fil (rp_weak_eq_symm fg) ft) tb⟩

theorem rp_weak_floor_eq_implies_weakeq {D γ W S R r η f g a : M.Domain}
    (c : RpReducedChart J D γ W S R r η)
    (og : M.IsOrdinal γ) (ult : Maximal_d (ℳ := M) D W)
    (fa : RpWeakFloor (M := M) W S r f a)
    (ga : RpWeakFloor (M := M) W S r g a) : RpWeakEq (M := M) W f g := by
  let kp := ZF.modelsKP z
  obtain ⟨h,hS,fh,ha,_⟩ := fa
  obtain ⟨t,tS,gt,ta,_⟩ := ga
  have eq := (rp_chart_rank_eq_iff z c og ult ha ta).mp rfl
  have ht := rp_weak_eq_of_equalMod z (fn0_function_l kp ((c.1 h).mp hS))
    (fn0_function_l kp ((c.1 t).mp tS)) eq
  exact rp_weak_eq_trans ult.1 fh (rp_weak_eq_trans ult.1 ht (rp_weak_eq_symm gt))

theorem rp_weak_chart_exists {D γ W S R r η : M.Domain}
    (c : RpReducedChart J D γ W S R r η)
    (fil : IsFilter_d (ℳ := M) D W) :
    ∃ T q β, RpWeakChart J W S r T q β := by
  let kp := ZF.modelsKP z
  obtainₛ T,hT,rd := ⟪f,g ∈ S | RpWeakBelow(W,S,r,f,g)⟫ using J
  have wfT : Wf_rel_d S T := by
    intro Q sub ne
    obtainₛ H,hH := ⟪a ∈ η | ∃ f ∈ Q, RpWeakFloor(W,S,r,f,a)⟫
    obtain ⟨f,fQ⟩ := ne
    obtain ⟨a,aη,fa⟩ := rp_weak_floor_exists z c fil (sub f fQ)
    obtain ⟨b,bH,min⟩ := c.2.2.1.least_eq_l z.1 (fun a aH => ((hH a).mp aH).1)
      ⟨a,(hH a).mpr ⟨aη,f,fQ,fa⟩⟩
    obtain ⟨bη,g,gQ,gb⟩ := (hH b).mp bH
    refine ⟨g,gQ,fun h hQ hg => ?_⟩
    obtain ⟨_,_,p,q,hp,gq,pq⟩ := (rd h g).mp hg
    have e := rp_weak_floor_unique z c gq gb
    subst q
    have hFloor := hp
    obtain ⟨t,_,_,tp,_⟩ := hp
    have pη := (fn0_function_l kp c.2.2.2.1).output_mem_of_pairMember tp
    rcases min p ((hH p).mpr ⟨pη,h,hQ,hFloor⟩) with eq | bp
    · exact KP.mem_irrefl_d kp b (eq ▸ pq)
    · exact KP.mem_irrefl_d kp b ((c.2.2.1.mem bη).transitive p pq b bp)
  obtain ⟨β,q,oβ,qf,on,wr⟩ := wr_exists_l J z wfT
  exact ⟨T,q,β,rd,oβ,fn0_of_function_l kp qf,on,wr⟩

theorem rp_weak_chart_eq_of_weakeq {D W S r T q β f g a b : M.Domain}
    (c : RpWeakChart J W S r T q β)
    (fil : IsFilter_d (ℳ := M) D W)
    (fa : M.PairMember J f a q) (gb : M.PairMember J g b q)
    (fg : RpWeakEq (M := M) W f g) : a = b := by
  let fr := fn0_function_l (ZF.modelsKP z) c.2.2.1
  have fS := fr.input_mem_of_pairMember fa
  have gS := fr.input_mem_of_pairMember gb
  have wr := c.2.2.2.2
  apply z.1.eq_of_same_members
  intro i
  constructor
  · intro ia
    obtain ⟨h,t,hS,hf,ht,it⟩ := ((wr.2.2 f a fa).2 i).mp ia
    obtain ⟨_,_,p,q,hp,fq,pq⟩ := (c.1 h f).mp hf
    have hg := (c.1 h g).mpr ⟨hS,gS,p,q,hp,(rp_weak_floor_congr fil fg).mp fq,pq⟩
    exact ((wr.2.2 g b gb).2 i).mpr ⟨h,t,hS,hg,ht,it⟩
  · intro ib
    obtain ⟨h,t,hS,hg,ht,it⟩ := ((wr.2.2 g b gb).2 i).mp ib
    obtain ⟨_,_,p,q,hp,gq,pq⟩ := (c.1 h g).mp hg
    have hf := (c.1 h f).mpr ⟨hS,fS,p,q,hp,(rp_weak_floor_congr fil fg).mpr gq,pq⟩
    exact ((wr.2.2 f a fa).2 i).mpr ⟨h,t,hS,hf,ht,it⟩

theorem rp_weak_chart_eq_iff {D γ W S R r η T q β f g a b : M.Domain}
    (c : RpReducedChart J D γ W S R r η)
    (wc : RpWeakChart J W S r T q β)
    (og : M.IsOrdinal γ) (ult : Maximal_d (ℳ := M) D W)
    (fa : M.PairMember J f a q) (gb : M.PairMember J g b q) :
    a = b ↔ RpWeakEq (M := M) W f g := by
  let kp := ZF.modelsKP z
  have fr := fn0_function_l kp wc.2.2.1
  have fS := fr.input_mem_of_pairMember fa
  have gS := fr.input_mem_of_pairMember gb
  constructor
  · intro eq
    obtain ⟨p,pη,fp⟩ := rp_weak_floor_exists z c ult.1 fS
    obtain ⟨q,qη,gq⟩ := rp_weak_floor_exists z c ult.1 gS
    rcases c.2.2.1.compare_eq_l z.1 pη qη with e | pq | qp
    · exact rp_weak_floor_eq_implies_weakeq z c og ult fp (e.symm ▸ gq)
    · have lt := tagged_rank_strict z wc.2.2.2.2 fS (wc.1 f g |>.mpr ⟨fS,gS,p,q,fp,gq,pq⟩) fa gb
      exact (KP.mem_irrefl_d kp b (eq ▸ lt)).elim
    · have lt := tagged_rank_strict z wc.2.2.2.2 gS (wc.1 g f |>.mpr ⟨gS,fS,q,p,gq,fp,qp⟩) gb fa
      exact (KP.mem_irrefl_d kp a (eq ▸ lt)).elim
  · exact rp_weak_chart_eq_of_weakeq z wc ult.1 fa gb

set_predicate RpLeastRep / rpLeastRep_m (W S r f) in M :=
  ⟪∃ a, rd_entry0_sat_l(f,a,r) ∧ RpWeakFloor(W,S,r,f,a)⟫

set_predicate RpComposeMod / rpComposeMod_m (W f t g) in M :=
  ⟪∃ A ∈ W, ∀ x ∈ A, ∃ a b, rd_entry0_sat_l(x,a,f) ∧
    rd_entry0_sat_l(a,b,t) ∧ rd_entry0_sat_l(x,b,g)⟫

set_predicate RpWeakCode / rpWeakCode_m (W S r q p a) in M :=
  ⟪∃ i t f g, kpair0_sat_l(p,i,t) ∧ f ∈ S ∧ g ∈ S ∧
    rd_entry0_sat_l(f,i,q) ∧ RpLeastRep(W,S,r,f) ∧ RpComposeMod(W,f,t,g) ∧
    rd_entry0_sat_l(g,a,r)⟫

theorem rp_least_weakrep_exists {D γ W S R r η g : M.Domain}
    (c : RpReducedChart J D γ W S R r η)
    (fil : IsFilter_d (ℳ := M) D W) (gS : M.mem g S) :
    ∃ f, M.mem f S ∧ RpWeakEq (M := M) W f g ∧ RpLeastRep (M := M) W S r f := by
  obtain ⟨a,_,floor⟩ := rp_weak_floor_exists z c fil gS
  have floor' := floor
  obtain ⟨f,fS,gf,fa,_⟩ := floor
  exact ⟨f,fS,rp_weak_eq_symm gf,a,fa,(rp_weak_floor_congr fil gf).mp floor'⟩

theorem rp_least_weakrep_equal_mod {D γ W S R r η f g : M.Domain}
    (c : RpReducedChart J D γ W S R r η) (og : M.IsOrdinal γ)
    (ult : Maximal_d (ℳ := M) D W)
    (fg : RpWeakEq (M := M) W f g)
    (fmin : RpLeastRep (M := M) W S r f)
    (gmin : RpLeastRep (M := M) W S r g) :
    EqualMod (M := M) W f g := by
  obtain ⟨a,fa,pa⟩ := fmin
  obtain ⟨b,gb,pb⟩ := gmin
  exact (rp_chart_rank_eq_iff z c og ult fa gb).mp
    (rp_weak_floor_unique z c (rp_weak_floor_congr ult.1 fg |>.mp pa) pb)

theorem rp_composeMod_congr {D γ W f f' g g' t : M.Domain}
    (fil : IsFilter_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D γ) (ff' : M.IsSetFunctionFromTo J f' D γ)
    (tf : M.IsSetFunctionFromTo J t γ γ)
    (eq : EqualMod (M := M) W f f')
    (p : RpComposeMod (M := M) W f t g) (p' : RpComposeMod (M := M) W f' t g') :
    EqualMod (M := M) W g g' := by
  obtain ⟨A,AW,ha⟩ := eq
  obtain ⟨B,BW,hb⟩ := p
  obtain ⟨C,CW,hc⟩ := p'
  obtain ⟨L,LW,la,lb⟩ := fil.2.2.2 A B AW BW
  obtain ⟨K,KW,kl,kc⟩ := fil.2.2.2 L C LW CW
  refine ⟨K,KW,fun x xK => ?_⟩
  obtain ⟨u,xu,xu'⟩ := ha x (la x (kl x xK))
  obtain ⟨v,w,xv,vw,xw⟩ := hb x (lb x (kl x xK))
  obtain ⟨v',w',xv',v'w',xw'⟩ := hc x (kc x xK)
  have e := (ff.1.2 x u v xu xv).symm.trans (ff'.1.2 x u v' xu' xv')
  exact ⟨w,xw,(tf.1.2 v' w w' (e ▸ vw) v'w').symm ▸ xw'⟩

/-- A weak kernel-equivalence class can be decoded by a single total map
on the ordinal range. Outside the actual range hit on the witness set
we use one fixed default. Neither a choice of representatives of classes
nor an extension of an injective partial map to a permutation is needed. -/
theorem rp_weakeq_composition_exists {D γ W f g e : M.Domain}
    (fil : IsFilter_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D γ) (gf : M.IsSetFunctionFromTo J g D γ)
    (eγ : M.mem e γ) (fg : RpWeakEq (M := M) W f g) :
    ∃ t, M.IsSetFunctionFromTo J t γ γ ∧ RpComposeMod (M := M) W f t g := by
  obtain ⟨A,AW,read⟩ := fg
  obtainₛ t,tf,ht := ⟪a ∈ γ ↦ b ∈ γ |
    (∃ x ∈ A, rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,b,g)) ∨
    (b = e ∧ ∀ x ∈ A, ¬ rd_entry0_sat_l(x,a,f))⟫ using J
  case total =>
    intro a aγ
    by_cases h : ∃ x, M.mem x A ∧ Rd_entry_d x a f
    · obtain ⟨x,xA,xa⟩ := h
      obtain ⟨b,_,xb⟩ := gf.2.2 x (fil.1 A AW x xA)
      exact ⟨b,.inl ⟨x,xA,xa,xb⟩⟩
    · exact ⟨e,.inr ⟨rfl,fun x hx xa => h ⟨x,hx,xa⟩⟩⟩
  case unique =>
    intro a _ b c hb hc
    rcases hb with ⟨x,xA,xa,xb⟩ | ⟨rfl,no⟩
    · rcases hc with ⟨y,yA,ya,yc⟩ | ⟨rfl,no⟩
      · obtain ⟨v,xv,yv⟩ := (read x xA y yA).mp ⟨a,xa,ya⟩
        exact (gf.1.2 x b v xb xv).trans (gf.1.2 y c v yc yv).symm
      · exact (no x xA xa).elim
    · rcases hc with ⟨y,yA,ya,yc⟩ | ⟨rfl,_⟩
      · exact (no y yA ya).elim
      · rfl
  case bound =>
    intro a b _ h
    exact h.elim (fun ⟨x,_,_,xb⟩ => gf.output_mem_of_pairMember xb) (fun h => h.1.symm ▸ eγ)
  refine ⟨t,tf,A,AW,fun x xA => ?_⟩
  obtain ⟨a,aγ,xa⟩ := ff.2.2 x (fil.1 A AW x xA)
  obtain ⟨b,_,xb⟩ := gf.2.2 x (fil.1 A AW x xA)
  exact ⟨a,b,xa,(ht a b).mpr ⟨aγ,.inl ⟨x,xA,xa,xb⟩⟩,xb⟩

/-- The actual weak quotient times the ordinal function space surjects
onto the full ordinal reduced power (Adkisson--Ben Neria Lemma 14).
The graph evaluates the least ordinary rank within the given weak class
without ever choosing one of its representatives simultaneously. -/
theorem rp_weak_chart_surjection {D γ W S R r η T q β e : M.Domain}
    (c : RpReducedChart J D γ W S R r η) (wc : RpWeakChart J W S r T q β)
    (og : M.IsOrdinal γ) (eγ : M.mem e γ) (ult : Maximal_d (ℳ := M) D W) :
    ∃ F P h, (∀ t, M.mem t F ↔ M.IsSetFunctionFromTo J t γ γ) ∧
      (∀ p, M.mem p P ↔ ∃ i t, M.mem i β ∧ M.mem t F ∧ KPair_d M p i t) ∧
      M.IsSetFunctionFromTo J h P η ∧ M.IsSetSurjectiveOnto J h P η := by
  let kp := ZF.modelsKP z
  have fr := fn0_function_l kp c.2.2.2.1
  have fq := fn0_function_l kp wc.2.2.1
  obtain ⟨F,hF⟩ := ZF.exists_functionSpace z J γ γ
  obtainₛ P,hP := ⟪β × F⟫ using J
  have pr p : M.mem p P ↔ ∃ i t, M.mem i β ∧ M.mem t F ∧ KPair_d M p i t := 
    (hP p).trans ⟨fun ⟨i,ib, t,tf,pi⟩ => ⟨i,t,ib,tf,pi⟩,fun ⟨i,t,ib,tf,pi⟩ => ⟨i,ib,t,tf,pi⟩⟩
  obtainₛ h,hf,hr := ⟪p ∈ P ↦ a ∈ η | RpWeakCode(W,S,r,q,p,a)⟫ using J
  case total =>
    intro p pP
    obtain ⟨i,t,ib,tF,pit⟩ := (pr p).mp pP
    obtain ⟨g,gS,gi⟩ := wc.2.2.2.1 i ib
    obtain ⟨f,fS,fg,min⟩ := rp_least_weakrep_exists z c ult.1 gS
    obtain ⟨j,_,fj⟩ := fq.2.2 f fS
    obtain rfl := rp_weak_chart_eq_of_weakeq z wc ult.1 fj gi fg
    obtain ⟨v,vf,hv⟩ := ZF.exists_compositionFunction z J (fn0_function_l kp ((c.1 f).mp fS)) ((hF t).mp tF)
    have vS := (c.1 v).mpr (fn0_of_function_l kp vf)
    obtain ⟨a,_,va⟩ := fr.2.2 v vS
    refine ⟨a,j,t,f,v,pit,fS,vS,fj,min,⟨D,ult.1.2.1,fun x xd => ?_⟩,va⟩
    obtain ⟨b,bγ,xb⟩ := (fn0_function_l kp ((c.1 f).mp fS)).2.2 x xd
    obtain ⟨d,_,bd⟩ := ((hF t).mp tF).2.2 b bγ
    exact ⟨b,d,xb,bd,(hv x d).mpr ⟨xd,b,xb,bd⟩⟩
  case unique =>
    intro p pP a b ha hb
    obtain ⟨i,t,f,g,pit,fS,gS,fi,min,cmp,ga⟩ := ha
    obtain ⟨j,u,f',g',pju,f'S,g'S,f'j,min',cmp',g'b⟩ := hb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pit pju
    obtain ⟨i',t',_,t'F,pit'⟩ := (pr p).mp pP
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pit pit'
    have weak := (rp_weak_chart_eq_iff z c wc og ult fi f'j).mp rfl
    have eq := rp_least_weakrep_equal_mod z c og ult weak min min'
    have same := rp_composeMod_congr z ult.1 (fn0_function_l kp ((c.1 f).mp fS))
      (fn0_function_l kp ((c.1 f').mp f'S)) ((hF _).mp t'F) eq cmp cmp'
    exact rp_chart_rank_equal_of_equalMod z c ult ga g'b same
  case bound =>
    intro p a _ ha
    obtain ⟨i,t,f,g,_,_,_,_,_,_,ga⟩ := ha
    exact fr.output_mem_of_pairMember ga
  refine ⟨F,P,h,hF,pr,hf,fun a aη => ?_⟩
  obtain ⟨g,gS,ga⟩ := c.2.2.2.2.1 a aη
  obtain ⟨f,fS,fg,min⟩ := rp_least_weakrep_exists z c ult.1 gS
  obtain ⟨i,ib,fi⟩ := fq.2.2 f fS
  obtain ⟨t,tf,cmp⟩ := rp_weakeq_composition_exists z ult.1
    (fn0_function_l kp ((c.1 f).mp fS)) (fn0_function_l kp ((c.1 g).mp gS)) eγ fg
  obtain ⟨pair,hpair⟩ := (kp_pair_l kp).total i t
  have pP := (pr pair).mpr ⟨i,t,ib,(hF t).mpr tf,hpair⟩
  exact ⟨pair,pP,(hr pair a).mpr ⟨pP,i,t,f,g,hpair,fS,gS,fi,min,cmp,ga⟩⟩

/-- The weak chart is canonical, despite having many possible relation
encodings and many representatives at any given ordinal. -/
theorem rp_weak_chart_unique {D γ W S R r η T q β T' q' β' : M.Domain}
    (c : RpReducedChart J D γ W S R r η) (fil : IsFilter_d (ℳ := M) D W)
    (wc : RpWeakChart J W S r T q β) (wc' : RpWeakChart J W S r T' q' β') :
    q = q' ∧ β = β' := by
  let kp := ZF.modelsKP z
  have rr f g : Rd_entry_d f g T ↔ Rd_entry_d f g T' := (wc.1 f g).trans (wc'.1 f g).symm
  have wfT : Wf_rel_d S T := by
    intro Q sub ne
    obtainₛ H,hH := ⟪a ∈ η | ∃ f ∈ Q, RpWeakFloor(W,S,r,f,a)⟫
    obtain ⟨f,fQ⟩ := ne
    obtain ⟨a,aη,fa⟩ := rp_weak_floor_exists z c fil (sub f fQ)
    obtain ⟨b,bH,min⟩ := c.2.2.1.least_eq_l z.1 (fun a aH => ((hH a).mp aH).1)
      ⟨a,(hH a).mpr ⟨aη,f,fQ,fa⟩⟩
    obtain ⟨bη,g,gQ,gb⟩ := (hH b).mp bH
    refine ⟨g,gQ,fun h hQ hg => ?_⟩
    obtain ⟨_,_,p,q,hp,gq,pq⟩ := (wc.1 h g).mp hg
    have e := rp_weak_floor_unique z c gq gb
    subst q
    have floor := hp
    obtain ⟨t,_,_,tp,_⟩ := hp
    have pη := (fn0_function_l kp c.2.2.2.1).output_mem_of_pairMember tp
    rcases min p ((hH p).mpr ⟨pη,h,hQ,floor⟩) with eq | bp
    · exact KP.mem_irrefl_d kp b (eq ▸ pq)
    · exact KP.mem_irrefl_d kp b ((c.2.2.1.mem bη).transitive p pq b bp)
  have w := wc'.2.2.2.2
  have wr' : Wr_d J S T q' := ⟨w.1,w.2.1,fun f a fa => by
    obtain ⟨oa,h⟩ := w.2.2 f a fa
    refine ⟨oa,fun i => (h i).trans ?_⟩
    constructor
    · rintro ⟨g,b,gS,gf,gb,ib⟩; exact ⟨g,b,gS,(rr g f).mpr gf,gb,ib⟩
    · rintro ⟨g,b,gS,gf,gb,ib⟩; exact ⟨g,b,gS,(rr g f).mp gf,gb,ib⟩⟩
  obtain rfl := wr_unique_l J z wfT wc.2.2.2.2 wr'
  exact ⟨rfl,z.1.eq_of_same_members β β' (fun a => ⟨fun h => by
    obtain ⟨f,_,fa⟩ := wc.2.2.2.1 a h
    exact (fn0_function_l kp wc'.2.2.1).output_mem_of_pairMember fa,
    fun h => by
      obtain ⟨f,_,fa⟩ := wc'.2.2.2.1 a h
      exact (fn0_function_l kp wc.2.2.1).output_mem_of_pairMember fa⟩)⟩

/-- Pointwise-large fixed domains make every map weakly equivalent to its
image, even when the actual values move. The argument uses only equality
of images of ordinal values, not a choice of any preimage. -/
theorem rp_map_weak_eq {ω α V c R j D γ W f g A : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (fil : IsFilter_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D γ)
    (gf : M.IsSetFunctionFromTo J g D γ)
    (γV : M.mem γ V) (fg : Rd_entry_d f g j)
    (AW : M.mem A W) (fp : ∀ x, M.mem x A → Rd_entry_d x x j) :
    RpWeakEq (M := M) W f g := by
  have tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have read {x u u' : M.Domain} (xu : M.PairMember J x u f)
      (xx : Rd_entry_d x x j) (uu' : Rd_entry_d u u' j) : M.PairMember J x u' g := by
    have t := bd (rd_entry0_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
      (rd_entry0_delta_l ..) (by decide) (triple M x u f) (triple M x u' g)
      (Fin.cases xx (Fin.cases uu' (Fin.cases fg (fun i => Fin.elim0 i))))
    rw [rd_entry0_sat_l z.1,rd_entry0_sat_l z.1] at t
    exact t.mp xu
  refine ⟨A,AW,fun x xA y yA => ?_⟩
  obtain ⟨u,uγ,xu⟩ := ff.2.2 x (fil.1 A AW x xA)
  obtain ⟨v,vγ,yv⟩ := ff.2.2 y (fil.1 A AW y yA)
  obtain ⟨u',_,ue⟩ := map.1.1.2.2 u (tr γ γV u uγ)
  obtain ⟨v',_,ve⟩ := map.1.1.2.2 v (tr γ γV v vγ)
  have xu' := read xu (fp x xA) ue
  have yv' := read yv (fp y yA) ve
  constructor
  · rintro ⟨b,xb,yb⟩
    have e := (ff.1.2 x u b xu xb).trans (ff.1.2 y v b yv yb).symm
    have uv := map.1.1.1.2 u u' v' ue (e.symm ▸ ve)
    exact ⟨u',xu',uv.symm ▸ yv'⟩
  · rintro ⟨b,xb,yb⟩
    have e := (gf.1.2 x u' b xu' xb).trans (gf.1.2 y v' b yv' yb).symm
    have uv := map.1.2 u v u' ue (e.symm ▸ ve)
    exact ⟨u,xu,uv.symm ▸ yv⟩

/-- The weak rank ordinal is below the first moved point of a self-map
fixing the weak chart and with a genuinely large fixed-point locus. -/
theorem rp_weak_rank_below_crit {ω α V c R j D γ W S Z r η T q β A k k' : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (γV : M.mem γ V)
    (ch : RpReducedChart J D γ W S Z r η) (wc : RpWeakChart J W S r T q β)
    (ult : Maximal_d (ℳ := M) D W)
    (Se : Rd_entry_d S S j) (qe : Rd_entry_d q q j) (be : Rd_entry_d β β j)
    (AW : M.mem A W) (fp : ∀ x, M.mem x A → Rd_entry_d x x j)
    (ok : M.IsOrdinal k) (ke : Rd_entry_d k k' j) (moved : M.mem k k') : M.mem β k := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have bV := map.1.1.input_mem_of_pairMember be
  have sV := map.1.1.input_mem_of_pairMember Se
  have fixed (a : M.Domain) (ab : M.mem a β) : Rd_entry_d a a j := by
    obtain ⟨f,fS,fa⟩ := wc.2.2.2.1 a ab
    obtain ⟨g,_,fg⟩ := map.1.1.2.2 f (tr S sV f fS)
    obtain ⟨a',_,ae⟩ := map.1.1.2.2 a (tr β bV a ab)
    have gS := (map.member_l J z hw src src fg Se).mp fS
    have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
    have t := bd (rd_entry0_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
      (rd_entry0_delta_l ..) (by decide) (triple M f a q) (triple M g a' q)
      (Fin.cases fg (Fin.cases ae (Fin.cases qe (fun i => Fin.elim0 i))))
    rw [rd_entry0_sat_l z.1,rd_entry0_sat_l z.1] at t
    have ga' := t.mp fa
    have weak := rp_map_weak_eq z hw rk src map ult.1
      (fn0_function_l kp ((ch.1 f).mp fS)) (fn0_function_l kp ((ch.1 g).mp gS)) γV fg AW fp
    have eq := rp_weak_chart_eq_of_weakeq z wc ult.1 fa ga' weak
    exact eq.symm ▸ ae
  rcases KP.ordinal_trichotomy_l kp wc.2.1 ok with eq | lt | gt
  · have e := map.1.1.1.2 k k' k ke (eq ▸ be)
    exact (KP.mem_irrefl_d kp k (e ▸ moved)).elim
  · exact lt
  · have e := map.1.1.1.2 k k' k ke (fixed k gt)
    exact (KP.mem_irrefl_d kp k (e ▸ moved)).elim

/-- Goldberg 4.6 with the actual large fixed-point set in the conclusion.
The positive moved-point branch would give the reflexive Ketonen edge,
contrary to internal well-foundedness. -/
theorem rp_fixed_locus_large {ω α V c R j δ ξ U : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (od : M.IsOrdinal δ) (δfix : Rd_entry_d δ δ j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (ufix : Rd_entry_d U U j) (ult : Maximal_d (ℳ := M) δ U)
    (uwf : ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η U) :
    ∃ B, M.mem B U ∧ ∀ i, M.mem i B ↔ M.mem i δ ∧ Rd_entry_d i i j := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have δV := map.1.1.input_mem_of_pairMember δfix
  obtain ⟨K,rel,allK,wf,read⟩ := ketonen_wellfounded z od
  have UK := (allK U).mpr ⟨ult.1,ult.2.1,fun η oη => (ketReducedWf_iff z).mpr (uwf η oη)⟩
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  have pV := v_power_mem_l J rk lim δV hP
  obtain ⟨ξ',_,ξe⟩ := map.1.1.2.2 ξ ξV
  obtainₛ e,he := ⟪∅[M]⟫
  let emb := (show Spred_emb_d J ω V e V e j from
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩)
  obtainₛ A,hA := ⟪i ∈ δ | ∃ t, rd_entry0_sat_l(i,t,j) ∧ i ∈ t⟫ using J
  obtainₛ B,hB := ⟪i ∈ δ | i ∉ A⟫
  rcases maximal_decides_d kp hP ult (fun i ia => ((hA i).mp ia).1) hB with AG | BG
  · have rows (i : M.Domain) (iA : M.mem i A) :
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
    have lt : KetLt (M := M) K U U := by
      refine ⟨A,h,AG,fn0_of_function_l kp hf,?_,?_⟩
      · intro i iA W WK iW
        obtain ⟨id',t,it,ilt⟩ := (hA i).mp iA
        exact (ed_filter_member_l J map.1.1.1 ((hread i W).mp iW).2.1
          (od.transitive i id') it).mpr ilt
      · intro T TU
        have sub := ult.1.1 T TU
        obtain ⟨T',_,TE⟩ := map.1.1.2.2 T (v_subset_mem_l J rk δV sub)
        have TG := (map.member_l J z hw src src TE ufix).mp TU
        obtain ⟨C,CG,cA,cT⟩ := ult.1.2.2.2 A T' AG TG
        refine ⟨C,CG,fun i iC => ?_⟩
        obtain ⟨W,WK,iW⟩ := hf.2.2 i (cA i iC)
        exact ⟨W,iW,(ed_filter_member_l J map.1.1.1 ((hread i W).mp iW).2.1 sub TE).mpr (cT i iC)⟩
    obtainₛ H,hH := ⟪{U,U}⟫
    have subH : M.MemberSubset H K := fun x xH => ((hH x).mp xH).elim (fun e => e.symm ▸ UK) (fun e => e.symm ▸ UK)
    obtain ⟨G,GH,min⟩ := wf H subH ⟨U,(hH U).mpr (.inl rfl)⟩
    have e := ((hH G).mp GH).elim id id
    subst G
    exact (min U ((hH U).mpr (.inl rfl)) ((read U U).mpr ⟨UK,UK,lt⟩)).elim
  · refine ⟨B,BG,fun i => ?_⟩
    constructor
    · intro iB
      obtain ⟨id',notA⟩ := (hB i).mp iB
      obtain ⟨t,_,it⟩ := map.1.1.2.2 i (tr δ δV i id')
      have oι := od.mem id'
      have ot := map.ordinal_l z hw tr tr src src it oι
      have subset := map.ordinal_le_l z hw tr tr src src it oι
      refine ⟨id',?_⟩
      rcases KP.ordinal_trichotomy_l kp oι ot with eq | lt | gt
      · exact eq.symm ▸ it
      · exact (notA ((hA i).mpr ⟨id',t,it,lt⟩)).elim
      · exact (KP.mem_irrefl_d kp t (subset t gt)).elim
    · rintro ⟨id',ie⟩
      refine (hB i).mpr ⟨id',fun h => ?_⟩
      obtain ⟨_,t,it,ilt⟩ := (hA i).mp h
      have eq := map.1.1.1.2 i t i it ie
      exact KP.mem_irrefl_d kp i (eq ▸ ilt)

section ReflectChart
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate RpTwoChart / rpTwoChart_m[𝒞] (D γ W S r η q β) in M using I :=
  ⟪∃ R T, RpReducedChart(D,γ,W,S,R,r,η) ∧ RpWeakChart(W,S,r,T,q,β)⟫

set_predicate RpLargeWeakBad / rpLargeWeakBad_m[𝒞] (ω lam δ γ a) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ 
    Formula.satisfies_isOrdinal_iff(δ) ∧ Formula.satisfies_isOrdinal_iff(γ) ∧
    Formula.satisfies_isOrdinal_iff(a) ∧
    ∃ L U S r η q β, KetRankLayer(δ,a,L) ∧ U ∈ L ∧ RpTwoChart(δ,γ,U,S,r,η,q,β) ∧
      (lam ∈ β ∨ lam = β)⟫

set_predicate RpLeastLargeWeakBad / rpLeastLargeWeakBad_m[𝒞] (ω lam δ γ a) in M using I :=
  ⟪RpLargeWeakBad(ω,lam,δ,γ,a) ∧
    (∀ l ∈ lam, ¬ ∃ d g b, RpLargeWeakBad(ω,l,d,g,b)) ∧
    (∀ d ∈ δ, ¬ ∃ g b, RpLargeWeakBad(ω,lam,d,g,b)) ∧
    (∀ g ∈ γ, ¬ ∃ b, RpLargeWeakBad(ω,lam,δ,g,b)) ∧
      ∀ b ∈ a, ¬ RpLargeWeakBad(ω,lam,δ,γ,b)⟫
end ReflectChart

theorem rp_two_chart_unique {D γ W S S' r r' η η' q q' β β' : M.Domain}
    (wf : ReducedWellFoundedOn z D γ W) (fil : IsFilter_d (ℳ := M) D W)
    (a : RpTwoChart J D γ W S r η q β) (b : RpTwoChart J D γ W S' r' η' q' β') :
    S = S' ∧ r = r' ∧ η = η' ∧ q = q' ∧ β = β' := by
  obtain ⟨R,T,c,wc⟩ := a
  obtain ⟨R',T',c',wc'⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := rp_reduced_chart_unique z wf c c'
  obtain ⟨eq,eq'⟩ := rp_weak_chart_unique z c fil wc wc'
  exact ⟨rfl,rfl,rfl,eq,eq'⟩

include z in
private theorem rp_least_bounded {p : M.Domain → Prop} {a : M.Domain}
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

theorem rp_least_bad_exists {ω : M.Domain} (h : ∃ l d g a, RpLargeWeakBad J ω l d g a) :
    ∃ l d g a, RpLeastLargeWeakBad J ω l d g a := by
  obtain ⟨l₀,d₀,g₀,a₀,h₀⟩ := h
  obtain ⟨l,⟨d₁,g₁,a₁,h₁⟩,ml⟩ := rp_least_bounded z h₀.1.1
    (show ∃ d g a, RpLargeWeakBad J ω l₀ d g a from ⟨d₀,g₀,a₀,h₀⟩) (fun u => by
      obtainₛ S,hS := ⟪l ∈ u | ∃ d g a, RpLargeWeakBad(ω,l,d,g,a)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨d,⟨g₂,a₂,h₂⟩,md⟩ := rp_least_bounded z h₁.2.1
    (show ∃ g a, RpLargeWeakBad J ω l d₁ g a from ⟨g₁,a₁,h₁⟩) (fun u => by
      obtainₛ S,hS := ⟪d ∈ u | ∃ g a, RpLargeWeakBad(ω,l,d,g,a)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨g,⟨a₃,h₃⟩,mg⟩ := rp_least_bounded z h₂.2.2.1
    (show ∃ a, RpLargeWeakBad J ω l d g₂ a from ⟨a₂,h₂⟩) (fun u => by
      obtainₛ S,hS := ⟪g ∈ u | ∃ a, RpLargeWeakBad(ω,l,d,g,a)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨a,h,ma⟩ := rp_least_bounded z h₃.2.2.2.1 h₃ (fun u => by
    obtainₛ S,hS := ⟪a ∈ u | RpLargeWeakBad(ω,l,d,g,a)⟫ using J
    exact ⟨S,hS⟩)
  exact ⟨l,d,g,a,h,ml,md,mg,ma⟩

include z in
private theorem rp_minima_equal {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e | ab | ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

theorem rp_least_bad_unique {ω l d g a L D G A : M.Domain}
    (h : RpLeastLargeWeakBad J ω l d g a) (t : RpLeastLargeWeakBad J ω L D G A) :
    l = L ∧ d = D ∧ g = G ∧ a = A := by
  obtain ⟨h,ml,md,mg,ma⟩ := h
  obtain ⟨t,mL,mD,mG,mA⟩ := t
  obtain rfl := rp_minima_equal z h.1.1 t.1.1 ⟨d,g,a,h⟩ ⟨D,G,A,t⟩ ml mL
  obtain rfl := rp_minima_equal z h.2.1 t.2.1 ⟨g,a,h⟩ ⟨G,A,t⟩ md mD
  obtain rfl := rp_minima_equal z h.2.2.1 t.2.2.1 ⟨a,h⟩ ⟨A,t⟩ mg mG
  exact ⟨rfl,rfl,rfl,rp_minima_equal z h.2.2.2.1 t.2.2.2.1 h t ma mA⟩

include z in
private theorem rp_pack_parameters (w : M.Domain) (xs : List M.Domain) :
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

noncomputable abbrev rpLeastLargeWeakBadFormula : Formula 1 5 :=
  rpLeastLargeWeakBad_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

private theorem rpLeastLargeWeakBad_closed : rpLeastLargeWeakBadFormula.FreeClosed :=
  rpLeastLargeWeakBad_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    rfl rfl rfl rfl rfl

noncomputable abbrev rpTwoChartFormula : Formula 1 8 :=
  rpTwoChart_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)

private theorem rpTwoChart_closed : rpTwoChartFormula.FreeClosed :=
  rpTwoChart_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) rfl rfl rfl rfl rfl rfl rfl rfl

/-- Adkisson--Ben Neria's weak-class bound from ordinary rank Berkeley,
with all parameter-fixing requirements discharged. We fix the
lexicographically first bad ordinal tuple, use the actual Ketonen
rank layer to fix its ultrafilter, then reflect the canonical chart. -/
theorem rp_no_large_weak_class {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ ∃ l d g a, RpLargeWeakBad J ω l d g a := by
  intro bad
  obtain ⟨l,d,g,a,least⟩ := rp_least_bad_exists z bad
  obtain ⟨rb,od,og,oa,L,U,S,r,η,q,β,layer,UL,charts,large⟩ := least.1
  obtain ⟨R,T,ch,wc⟩ := charts
  obtain ⟨K,rel,rank,rankData,read⟩ := layer
  obtain ⟨UK,ult,ua⟩ := (read U).mp UL
  have uf : Maximal_d (ℳ := M) d U := ult
  obtain ⟨_,_,ufwf⟩ := (rankData.1 U).mp UK
  have wf : ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z d ξ U :=
    fun ξ oξ => (ketReducedWf_iff z).mp (ufwf ξ oξ)
  have layer' : KetRankLayer J d a L := ⟨K,rel,rank,rankData,read⟩
  have least' : RpLeastLargeWeakBad J ω l d g a := least
  obtain ⟨ξ,oξ,_,test⟩ := uniform_reduced_wellfounded_test_bound z od
  let ps : List M.Domain := [l,d,g,a,L,U,S,r,η,q,β,ξ]
  obtain ⟨p,hp⟩ := rp_pack_parameters z ω ps
  let ql : Lr_formula := ⟨3,ketRankLayerFormula,by decide⟩
  let qb : Lr_formula := ⟨5,rpLeastLargeWeakBadFormula,rpLeastLargeWeakBad_closed⟩
  let qc : Lr_formula := ⟨8,rpTwoChartFormula,rpTwoChart_closed⟩
  obtain ⟨α,V,rk,lim,pV,ref⟩ := ZF.lr_finite_l J z [ql,qb,qc] p
  have tr := v_transitive_l J rk
  have loc := hp V tr pV
  have lV : M.mem l V := loc l (by simp [ps])
  have dV : M.mem d V := loc d (by simp [ps])
  have gV : M.mem g V := loc g (by simp [ps])
  have aV : M.mem a V := loc a (by simp [ps])
  have LV : M.mem L V := loc L (by simp [ps])
  have SV : M.mem S V := loc S (by simp [ps])
  have rV : M.mem r V := loc r (by simp [ps])
  have ηV : M.mem η V := loc η (by simp [ps])
  have qV : M.mem q V := loc q (by simp [ps])
  have βV : M.mem β V := loc β (by simp [ps])
  have ξV : M.mem ξ V := loc ξ (by simp [ps])
  have lα := ZF.v_ordinal_height_l z rk rb.1 lV
  obtain ⟨c,R0,j,k,k',src,map,wk,kl,ke,moved,ok,fixed⟩ := rb.2.2 ω rb.2.1 α V lα rk
  obtain ⟨l',_,le⟩ := map.1.1.2.2 l lV
  obtain ⟨d',_,de⟩ := map.1.1.2.2 d dV
  obtain ⟨g',_,ge⟩ := map.1.1.2.2 g gV
  obtain ⟨a',_,ae⟩ := map.1.1.2.2 a aV
  let env (ll dd gg aa : M.Domain) : Env M 5 := 
    ⟨Fin.cases ω (Fin.cases ll (Fin.cases dd (Fin.cases gg (fun _ => aa)))),fun _ => ω⟩
  have transfer := graph_reflected_transfer z hw tr src map rpLeastLargeWeakBadFormula
    rpLeastLargeWeakBad_closed (ref qb (by simp)) (env l d g a) (env l' d' g' a')
    (Fin.cases (fixed ω wk) (Fin.cases le (Fin.cases de (Fin.cases ge (fun _ => ae)))))
  rw [rpLeastLargeWeakBad_sat_l J z.1,rpLeastLargeWeakBad_sat_l J z.1] at transfer
  obtain ⟨el,ed,eg,ea⟩ := rp_least_bad_unique z least' (transfer.mp least')
  have df : Rd_entry_d d d j := ed.symm ▸ de
  have gf : Rd_entry_d g g j := eg.symm ▸ ge
  have af : Rd_entry_d a a j := ea.symm ▸ ae
  obtain ⟨_,points⟩ := ketonen_rank_layer_reflected_fixed z hw rk lim src map od df af oξ ξV test
    layer' LV (ref ql (by simp))
  have uf' := points U UL
  obtain ⟨S',_,Se⟩ := map.1.1.2.2 S SV
  obtain ⟨r',_,re⟩ := map.1.1.2.2 r rV
  obtain ⟨η',_,ηe⟩ := map.1.1.2.2 η ηV
  obtain ⟨q',_,qe⟩ := map.1.1.2.2 q qV
  obtain ⟨β',_,be⟩ := map.1.1.2.2 β βV
  let envC (SS rr ee qq bb : M.Domain) : Env M 8 :=
    ⟨Fin.cases d (Fin.cases g (Fin.cases U (Fin.cases SS (Fin.cases rr (Fin.cases ee
      (Fin.cases qq (fun _ => bb))))))),fun _ => d⟩
  have ctrans := graph_reflected_transfer z hw tr src map rpTwoChartFormula rpTwoChart_closed
    (ref qc (by simp)) (envC S r η q β) (envC S' r' η' q' β')
    (Fin.cases df (Fin.cases gf (Fin.cases uf' (Fin.cases Se (Fin.cases re (Fin.cases ηe
      (Fin.cases qe (fun _ => be))))))))
  rw [rpTwoChart_sat_l J z.1,rpTwoChart_sat_l J z.1] at ctrans
  obtain ⟨eS,er,eη,eq,eb⟩ := rp_two_chart_unique z (wf g og) uf.1
    ⟨R,T,ch,wc⟩ (ctrans.mp ⟨R,T,ch,wc⟩)
  obtain ⟨B,BU,readB⟩ := rp_fixed_locus_large z hw rk lim src map od df oξ ξV test uf' uf wf
  have βk := rp_weak_rank_below_crit z hw rk src map gV ch wc uf (eS.symm ▸ Se)
    (eq.symm ▸ qe) (eb.symm ▸ be) BU (fun x xB => ((readB x).mp xB).2) ok ke moved
  have βl := rb.1.transitive k kl β βk
  exact large.elim (fun lb => KP.mem_irrefl_d (ZF.modelsKP z) l (rb.1.transitive β βl l lb))
    (fun e => KP.mem_irrefl_d (ZF.modelsKP z) l ((z.1.eq_of_same_members l β e).symm ▸ βl))

/-- The size of the actual weak ordinal code is strictly below a rank
Berkeley cardinal, not just below some arbitrary external bound. -/
theorem rp_weak_class_bound_of_rankBerkeley {ω lam D γ W S R r η T q β : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (od : M.IsOrdinal D) (og : M.IsOrdinal γ)
    (ult : Maximal_d (ℳ := M) D W)
    (wf : ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z D ξ W)
    (ch : RpReducedChart J D γ W S R r η) (wc : RpWeakChart J W S r T q β) :
    M.mem β lam := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) wc.2.1 rb.1 with e | lt | gt
  · exfalso
    obtain ⟨K,G,ν,h,allK,read,wfK,on,fh,onto,wr⟩ := ketonen_rank_graph z od
    have WK := (allK W).mpr ⟨ult.1,ult.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr (wf ξ oξ)⟩
    obtain ⟨a,aν,wa⟩ := fh.2.2 W WK
    obtainₛ L,hL := ⟪U ∈ K | KetMaximal(D,U) ∧ rd_entry0_sat_l(U,a,h)⟫ using J
    have layer : KetRankLayer J D a L := ⟨K,G,h,⟨allK,read,wr⟩,fun _ => Iff.rfl.trans (hL _)⟩
    exact rp_no_large_weak_class z hw ⟨lam,D,γ,a,rb,od,og,on.mem aν,L,W,S,r,η,q,β,layer,
      (hL W).mpr ⟨WK,ult,wa⟩,⟨R,T,ch,wc⟩,.inr (e ▸ fun _ => Iff.rfl)⟩
  · exact lt
  · exfalso
    obtain ⟨K,G,ν,h,allK,read,wfK,on,fh,onto,wr⟩ := ketonen_rank_graph z od
    have WK := (allK W).mpr ⟨ult.1,ult.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr (wf ξ oξ)⟩
    obtain ⟨a,aν,wa⟩ := fh.2.2 W WK
    obtainₛ L,hL := ⟪U ∈ K | KetMaximal(D,U) ∧ rd_entry0_sat_l(U,a,h)⟫ using J
    have layer : KetRankLayer J D a L := ⟨K,G,h,⟨allK,read,wr⟩,fun U => hL U⟩
    exact rp_no_large_weak_class z hw ⟨lam,D,γ,a,rb,od,og,on.mem aν,L,W,S,r,η,q,β,layer,
      (hL W).mpr ⟨WK,ult,wa⟩,⟨R,T,ch,wc⟩,.inl gt⟩

set_predicate RpTagEncoding / rpTagEncoding_m (γ I i t s) in M :=
  ⟪∀ x ∈ γ, ∃ a b p, rd_entry0_sat_l(x,a,t) ∧ kpair0_sat_l(p,i,a) ∧
      rd_entry0_sat_l(p,b,I) ∧ rd_entry0_sat_l(x,b,s)⟫

set_predicate RpTagDecode / rpTagDecode_m (γ I P h s a) in M :=
  ⟪∃ p ∈ P, ∃ i t, kpair0_sat_l(p,i,t) ∧ RpTagEncoding(γ,I,i,t,s) ∧ rd_entry0_sat_l(p,a,h)⟫

/-- Absorb the small weak index into the ordinal-valued function,
using a single ZF infinite-cardinal product injection. -/
theorem rp_absorb_weak_index {ω γ β F P h η e : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal J ω γ)
    (sub : M.MemberSubset β γ) (xγ : M.mem e γ)
    (space : M.IsFunctionSpace J F γ γ)
    (prod : ∀ p, M.mem p P ↔ ∃ i t, M.mem i β ∧ M.mem t F ∧ KPair_d M p i t)
    (hf : M.IsSetFunctionFromTo J h P η) (onto : M.IsSetSurjectiveOnto J h P η)
    (a₀ : M.Domain) (a₀η : M.mem a₀ η) :
    ∃ H, M.IsSetFunctionFromTo J H F η ∧ M.IsSetSurjectiveOnto J H F η := by
  let kp := ZF.modelsKP z
  obtainₛ Q,hQ := ⟪γ × γ⟫ using J
  obtain ⟨id,hid⟩ := ZF.exists_inclusionInjection z J (show M.MemberSubset γ γ from fun _ x => x)
  obtain ⟨I,jI⟩ := ZF.infinite_product_l J z hw inf ⟨id,hid⟩ ⟨id,hid⟩ hQ
  have jf := jI.1
  have encode (i t : M.Domain) (iβ : M.mem i β) (tF : M.mem t F) :
      ∃ s, M.mem s F ∧ RpTagEncoding (M := M) γ I i t s := by
    have tf := (space t).mp tF
    obtainₛ s,sf,rs := ⟪x ∈ γ ↦ b ∈ γ |
      ∃ a p, rd_entry0_sat_l(x,a,t) ∧ kpair0_sat_l(p,i,a) ∧ rd_entry0_sat_l(p,b,I)⟫ using J
    case total =>
      intro x xγ
      obtain ⟨a,aγ,xa⟩ := tf.2.2 x xγ
      obtain ⟨p,pi⟩ := (kp_pair_l kp).total i a
      obtain ⟨b,_,pb⟩ := jf.2.2 p ((hQ p).mpr ⟨i,sub i iβ,a,aγ,pi⟩)
      exact ⟨b,a,p,xa,pi,pb⟩
    case unique =>
      intro x _ b c hb hc
      obtain ⟨a,p,xa,pi,pb⟩ := hb
      obtain ⟨d,q,xd,qi,qc⟩ := hc
      obtain rfl := tf.1.2 x a d xa xd
      obtain rfl := kpair_unique_l M z.1 pi qi
      exact jf.1.2 p b c pb qc
    case bound =>
      intro _ _ _ h
      exact jf.output_mem_of_pairMember h.choose_spec.choose_spec.2.2
    refine ⟨s,(space s).mpr sf,fun x xγ => ?_⟩
    obtain ⟨b,_,xb⟩ := sf.2.2 x xγ
    obtain ⟨_,a,p,xa,pi,pb⟩ := (rs x b).mp xb
    exact ⟨a,b,p,xa,pi,pb,xb⟩
  have decode_unique (s i j t u : M.Domain)
      (tF : M.mem t F) (uF : M.mem u F) (sF : M.mem s F)
      (a : RpTagEncoding (M := M) γ I i t s) (b : RpTagEncoding (M := M) γ I j u s) :
      i = j ∧ t = u := by
    have sf := (space s).mp sF
    have tf := (space t).mp tF
    have uf := (space u).mp uF
    have row (x : M.Domain) (xγ : M.mem x γ) : i = j ∧ ∀ c d, M.PairMember J x c t → M.PairMember J x d u → c = d := by
      obtain ⟨v,w,p,xv,piv,pw,xw⟩ := a x xγ
      obtain ⟨v',w',p',xv',pjv',p'w',xw'⟩ := b x xγ
      obtain rfl := sf.1.2 x w w' xw xw'
      obtain rfl := jI.2 p p' w pw p'w'
      obtain ⟨e,ev⟩ := kpair_injective_l M piv pjv'
      exact ⟨e,fun c d xc xd => (tf.1.2 x c v xc xv).trans
        (ev.trans (uf.1.2 x d v' xd xv').symm)⟩
    refine ⟨(row e xγ).1,tf.1.1.eq_of_pairMember_iff z.1 uf.1.1 (fun x v => ?_)⟩
    constructor
    · intro xv
      have xγ := tf.input_mem_of_pairMember xv
      obtain ⟨w,_,xw⟩ := uf.2.2 x xγ
      exact ((row x xγ).2 v w xv xw).symm ▸ xw
    · intro xv
      have xγ := uf.input_mem_of_pairMember xv
      obtain ⟨w,_,xw⟩ := tf.2.2 x xγ
      exact ((row x xγ).2 w v xw xv) ▸ xw
  obtainₛ H,Hf,hread := ⟪s ∈ F ↦ a ∈ η |
    RpTagDecode(γ,I,P,h,s,a) ∨ (a = a₀ ∧ ∀ b, ¬ RpTagDecode(γ,I,P,h,s,b))⟫ using J
  case total =>
    intro s sF
    by_cases e : ∃ a, RpTagDecode (M := M) γ I P h s a
    · obtain ⟨a,dec⟩ := e
      exact ⟨a,.inl dec⟩
    · exact ⟨a₀,.inr ⟨rfl,fun b d => e ⟨b,d⟩⟩⟩
  case unique =>
    intro s sF a b ha hb
    rcases ha with ha | ⟨rfl,ha⟩
    · rcases hb with hb | ⟨rfl,hb⟩
      · obtain ⟨p,pP,i,t,pit,da,pa⟩ := ha
        obtain ⟨p',p'P,j,u,p'ju,db,p'b⟩ := hb
        obtain ⟨i',t',_,t'F,pit'⟩ := (prod p).mp pP
        obtain ⟨j',u',_,u'F,p'ju'⟩ := (prod p').mp p'P
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M pit pit'
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M p'ju p'ju'
        obtain ⟨rfl,rfl⟩ := decode_unique s i j t u t'F u'F sF da db
        obtain rfl := kpair_unique_l M z.1 pit p'ju
        exact hf.1.2 p a b pa p'b
      · exact (hb a ha).elim
    · rcases hb with hb | ⟨rfl,_⟩
      · exact (ha b hb).elim
      · rfl
  case bound =>
    intro s a _ h'
    rcases h' with ⟨p,_,_,_,_,_,pa⟩ | ⟨rfl,_⟩
    · exact hf.output_mem_of_pairMember pa
    · exact a₀η
  refine ⟨H,Hf,fun a aη => ?_⟩
  obtain ⟨p,pP,pa⟩ := onto a aη
  obtain ⟨i,t,iβ,tF,pit⟩ := (prod p).mp pP
  obtain ⟨s,sF,enc⟩ := encode i t iβ tF
  exact ⟨s,sF,(hread s a).mpr ⟨sF,.inl ⟨p,pP,i,t,pit,enc,pa⟩⟩⟩

/-- Adkisson--Ben Neria, Theorem 2, for an actual ordinal carrier in
a model of ZF with a rank Berkeley cardinal: the internal ordinary
reduced order type is a surjective image of the internal γ→γ space.
No well-foundedness of the model in the metatheory is required. -/
theorem rp_ordinal_reduced_power_bound {ω lam δ γ : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (od : M.IsOrdinal δ) (ig : M.IsInfiniteCardinal J ω γ) (lg : M.mem lam γ)
    {W : M.Domain} (ult : Maximal_d (ℳ := M) δ W)
    (wf : ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ W) :
    ∃ S R r η F h, RpReducedChart J δ γ W S R r η ∧
      M.IsFunctionSpace J F γ γ ∧ M.IsSetFunctionFromTo J h F η ∧
      M.IsSetSurjectiveOnto J h F η := by
  let kp := ZF.modelsKP z
  have og := ig.1.1
  obtain ⟨S,R,r,η,ch⟩ := rp_reduced_chart_exists z (wf γ og)
  obtain ⟨T,q,β,wc⟩ := rp_weak_chart_exists z ch ult.1
  have bLam := rp_weak_class_bound_of_rankBerkeley z hw rb od og ult wf ch wc
  have bγ := og.transitive lam lg β bLam
  have eγ := og.transitive lam lg ω rb.2.1
  obtain ⟨F,P,h,space,prod,hf,onto⟩ := rp_weak_chart_surjection z ch wc og eγ ult
  obtainₛ (point) constMap,cf,read :=  ⟪x ∈ δ ↦ a ∈ γ | a = ω⟫ using J
  have cS := (ch.1 constMap).mpr (fn0_of_function_l kp cf)
  obtain ⟨v,vη,cv⟩ := (fn0_function_l kp ch.2.2.2.1).2.2 constMap cS
  obtain ⟨H,Hf,Hon⟩ := rp_absorb_weak_index z hw ig (og.transitive β bγ) eγ
    space prod hf onto v vη
  exact ⟨S,R,r,η,F,H,ch,space,Hf,Hon⟩

section CountLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate RpCountSection / rpCountSection_m (h x ν C) in M :=
  ⟪∀ i, i ∈ C ↔ i ∈ ν ∧ ∃ A, rd_entry0_sat_l(i,A,h) ∧ x ∈ A⟫
set_predicate RpCountValue / rpCountValue_m[𝒞] (h x ν a) in M using I :=
  ⟪∃ C r, RpCountSection(h,x,ν,C) ∧ Or_subset_rank_d(C,a,r)⟫
set_predicate RpCountFunction / rpCountFunction_m[𝒞] (h δ κ ν f) in M using I :=
  ⟪fn0_sat_l(δ,κ,f) ∧ ∀ x ∈ δ, ∀ a, rd_entry0_sat_l(x,a,f) → RpCountValue(h,x,ν,a)⟫
set_predicate RpCountRank / rpCountRank_m[𝒞] (h δ κ r ν a) in M using I :=
  ⟪∃ f, RpCountFunction(h,δ,κ,ν,f) ∧ rd_entry0_sat_l(f,a,r)⟫
end CountLanguage

theorem rp_count_value_exists {h x ν : M.Domain} (oν : M.IsOrdinal ν) :
    ∃ a, RpCountValue J h x ν a := by
  obtainₛ C,hC := ⟪i ∈ ν | ∃ A, rd_entry0_sat_l(i,A,h) ∧ x ∈ A⟫
  obtain ⟨τ,r,rank⟩ := or_subset_rank_l J z oν (fun i iC => ((hC i).mp iC).1)
  exact ⟨τ,C,r,hC,rank⟩

theorem rp_count_value_unique {h x ν a b : M.Domain}
    (oν : M.IsOrdinal ν) (ca : RpCountValue J h x ν a) (cb : RpCountValue J h x ν b) :
    a = b := by
  obtain ⟨C,r,hC,ra⟩ := ca
  obtain ⟨D,s,hD,rb⟩ := cb
  have cut : ∀ i, M.mem i D ↔ M.mem i C ∧ M.mem i ν := by
    intro i
    exact (hD i).trans ⟨fun h => ⟨(hC i).mpr h,h.1⟩,fun h => (hC i).mp h.1⟩
  apply z.1.eq_of_same_members
  intro i
  constructor
  · intro ia
    obtain ⟨v,vC,vi⟩ := ra.2.1.2 i ia
    obtain ⟨j,jb,vj⟩ := rb.2.1.1.1.2.2 v ((cut v).mpr ⟨vC,((hC v).mp vC).1⟩)
    exact (or_subset_rank_restrict_l J z oν cut ra rb vi vj).symm ▸ jb
  · intro ib
    obtain ⟨v,vD,vi⟩ := rb.2.1.2 i ib
    obtain ⟨j,ja,vj⟩ := ra.2.1.1.1.2.2 v ((cut v).mp vD).1
    exact or_subset_rank_restrict_l J z oν cut ra rb vj vi ▸ ja

theorem rp_count_value_lt {h x ν μ a b A : M.Domain}
    (oμ : M.IsOrdinal μ) (νμ : M.mem ν μ)
    (νA : M.PairMember J ν A h) (xA : M.mem x A)
    (ca : RpCountValue J h x ν a) (cb : RpCountValue J h x μ b) :
    M.mem a b := by
  obtain ⟨C,r,hC,ra⟩ := ca
  obtain ⟨D,s,hD,rb⟩ := cb
  have cut : ∀ i, M.mem i C ↔ M.mem i D ∧ M.mem i ν := by
    intro i
    exact (hC i).trans ⟨fun h => ⟨(hD i).mpr ⟨oμ.transitive ν νμ i h.1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,((hD i).mp h.1).2⟩⟩
  have νD := (hD ν).mpr ⟨νμ,A,νA,xA⟩
  obtain ⟨c,cb',νc⟩ := rb.2.1.1.1.2.2 ν νD
  have eq : a = c := z.1.eq_of_same_members a c (fun i => ⟨fun ia => by
    obtain ⟨v,vC,vi⟩ := ra.2.1.2 i ia
    obtain ⟨j,_,vj⟩ := rb.2.1.1.1.2.2 v ((cut v).mp vC).1
    have e := or_subset_rank_restrict_l J z (oμ.mem νμ) cut rb ra vj vi
    exact (rb.2.2 ν c νc i).mpr ⟨v,((cut v).mp vC).1,((cut v).mp vC).2,e ▸ vj⟩,
    fun ic => by
      obtain ⟨v,vD,vν,vi⟩ := (rb.2.2 ν c νc i).mp ic
      obtain ⟨j,ja,vj⟩ := ra.2.1.1.1.2.2 v ((cut v).mpr ⟨vD,vν⟩)
      exact or_subset_rank_restrict_l J z (oμ.mem νμ) cut rb ra vi vj ▸ ja⟩)
  exact eq.symm ▸ cb'

/-- Actual local κ-sparsity suffices to rank each principal initial row
below κ. This is the content of the regular-family condition, not a
consequence of merely knowing a homogeneous cofinality. -/
theorem rp_sparse_count_bound {δ κ ρ W h x ν a : M.Domain}
    (oκ : M.IsOrdinal κ) (oρ : M.IsOrdinal ρ) (νρ : M.mem ν ρ)
    (xδ : M.mem x δ)
    (sparse : ∀ x B, M.mem x δ → M.MemberSubset B ρ →
      (∀ i, M.mem i B → ∃ A, M.mem A W ∧ M.PairMember J i A h ∧ M.mem x A) →
      ¬ M.CardinalLessOrEqual J κ B)
    (hf : M.IsSetFunctionFromTo J h ρ W) (cv : RpCountValue J h x ν a) :
    M.mem a κ := by
  obtain ⟨C,r,hC,rank⟩ := cv
  have Cρ : M.MemberSubset C ρ := fun i iC => oρ.transitive ν νρ i ((hC i).mp iC).1
  have no := sparse x C xδ Cρ (fun i iC => by
    obtain ⟨_,A,iA,xA⟩ := (hC i).mp iC
    exact ⟨A,hf.output_mem_of_pairMember iA,iA,xA⟩)
  obtain ⟨j,jb,read⟩ := ZF.exists_inverseBijectionWithPairs z J rank.2.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rank.1 oκ with eq | lt | gt
  · exact (no ⟨j,eq ▸ jb.1⟩).elim
  · exact lt
  · obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection z J (rank.1.transitive κ gt)
    exact (no (ZF.exists_compositionInjection z J ki jb.1)).elim

/-- Adkisson--Ben Neria's regular-family construction gives an actual
ordinal injection ρ→otp(κ^δ/U). Each row is produced by Replacement
from its uniquely determined initial-segment order type. -/
theorem rp_sparse_family_long_sequence {δ κ ρ W h S R r η : M.Domain}
    (oκ : M.IsOrdinal κ) (oρ : M.IsOrdinal ρ)
    (ult : Maximal_d (ℳ := M) δ W)
    (hf : M.IsSetFunctionFromTo J h ρ W)
    (ch : RpReducedChart J δ κ W S R r η)
    (sparse : ∀ x B, M.mem x δ → M.MemberSubset B ρ →
      (∀ i, M.mem i B → ∃ A, M.mem A W ∧ M.PairMember J i A h ∧ M.mem x A) →
      ¬ M.CardinalLessOrEqual J κ B) :
    ∃ F, M.IsSetInjectionFromTo J F ρ η ∧
      ∀ ν μ a b, M.PairMember J ν a F → M.PairMember J μ b F → M.mem ν μ → M.mem a b := by
  let kp := ZF.modelsKP z
  have fr := fn0_function_l kp ch.2.2.2.1
  have count (ν : M.Domain) (νρ : M.mem ν ρ) : ∃ f, RpCountFunction J h δ κ ν f := by
    obtainₛ f,ff,read := ⟪x ∈ δ ↦ a ∈ κ | RpCountValue(h,x,ν,a)⟫ using J
    case total => intro x _; exact rp_count_value_exists z (oρ.mem νρ)
    case unique => intro x _ a b ha hb; exact rp_count_value_unique z (oρ.mem νρ) ha hb
    case bound => intro x a xd ha; exact rp_sparse_count_bound z oκ oρ νρ xd sparse hf ha
    exact ⟨f,fn0_of_function_l kp ff,fun x _ a xa => ((read x a).mp xa).2⟩
  have uniq (ν f g : M.Domain) (νρ : M.mem ν ρ)
      (ff : RpCountFunction J h δ κ ν f) (gf : RpCountFunction J h δ κ ν g) : f = g := by
    have ffun := fn0_function_l kp ff.1
    have gfun := fn0_function_l kp gf.1
    apply ffun.1.1.eq_of_pairMember_iff z.1 gfun.1.1
    intro x a
    constructor
    · intro xa
      have xd := ffun.input_mem_of_pairMember xa
      obtain ⟨b,_,xb⟩ := gfun.2.2 x xd
      exact (rp_count_value_unique z (oρ.mem νρ) (ff.2 x xd a xa) (gf.2 x xd b xb)).symm ▸ xb
    · intro xa
      have xd := gfun.input_mem_of_pairMember xa
      obtain ⟨b,_,xb⟩ := ffun.2.2 x xd
      exact rp_count_value_unique z (oρ.mem νρ) (ff.2 x xd b xb) (gf.2 x xd a xa) ▸ xb
  obtainₛ F,Ff,read := ⟪ν ∈ ρ ↦ a ∈ η | RpCountRank(h,δ,κ,r,ν,a)⟫ using J
  case total =>
    intro ν νρ
    obtain ⟨f,ff⟩ := count ν νρ
    obtain ⟨a,_,fa⟩ := fr.2.2 f ((ch.1 f).mpr ff.1)
    exact ⟨a,f,ff,fa⟩
  case unique =>
    intro ν νρ a b ha hb
    obtain ⟨f,ff,fa⟩ := ha
    obtain ⟨g,gf,gb⟩ := hb
    obtain rfl := uniq ν f g νρ ff gf
    exact fr.1.2 f a b fa gb
  case bound =>
    intro ν a _ ha
    exact ha.choose_spec.2 |> fr.output_mem_of_pairMember
  have increasing (ν μ a b : M.Domain) (na : M.PairMember J ν a F) (mb : M.PairMember J μ b F)
      (nm : M.mem ν μ) : M.mem a b := by
    obtain ⟨νρ,f,ff,fa⟩ := (read ν a).mp na
    obtain ⟨μρ,g,gf,gb⟩ := (read μ b).mp mb
    obtain ⟨A,AW,νA⟩ := hf.2.2 ν νρ
    have lt : BelowMod (M := M) W f g := by
      refine ⟨A,AW,fun x xA => ?_⟩
      have xd := ult.1.1 A AW x xA
      obtain ⟨u,_,xu⟩ := (fn0_function_l kp ff.1).2.2 x xd
      obtain ⟨v,_,xv⟩ := (fn0_function_l kp gf.1).2.2 x xd
      exact ⟨u,v,xu,xv,rp_count_value_lt z (oρ.mem μρ) nm νA xA (ff.2 x xd u xu) (gf.2 x xd v xv)⟩
    exact rp_chart_rank_below z ch fa gb lt
  refine ⟨F,⟨Ff,fun ν μ a na ma => ?_⟩,increasing⟩
  rcases oρ.compare_eq_l z.1 (Ff.input_mem_of_pairMember na) (Ff.input_mem_of_pairMember ma) with eq | nm | mn
  · exact eq
  · exact (KP.mem_irrefl_d kp a (increasing ν μ a a na ma nm)).elim
  · exact (KP.mem_irrefl_d kp a (increasing μ ν a a ma na mn)).elim

/-- Actual long κ-regular families cannot occur above the ordinal
reduced-power bound. We require the pointwise sparsity in its literal
set-injection form; no assertion about cofinality supplies it. -/
theorem rp_no_long_sparse_family_of_rankBerkeley {ω lam δ κ ρ W h : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (od : M.IsOrdinal δ) (ik : M.IsInfiniteCardinal J ω κ) (lk : M.mem lam κ)
    (oρ : M.IsOrdinal ρ) (kρ : M.mem κ ρ)
    (ult : Maximal_d (ℳ := M) δ W)
    (wf : ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ W)
    (hf : M.IsSetFunctionFromTo J h ρ W)
    (sparse : ∀ x B, M.mem x δ → M.MemberSubset B ρ →
      (∀ i, M.mem i B → ∃ A, M.mem A W ∧ M.PairMember J i A h ∧ M.mem x A) →
      ¬ M.CardinalLessOrEqual J κ B) :
    ∃ F g, M.IsFunctionSpace J F κ κ ∧ M.IsSetFunctionFromTo J g F ρ ∧
      M.IsSetSurjectiveOnto J g F ρ := by
  obtain ⟨S,R,r,η,F,g,ch,space,gf,onto⟩ := rp_ordinal_reduced_power_bound z hw rb od ik lk ult wf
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

#print axioms rp_reduced_chart_exists
#print axioms rp_reduced_chart_unique
#print axioms rp_chart_rank_eq_iff
#print axioms rp_weak_chart_exists
#print axioms rp_weak_chart_eq_iff
#print axioms rp_weakeq_composition_exists
#print axioms rp_weak_chart_surjection
#print axioms rp_weak_chart_unique
#print axioms rp_map_weak_eq
#print axioms rp_fixed_locus_large
#print axioms rp_weak_rank_below_crit
#print axioms rp_no_large_weak_class
#print axioms rp_weak_class_bound_of_rankBerkeley
#print axioms rp_absorb_weak_index
#print axioms rp_ordinal_reduced_power_bound
#print axioms rp_count_value_lt
#print axioms rp_sparse_count_bound
#print axioms rp_sparse_family_long_sequence
#print axioms rp_no_long_sparse_family_of_rankBerkeley
end Goldberg.Internal
