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

#print axioms rp_reduced_chart_exists
#print axioms rp_reduced_chart_unique
#print axioms rp_chart_rank_eq_iff
#print axioms rp_weak_chart_exists
#print axioms rp_weak_chart_eq_iff
#print axioms rp_weakeq_composition_exists
#print axioms rp_weak_chart_surjection
end Goldberg.Internal
