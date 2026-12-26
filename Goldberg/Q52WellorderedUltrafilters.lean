import Goldberg.Q52MeasureExistence
import YesMetaZFC.SetTheory.Ord.OrderType

/-! Goldberg 3.6: a single well-founded measure yields an actual
wellorderable family of pushforward ultrafilters. We use least reduced
ordinal classes among *all* projection functions, rather than choosing
representatives of their equivalence classes. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate EqualMod / equalMod_m (W f g) in M :=
  ⟪∃ A ∈ W, ∀ x ∈ A, ∃ y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,y,g)⟫

set_predicate WfProjects / wfProjects_m (D δ W f U) in M :=
  ⟪fn0_sat_l(D,δ,f) ∧ ∀ T, T ∈ U ↔ T ⊆ δ ∧
    ∃ A ∈ W, ∀ x, x ∈ A ↔ ∃ y ∈ T, rd_entry0_sat_l(x,y,f)⟫

private theorem modBelow_not_refl {D δ W f : M.Domain}
    (ult : Maximal_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D δ) : ¬ BelowMod W f f := by
  rintro ⟨A,AW,hA⟩
  obtain ⟨x,xa⟩ := ult.2.1 A AW
  obtain ⟨y,t,xy,xt,yt⟩ := hA x xa
  exact KP.mem_irrefl_d (ZF.modelsKP z) t (ff.1.2 x y t xy xt ▸ yt)

private theorem modBelow_trans {D δ W f g h : M.Domain}
    (od : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D W)
    (gf : M.IsSetFunctionFromTo J g D δ)
    (hf : M.IsSetFunctionFromTo J h D δ)
    (fg : BelowMod W f g) (gh : BelowMod W g h) : BelowMod W f h := by
  obtain ⟨A,AW,hA⟩ := fg
  obtain ⟨B,BW,hB⟩ := gh
  obtain ⟨C,CW,cA,cB⟩ := ult.1.2.2.2 A B AW BW
  refine ⟨C,CW,fun x xc => ?_⟩
  obtain ⟨u,v,xu,xv,uv⟩ := hA x (cA x xc)
  obtain ⟨v',t,xv',xt,vt⟩ := hB x (cB x xc)
  obtain rfl := gf.1.2 x v v' xv xv'
  exact ⟨u,t,xu,xt,(od.mem (hf.output_mem_of_pairMember xt)).transitive v vt u uv⟩

private theorem modBelow_equal_trans {D δ W f g h : M.Domain}
    (ult : Maximal_d (ℳ := M) D W) (gf : M.IsSetFunctionFromTo J g D δ)
    (fg : BelowMod W f g) (gh : EqualMod W g h) : BelowMod W f h := by
  obtain ⟨A,AW,hA⟩ := fg
  obtain ⟨B,BW,hB⟩ := gh
  obtain ⟨C,CW,cA,cB⟩ := ult.1.2.2.2 A B AW BW
  refine ⟨C,CW,fun x xc => ?_⟩
  obtain ⟨y,t,xy,xt,yt⟩ := hA x (cA x xc)
  obtain ⟨u,xu,xu'⟩ := hB x (cB x xc)
  obtain rfl := gf.1.2 x t u xt xu
  exact ⟨y,t,xy,xu',yt⟩

private theorem modCompare {D δ W f g : M.Domain}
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

include z in
private theorem projecting_ultrafilter {D δ W f U : M.Domain}
    (ult : Maximal_d (ℳ := M) D W) (pr : WfProjects (M := M) D δ W f U) :
    Maximal_d (ℳ := M) δ U := by
  obtain ⟨V,push,vult⟩ := fi_push_ultra_l J z (fn0_function_l (ZF.modelsKP z) pr.1) ult
  have eq := z.1.eq_of_same_members U V (fun T => (pr.2 T).trans (push T).symm)
  exact eq.symm ▸ vult

include z in
private theorem equalMod_same_projection {D δ W f g U V : M.Domain}
    (ult : Maximal_d (ℳ := M) D W)
    (pf : WfProjects (M := M) D δ W f U) (pg : WfProjects (M := M) D δ W g V)
    (same : EqualMod W f g) : U = V := by
  have ff := fn0_function_l (ZF.modelsKP z) pf.1
  have gf := fn0_function_l (ZF.modelsKP z) pg.1
  have uult := projecting_ultrafilter z ult pf
  have vult := projecting_ultrafilter z ult pg
  obtain ⟨A,AW,hA⟩ := same
  have sub : M.MemberSubset U V := by
    intro T TU
    obtain ⟨td,B,BW,hB⟩ := (pf.2 T).mp TU
    obtain ⟨C,pre⟩ := fe_pull_exists_l J z gf T
    obtain ⟨E,EW,ea,eb⟩ := ult.1.2.2.2 A B AW BW
    have cW : M.mem C W := by
      refine ult.1.2.2.1 E C EW (fun x xe => ?_)
        (fun x xc => ((pre x).mp xc).elim fun y hy => gf.input_mem_of_pairMember hy.2)
      obtain ⟨y,yt,xy⟩ := (hB x).mp (eb x xe)
      obtain ⟨v,xv,xv'⟩ := hA x (ea x xe)
      exact (pre x).mpr ⟨v,(ff.1.2 x y v xy xv) ▸ yt,xv'⟩
    exact (pg.2 T).mpr ⟨td,C,cW,pre⟩
  exact z.1.eq_of_same_members U V (fun T => ⟨sub T,uult.2.2 V vult.1 vult.2.1 sub T⟩)

set_predicate ProjectionBelow / projectionBelow_m (D δ W U V) in M :=
  ⟪∃ f, WfProjects(D,δ,W,f,U) ∧ ∀ g, WfProjects(D,δ,W,g,V) → BelowMod(W,f,g)⟫

/-- All actual ordinal pushforwards of one well-founded ultrafilter are
simultaneously wellorderable. This strengthens the required family
part of Goldberg 3.6, and does not assume any choice of least maps. -/
theorem wellordered_projection_family {D δ W : M.Domain}
    (od : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D W)
    (wf : ReducedWellFoundedOn z D δ W) :
    ∃ L r ν, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal ν ∧ M.Equinumerous J L ν ∧
      ∀ U, M.mem U L ↔ ∃ f, WfProjects (M := M) D δ W f U := by
  let K := ZF.modelsKP z
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ Q,hQ := ⟪𝒫(P)⟫
  obtainₛ L,hL := ⟪U ∈ Q | ∃ f, WfProjects(D,δ,W,f,U)⟫ using J
  have fam (U : M.Domain) : M.mem U L ↔ ∃ f, WfProjects (M := M) D δ W f U :=
    (hL U).trans ⟨And.right,fun h => ⟨(hQ U).mpr (fun T TU =>
      (hP T).mpr ((h.choose_spec.2 T).mp TU).1),h⟩⟩
  obtain ⟨Space,space⟩ := ZF.exists_functionSpace z J D δ
  have minimal (U : M.Domain) (UL : M.mem U L) :
      ∃ f, WfProjects (M := M) D δ W f U ∧
        ∀ g, WfProjects (M := M) D δ W g U → ¬ BelowMod W g f := by
    obtainₛ A,hA := ⟪f ∈ Space | WfProjects(D,δ,W,f,U)⟫ using J
    have memA (f : M.Domain) : M.mem f A ↔ WfProjects (M := M) D δ W f U :=
      (hA f).trans ⟨And.right,fun h => ⟨(space f).mpr (fn0_function_l K h.1),h⟩⟩
    obtain ⟨f,pf⟩ := (fam U).mp UL
    obtain ⟨g,gA,gmin⟩ := wf A (fun t ta => (space t).mp ((hA t).mp ta).1) ⟨f,(memA f).mpr pf⟩
    exact ⟨g,(memA g).mp gA,fun h ph => gmin h ((memA h).mpr ph)⟩
  have irrefl (U : M.Domain) : ¬ ProjectionBelow (M := M) D δ W U U := by
    rintro ⟨f,pf,low⟩
    exact modBelow_not_refl z ult (fn0_function_l K pf.1) (low f pf)
  have trans {U V T : M.Domain} (uv : ProjectionBelow (M := M) D δ W U V)
      (vt : ProjectionBelow (M := M) D δ W V T) :
      ProjectionBelow (M := M) D δ W U T := by
    obtain ⟨f,pf,lowf⟩ := uv
    obtain ⟨g,pg,lowg⟩ := vt
    exact ⟨f,pf,fun h ph => modBelow_trans z od ult (fn0_function_l K pg.1)
      (fn0_function_l K ph.1) (lowf g pg) (lowg h ph)⟩
  have below_min {U V f g : M.Domain} (pf : WfProjects (M := M) D δ W f U)
      (pg : WfProjects (M := M) D δ W g V)
      (min : ∀ t, WfProjects (M := M) D δ W t V → ¬ BelowMod W t g)
      (fg : BelowMod W f g) : ProjectionBelow (M := M) D δ W U V := by
    refine ⟨f,pf,fun h ph => ?_⟩
    have gf := fn0_function_l K pg.1
    have hf := fn0_function_l K ph.1
    rcases modCompare z od ult gf hf with gh | eq | hg
    · exact modBelow_trans z od ult gf hf fg gh
    · exact modBelow_equal_trans z ult gf fg eq
    · exact (min h ph hg).elim
  have compare {U V : M.Domain} (UL : M.mem U L) (VL : M.mem V L) :
      U = V ∨ ProjectionBelow (M := M) D δ W U V ∨ ProjectionBelow (M := M) D δ W V U := by
    obtain ⟨f,pf,mf⟩ := minimal U UL
    obtain ⟨g,pg,mg⟩ := minimal V VL
    rcases modCompare z od ult (fn0_function_l K pf.1) (fn0_function_l K pg.1) with lt | eq | gt
    · exact .inr (.inl (below_min pf pg mg lt))
    · exact .inl (equalMod_same_projection z ult pf pg eq)
    · exact .inr (.inr (below_min pg pf mf gt))
  obtainₛ r,rr,hr := ⟪U,V ∈ L | ProjectionBelow(D,δ,W,U,V)⟫ using J
  have ord : M.IsSetCodedWellOrder J r L := by
    refine ⟨⟨rr.1,⟨fun U _ e => irrefl U ((hr U U).mp e).2.2,?_⟩,?_⟩,?_⟩
    · intro A AL B BL C CL ab bc
      exact (hr A C).mpr ⟨AL,CL,trans ((hr A B).mp ab).2.2 ((hr B C).mp bc).2.2⟩
    · intro U UL V VL
      rcases compare UL VL with eq | lt | gt
      · exact .inl (eq ▸ fun _ => Iff.rfl)
      · exact .inr (.inl ((hr U V).mpr ⟨UL,VL,lt⟩))
      · exact .inr (.inr ((hr V U).mpr ⟨VL,UL,gt⟩))
    · intro S subS nonemptyS
      obtainₛ T,hT := ⟪f ∈ Space | ∃ U ∈ S, WfProjects(D,δ,W,f,U)⟫ using J
      have memT (f : M.Domain) : M.mem f T ↔ ∃ U, M.mem U S ∧ WfProjects (M := M) D δ W f U :=
        (hT f).trans ⟨And.right,fun h => ⟨(space f).mpr (fn0_function_l K h.choose_spec.2.1),h⟩⟩
      obtain ⟨U,US⟩ := nonemptyS
      obtain ⟨f,pf⟩ := (fam U).mp (subS U US)
      obtain ⟨g,gT,gmin⟩ := wf T (fun h h' => (space h).mp ((hT h).mp h').1)
        ⟨f,(memT f).mpr ⟨U,US,pf⟩⟩
      obtain ⟨V,VS,pg⟩ := (memT g).mp gT
      refine ⟨V,VS,fun A AS => ?_⟩
      rcases compare (subS V VS) (subS A AS) with eq | lt | gt
      · exact .inl (eq ▸ fun _ => Iff.rfl)
      · exact .inr ((hr V A).mpr ⟨subS V VS,subS A AS,lt⟩)
      · obtain ⟨h,ph,low⟩ := gt
        exact (gmin h ((memT h).mpr ⟨A,AS,ph⟩) (low g pg)).elim
  obtain ⟨ν,typ,_⟩ := ZF.wellOrderType_existsUnique z J ord
  exact ⟨L,r,ν,ord,typ.isOrdinal z J ord,typ.equinumerous z J ord,fam⟩

/-- Simultaneous form of Goldberg 3.6. Unlike making an external
choice of one extension for each F, this produces a single internally
wellordered family. Every member is a ν-complete well-founded
ultrafilter, and it meets the extension requirement for every actual
ε-complete proper filter on the underlying ordinal. -/
theorem wellordered_extensions_of_fine_source
    {δ ε ν D W C Y : M.Domain}
    (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε) (pow : M.IsPowerSetOf Y δ)
    (ult : Maximal_d (ℳ := M) D W) (compl : OrdComplete z ν W)
    (wf : ReducedWellFoundedOn z D δ W) (CW : M.mem C W)
    (small : ∀ σ, M.mem σ C → ∃ P, M.IsPowerSetOf P σ ∧
      ¬ M.CardinalLessOrEqual J ε P)
    (fine : ∀ B, M.mem B Y → ∃ A, M.mem A W ∧ ∀ σ, M.mem σ A → M.mem B σ) :
    ∃ L r τ, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧ M.Equinumerous J L τ ∧
      (∀ U, M.mem U L →
        Maximal_d (ℳ := M) δ U ∧ OrdComplete z ν U ∧ ReducedWellFoundedOn z δ δ U) ∧
      (∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
        ∃ U, M.mem U L ∧ M.MemberSubset F U) := by
  let K := ZF.modelsKP z
  obtain ⟨L,r,τ,ord,oτ,equi,fam⟩ := wellordered_projection_family z od ult wf
  refine ⟨L,r,τ,ord,oτ,equi,?_,?_⟩
  · intro U UL
    obtain ⟨f,pr⟩ := (fam U).mp UL
    have ff := fn0_function_l K pr.1
    exact ⟨projecting_ultrafilter z ult pr,push_ordinal_complete z ff pr.2 ult.1 compl,
      push_reduced_wellfounded z ff pr.2 wf⟩
  · intro F fil proper complete
    have hit (σ : M.Domain) (hs : M.mem σ C) :
        ∃ a, M.mem a δ ∧ KHit (M := M) F σ a := by
      obtain ⟨P,pP,no⟩ := small σ hs
      obtainₛ T,hT := ⟪B ∈ σ | B ∈ F⟫
      obtainₛ Q,hQ := ⟪𝒫(T)⟫
      have qP : M.MemberSubset Q P := fun A AQ =>
        (pP A).mpr fun x hx => ((hT x).mp ((hQ A).mp AQ x hx)).1
      have noQ : ¬ M.CardinalLessOrEqual J ε Q := by
        rintro ⟨g,gi⟩
        obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J qP
        exact no (ZF.exists_compositionInjection z J gi hi)
      obtain ⟨A,AF,sub⟩ := ordinal_filter_small_family_intersection z od oe fil complete
        (fun B BT => ((hT B).mp BT).2) hQ noQ
      obtain ⟨a,aA⟩ := proper A AF
      exact ⟨a,fil.1 A AF a aA,fun B BS BF => sub B ((hT B).mpr ⟨BS,BF⟩) a aA⟩
    obtain ⟨f,ff,pull⟩ := ordinal_filter_katetov z od fil proper ult.1 CW hit
      (fun B BF => fine B ((pow B).mpr (fil.1 B BF)))
    obtain ⟨U,push,_⟩ := fi_push_ultra_l J z ff ult
    refine ⟨U,(fam U).mpr ⟨f,fn0_of_function_l K ff,push⟩,fun B BF => (push B).mpr ?_⟩
    obtain ⟨A,AW,pre⟩ := pull B BF
    exact ⟨fil.1 B BF,A,AW,pre⟩

end Goldberg.Internal
#print axioms Goldberg.Internal.wellordered_projection_family
#print axioms Goldberg.Internal.wellordered_extensions_of_fine_source
