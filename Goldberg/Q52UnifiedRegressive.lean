import Goldberg.Q52SingularASCAtomPartition
import Goldberg.Q52CompletenessSpectrum
import Goldberg.Q52RankFamilyIntersection
import Goldberg.Q52HighAtomCapture
import Goldberg.Q52RegularStructure

/-! A genuine choice-free alternative on high singular ASC successors:
either an ordinary club atom on E_omega is normal, or there is one
actual regressive graph whose bounded initial fibers on E_omega
are all nonstationary. The second branch itself is not contradictory
in ZF. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate TotalUnboundedRegressive / totalUnboundedRegressive_m (μ U f) in M :=
  ⟪fn0_sat_l(μ,μ,f) ∧
    (∀ a ∈ μ, ∀ y ∈ μ, rd_entry0_sat_l(a,y,f) →
      (∃ t ∈ a, t ∈ a) → y ∈ a) ∧
    ∀ b ∈ μ, ∃ A ∈ U, ∀ a ∈ A, ∃ y ∈ μ,
      rd_entry0_sat_l(a,y,f) ∧ b ∈ y⟫

/-- Non-normality at a fully complete ultrafilter on a regular cardinal
has a total ordinal-valued witness with genuinely unbounded values
modulo the measure. There is no choice of representatives. -/
theorem nonnormal_total_unbounded_regressive {ω μ U : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal J μ)
    (ult : Maximal_d (ℳ := M) μ U) (comp : OrdComplete z μ U)
    (bad : ¬ OrdNormal z μ U) :
    ∃ f, TotalUnboundedRegressive (M := M) μ U f := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have witness : ∃ S f, M.mem S U ∧ M.IsSetFunctionFromTo J f S μ ∧
      (∀ a b, M.mem a S → M.PairMember J a b f → M.mem b a) ∧
      ¬ ∃ b H, M.mem b μ ∧ M.mem H U ∧ M.MemberSubset H S ∧
        ∀ x y, M.mem x H → M.PairMember J x y f → M.mem y b := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply full_complete_weak_normal_is_normal z ult comp
    intro S f SU ff rf
    apply Classical.byContradiction
    exact fun nb => no ⟨S,f,SU,ff,rf,nb⟩
  obtain ⟨S,f,SU,ff,rf,unbd⟩ := witness
  have sμ := ult.1.1 S SU
  obtain ⟨zero,ze,zw⟩ := hw.1.1
  have zd := om.transitive ω wm zero zw
  have oz := om.mem zd
  have zeroBelow (a : M.Domain) (am : M.mem a μ) (ne : ∃ t, M.mem t a) : M.mem zero a := by
    rcases om.compare_eq_l z.1 zd am with eq | lt | gt
    · obtain ⟨t,ta⟩ := ne
      exact (ze t (eq.symm ▸ ta)).elim
    · exact lt
    · exact (ze a gt).elim
  obtainₛ g,gf,gr := ⟪a ∈ μ ↦ y ∈ μ |
    (a ∈ S ∧ rd_entry0_sat_l(a,y,f)) ∨ (a ∉ S ∧ y = zero)⟫ using J
  · intro a am
    by_cases aS : M.mem a S
    · obtain ⟨y,_,ay⟩ := ff.2.2 a aS
      exact ⟨y,.inl ⟨aS,ay⟩⟩
    · exact ⟨zero,.inr ⟨aS,rfl⟩⟩
  · intro a _ x y hx hy
    rcases hx with ⟨aS,ax⟩ | ⟨aS,ex⟩ <;> rcases hy with ⟨aS',ay⟩ | ⟨aS',ey⟩
    · exact ff.1.2 a x y ax ay
    · exact (aS' aS).elim
    · exact (aS aS').elim
    · exact ex.trans ey.symm
  · intro a y _ hy
    exact hy.elim (fun h => ff.output_mem_of_pairMember h.2) (fun h => h.2.symm ▸ zd)
  refine ⟨g,fn0_of_function_l kp gf,fun a am y _ ay ne => ?_,?_⟩
  · rcases ((gr a y).mp ay).2 with ⟨aS,af⟩ | ⟨_,eq⟩
    · exact rf a y aS af
    · exact eq.symm ▸ zeroBelow a am (ne.imp fun _ h => h.1)
  · intro b bμ
    obtainₛ B,hB := ⟪a ∈ S | ∃ y ∈ μ, rd_entry0_sat_l(a,y,f) ∧ b ∈ y⟫ using J
    obtainₛ D,hD := ⟪a ∈ μ | a ∉ B⟫
    obtainₛ P,pow := ⟪𝒫(μ)⟫
    have Bsub : M.MemberSubset B μ := fun a aB => sμ a ((hB a).mp aB).1
    rcases maximal_decides_d kp pow ult Bsub hD with BU | DU
    · exact ⟨B,BU,fun a aB => by
        obtain ⟨aS,y,yμ,ay,by'⟩ := (hB a).mp aB
        exact ⟨y,yμ,(gr a y).mpr ⟨sμ a aS,.inl ⟨aS,ay⟩⟩,by'⟩⟩
    · obtain ⟨H,HU,HS,HD⟩ := ult.1.2.2.2 S D SU DU
      obtain ⟨c,cμ,bc⟩ := reg.isLimitOrdinal.2.2 b bμ
      exact (unbd ⟨c,H,cμ,HU,HS,fun a y aH ay => by
        have yμ := ff.output_mem_of_pairMember ay
        have no := ((hD a).mp (HD a aH)).2
        rcases om.compare_eq_l z.1 yμ bμ with eq | yb | by'
        · exact eq.symm ▸ bc
        · exact (om.mem cμ).transitive b bc y yb
        · exact (no ((hB a).mpr ⟨HS a aH,y,yμ,ay,by'⟩)).elim⟩).elim

set_predicate RegressiveOptionRow / regressiveOptionRow_m (μ E e P i T) in M :=
  ⟪∃ U, rd_entry0_sat_l(i,U,e) ∧
    ∀ f, f ∈ T ↔ f ∈ P ∧ (E ∈ U → TotalUnboundedRegressive(μ,U,f))⟫

set_predicate UnboundedValueSet / unboundedValueSet_m (μ f b B) in M :=
  ⟪∀ a, a ∈ B ↔ a ∈ μ ∧ ∃ y ∈ μ, rd_entry0_sat_l(a,y,f) ∧ b ∈ y⟫

set_predicate ActiveRegressiveValue / activeRegressiveValue_m (μ E h W a y) in M :=
  ⟪∃ U A f, E ∈ U ∧ rd_entry0_sat_l(U,A,h) ∧ a ∈ A ∧
    f ∈ W ∧ TotalUnboundedRegressive(μ,U,f) ∧ rd_entry0_sat_l(a,y,f)⟫

set_predicate UnifiedRegressiveValue / unifiedRegressiveValue_m (μ E h W zero a y) in M :=
  ⟪(ActiveRegressiveValue(μ,E,h,W,a,y) ∧
      ∀ i ∈ y, ¬ ActiveRegressiveValue(μ,E,h,W,a,i)) ∨
    (y = zero ∧ ∀ i ∈ μ, ¬ ActiveRegressiveValue(μ,E,h,W,a,i))⟫

/-- Given the real disjoint atom-support table and the actual enumeration
by the singular ASC predecessor, a single low-rank-presented hitting
pool lets us take pointwise minima of *all* eligible witnesses on each
atom. The rank-family intersection result ensures these minima remain
unbounded modulo the respective atoms. -/
theorem unify_unbounded_regressives_on_atom_cover
    {ω η μ E L e P h : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (sing : M.IsSingularCardinal J η)
    (asc : AlmostSupercompactLimit z ω η)
    (succ : M.IsCardinalSuccessor J μ η) (reg : M.IsRegularCardinal J μ)
    (eμ : M.MemberSubset E μ)
    (ee : M.IsSetFunctionFromTo J e η L) (onto : M.IsSetSurjectiveOnto J e η L)
    (all : ∀ U, M.mem U L → Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U)
    (hh : M.IsSetFunctionFromTo J h L P)
    (large : ∀ U A, M.PairMember J U A h → M.mem A U)
    (disj : ∀ U U' A A' x, M.PairMember J U A h → M.PairMember J U' A' h →
      M.mem x A → M.mem x A' → U = U')
    (hit : ∀ T, Oc_stationary_d μ T → ∃ U, M.mem U L ∧ M.mem T U)
    (no : ∀ U, M.mem U L → M.mem E U → ¬ OrdNormal z μ U) :
    ∃ r, M.IsSetFunctionFromTo J r μ μ ∧
      (∀ a y, M.mem a E → (∃ t, M.mem t a) → M.PairMember J a y r → M.mem y a) ∧
      ∀ b T, M.mem b μ →
        (∀ a, M.mem a T ↔ M.mem a E ∧ ∃ y, M.PairMember J a y r ∧ (y = b ∨ M.mem y b)) →
        ¬ Oc_stationary_d μ T := by
  let kp := ZF.modelsKP z
  have om := reg.1.1
  have ημ := succ.2.1
  have wμ := om.transitive η ημ ω wη
  obtain ⟨zero,ze,zw⟩ := hw.1.1
  have zm := om.transitive ω wμ zero zw
  have oz := om.mem zm
  have zeroBelow (a : M.Domain) (am : M.mem a μ) (ne : ∃ t, M.mem t a) : M.mem zero a := by
    rcases om.compare_eq_l z.1 zm am with eq | lt | gt
    · obtain ⟨t,ta⟩ := ne
      exact (ze t (eq.symm ▸ ta)).elim
    · exact lt
    · exact (ze a gt).elim
  obtainₛ Z,prod := ⟪μ × μ⟫ using J
  obtainₛ F,pow := ⟪𝒫(Z)⟫
  obtainₛ H,hpow := ⟪𝒫(F)⟫
  have graphF f (ff : M.IsSetFunctionFromTo J f μ μ) : M.mem f F := by
    apply (pow f).mpr
    intro a af
    obtain ⟨i,y,pr⟩ := ff.1.1 a af
    have iy : M.PairMember J i y f := ⟨a,pr,af⟩
    exact (prod a).mpr ⟨i,ff.input_mem_of_pairMember iy,y,ff.output_mem_of_pairMember iy,pr⟩
  obtainₛ u,uf,ur := ⟪i ∈ η ↦ T ∈ H | RegressiveOptionRow(μ,E,e,F,i,T)⟫ using J
  case total =>
    intro i iη
    obtain ⟨U,_,iU⟩ := ee.2.2 i iη
    obtainₛ T,tr := ⟪f ∈ F | E ∈ U → TotalUnboundedRegressive(μ,U,f)⟫ using J
    exact ⟨T,U,iU,tr⟩
  case unique =>
    intro i _ T W ht hw'
    obtain ⟨U,iU,tr⟩ := ht
    obtain ⟨U',iU',wr⟩ := hw'
    obtain rfl := ee.1.2 i U U' iU iU'
    exact z.1.eq_of_same_members T W (fun x => (tr x).trans (wr x).symm)
  case bound =>
    intro i T _ ht
    obtain ⟨_,_,tr⟩ := ht
    exact (hpow T).mpr (fun x xt => ((tr x).mp xt).1)
  have positive i T (it : M.PairMember J i T u) : ∃ f, M.mem f T := by
    obtain ⟨U,iU,tr⟩ := ((ur i T).mp it).2
    by_cases EU : M.mem E U
    · obtain ⟨g,reg'⟩ := nonnormal_total_unbounded_regressive z hw wμ reg
        (all U (ee.output_mem_of_pairMember iU)).1 (all U (ee.output_mem_of_pairMember iU)).2
        (no U (ee.output_mem_of_pairMember iU) EU)
      exact ⟨g,(tr g).mpr ⟨graphF g (fn0_function_l kp reg'.1),fun _ => reg'⟩⟩
    · exact ⟨zero,(tr zero).mpr ⟨(pow zero).mpr (fun x hx => (ze x hx).elim),fun h => (EU h).elim⟩⟩
  obtain ⟨V,rankV⟩ := ZF.v_exists_l J z sing.1.1
  obtainₛ PV,pv := ⟪𝒫(V)⟫
  obtain ⟨W,_,covers,yes⟩ := singular_asc_successor_wellordered_collection z hw wη sing asc succ ημ
    rankV pv H u uf positive
  have ontoW : ModelOnto z V W := yes.resolve_left (fun empty => by
    obtain ⟨T,_,it⟩ := uf.2.2 ω wη
    obtain ⟨x,xW,_⟩ := covers ω T it
    exact empty x xW)
  have hitW U (UL : M.mem U L) (EU : M.mem E U) :
      ∃ f, M.mem f W ∧ TotalUnboundedRegressive (M := M) μ U f := by
    obtain ⟨i,iη,iU⟩ := onto U UL
    obtain ⟨T,_,iT⟩ := uf.2.2 i iη
    obtain ⟨f,fW,fT⟩ := covers i T iT
    obtain ⟨U',iU',tr⟩ := ((ur i T).mp iT).2
    obtain rfl := ee.1.2 i U' U iU' iU
    exact ⟨f,fW,((tr f).mp fT).2 EU⟩
  have activeBound a y (hy : ActiveRegressiveValue (M := M) μ E h W a y) : M.mem y μ := by
    obtain ⟨_,_,f,_,_,_,_,rf,ay⟩ := hy
    exact (fn0_function_l kp rf.1).output_mem_of_pairMember ay
  obtainₛ r,rr,read := ⟪a ∈ μ ↦ y ∈ μ | UnifiedRegressiveValue(μ,E,h,W,zero,a,y)⟫ using J
  case total =>
    intro a am
    by_cases ex : ∃ y, ActiveRegressiveValue (M := M) μ E h W a y
    · obtain ⟨y,hy⟩ := ex
      obtainₛ D,dD := ⟪i ∈ μ | ActiveRegressiveValue(μ,E,h,W,a,i)⟫ using J
      obtain ⟨v,vD,least⟩ := om.least_eq_l z.1 (fun i iD => ((dD i).mp iD).1)
        ⟨y,(dD y).mpr ⟨activeBound a y hy,hy⟩⟩
      have vm := ((dD v).mp vD).1
      refine ⟨v,.inl ⟨((dD v).mp vD).2,fun i iv hi => ?_⟩⟩
      rcases least i ((dD i).mpr ⟨om.transitive v vm i iv,hi⟩) with eq | vi
      · exact KP.mem_irrefl_d kp v (eq ▸ iv)
      · exact KP.mem_irrefl_d kp v ((om.mem vm).transitive i iv v vi)
    · exact ⟨zero,.inr ⟨fun _ => Iff.rfl,fun i _ hi => ex ⟨i,hi⟩⟩⟩
  case unique =>
    intro a _ x y hx hy
    rcases hx with ⟨ax,minx⟩ | ⟨ex,noX⟩ <;> rcases hy with ⟨ay,miny⟩ | ⟨ey,noY⟩
    · rcases om.compare_eq_l z.1 (activeBound a x ax) (activeBound a y ay) with eq | xy | yx
      · exact eq
      · exact (miny x xy ax).elim
      · exact (minx y yx ay).elim
    · exact (noY x (activeBound a x ax) ax).elim
    · exact (noX y (activeBound a y ay) ay).elim
    · exact z.1.eq_of_same_members x y (fun t => (ex t).trans (ey t).symm)
  case bound =>
    intro a y _ hy
    exact hy.elim (fun h => activeBound a y h.1) (fun h => (z.1.eq_of_same_members y zero h.1).symm ▸ zm)
  have rreg a y (aE : M.mem a E) (ne : ∃ t, M.mem t a) (ay : M.PairMember J a y r) :
      M.mem y a := by
    rcases ((read a y).mp ay).2 with ⟨act,_⟩ | ⟨eq,_⟩
    · obtain ⟨_,_,f,_,_,_,_,rf,fy⟩ := act
      exact rf.2.1 a (eμ a aE) y ((fn0_function_l kp rf.1).output_mem_of_pairMember fy) fy (ne.imp fun _ h => ⟨h,h⟩)
    · exact (z.1.eq_of_same_members y zero eq).symm ▸ zeroBelow a (eμ a aE) ne
  refine ⟨r,rr,rreg,fun b T bm tr st => ?_⟩
  obtain ⟨U,UL,TU⟩ := hit T st
  have Eμ := eμ
  have EU := (all U UL).1.1.2.2.1 T E TU (fun a aT => ((tr a).mp aT).1) Eμ
  obtain ⟨f,fW,rf⟩ := hitW U UL EU
  obtainₛ WU,wu := ⟪f ∈ W | TotalUnboundedRegressive(μ,U,f)⟫ using J
  have wsub : M.MemberSubset WU W := fun f fw => ((wu f).mp fw).1
  have wne : ∃ f, M.mem f WU := ⟨f,(wu f).mpr ⟨fW,rf⟩⟩
  have small := modelOnto_nonempty_subset z ontoW wsub wne
  obtainₛ q,qf,qr := ⟪f ∈ WU ↦ B ∈ U | UnboundedValueSet(μ,f,b,B)⟫ using J
  case total =>
    intro f fw
    obtainₛ B,hB := ⟪a ∈ μ | ∃ y ∈ μ, rd_entry0_sat_l(a,y,f) ∧ b ∈ y⟫ using J
    exact ⟨B,hB⟩
  case unique =>
    intro f _ A B ha hb
    exact z.1.eq_of_same_members A B (fun x => (ha x).trans (hb x).symm)
  case bound =>
    intro f B fw hb
    obtain ⟨A,AU,largeB⟩ := (((wu f).mp fw).2).2.2 b bm
    exact (all U UL).1.1.2.2.1 A B AU (fun a aA => (hb a).mpr
      ⟨(all U UL).1.1.1 A AU a aA,largeB a aA⟩) (fun a aB => ((hb a).mp aB).1)
  obtainₛ Y,yr := ⟪ranₛ(q)⟫ via qf
  have qY : M.IsSetFunctionFromTo J q WU Y := ⟨qf.1,qf.2.1,fun f fW => by
    obtain ⟨A,_,fa⟩ := qf.2.2 f fW
    exact ⟨A,(yr A).mpr ⟨f,fa⟩,fa⟩⟩
  have qo : M.IsSetSurjectiveOnto J q WU Y := fun A AY => by
    obtain ⟨f,fa⟩ := (yr A).mp AY
    exact ⟨f,qf.input_mem_of_pairMember fa,fa⟩
  have yU : M.MemberSubset Y U := fun A AY => qf.output_mem_of_pairMember ((yr A).mp AY).choose_spec
  obtain ⟨K,KU,meet⟩ := ordinal_filter_intersection_of_asc_rank_onto z hw sing.1.1 wη asc
    om ημ rankV (all U UL).1.1 (all U UL).2 yU (modelOnto_comp z small ⟨q,qY,qo⟩)
  obtain ⟨A,_,UA⟩ := hh.2.2 U UL
  obtain ⟨S,SU,sK,sA⟩ := (all U UL).1.1.2.2.2 K A KU (large U A UA)
  obtain ⟨N,NU,nS,nT⟩ := (all U UL).1.1.2.2.2 S T SU TU
  obtain ⟨a,aN⟩ := (all U UL).1.2.1 N NU
  have aK := sK a (nS a aN)
  have aA := sA a (nS a aN)
  obtain ⟨aE,y,ay,le⟩ := (tr a).mp (nT a aN)
  have active : ∃ v, ActiveRegressiveValue (M := M) μ E h W a v := by
    obtain ⟨f,fW,rf⟩ := hitW U UL EU
    obtain ⟨v,_,fv⟩ := (fn0_function_l kp rf.1).2.2 a (eμ a aE)
    exact ⟨v,U,A,f,EU,UA,aA,fW,rf,fv⟩
  rcases ((read a y).mp ay).2 with ⟨act,_⟩ | ⟨_,none⟩
  · obtain ⟨U',A',f',EU',uA',aA',fW',rf',ay'⟩ := act
    obtain rfl := disj U' U A' A a uA' UA aA' aA
    have fWU := (wu f').mpr ⟨fW',rf'⟩
    obtain ⟨B,_,fB⟩ := qf.2.2 f' fWU
    have aB := meet B ((yr B).mpr ⟨f',fB⟩) a aK
    obtain ⟨_,v,_,av,bv⟩ := ((((qr f' B).mp fB).2 a).mp aB)
    have eq := (fn0_function_l kp rf'.1).1.2 a y v ay' av
    have by' := eq.symm ▸ bv
    rcases le with e | yb
    · exact KP.mem_irrefl_d kp b (e ▸ by')
    · exact KP.mem_irrefl_d kp b ((om.mem bm).transitive y yb b by')
  · obtain ⟨v,av⟩ := active
    exact none v (activeBound a v av) av

/-- Actual dichotomy for every sufficiently high singular ASC successor:
a normal measure on the countable-cofinality stratum, or a single
regressive function on that stationary stratum with no stationary
bounded-initial fiber. The alternative is not a proof of normality. -/
theorem eventual_singular_asc_successor_normal_Eomega_or_unbounded_regressive
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ η μ, M.mem b η → M.IsSingularCardinal J η →
      AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
      M.IsRegularCardinal J μ ∧
      ∃ E, (∀ a, M.mem a E ↔ M.mem a μ ∧ M.IsCofinality J ω a) ∧
        Oc_stationary_d μ E ∧
        ((∃ U, Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U ∧ OrdNormal z μ U ∧
          (∀ D, Oc_club_d μ D → M.mem D U) ∧ M.mem E U) ∨
          ∃ r, M.IsSetFunctionFromTo J r μ μ ∧
            (∀ a y, M.mem a E → M.PairMember J a y r → M.mem y a) ∧
            ∀ b T, M.mem b μ →
              (∀ a, M.mem a T ↔ M.mem a E ∧ ∃ y, M.PairMember J a y r ∧
                (y = b ∨ M.mem y b)) → ¬ Oc_stationary_d μ T) := by
  obtain ⟨c,oc,lc,part⟩ := eventual_singular_asc_successor_atom_partition z hw rb
  obtain ⟨d,od,_,atoms⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtainₛ W,hw' := ⟪{d,d}⟫
  obtain ⟨b,ob,cb,up⟩ := ordinal_member_bound z oc W
  have db := up d ((hw' d).mpr (.inl rfl)) od
  refine ⟨b,ob,ob.transitive c cb lam lc,fun η μ bη sing asc succ => ?_⟩
  have oe := sing.1.1
  have cη := oe.transitive b bη c cb
  have dη := oe.transitive b bη d db
  have wη := oe.transitive lam (oe.transitive b bη lam (ob.transitive c cb lam lc)) ω rb.2.1
  have ημ := succ.2.1
  obtain ⟨reg,L,r,P,e,h,C,ord,spec,small,all,pow,ee,onto,hh,rows,disj,cc,cover⟩ :=
    part η μ cη sing asc succ
  have om := reg.1.1
  have wμ := om.transitive η ημ ω wη
  obtainₛ E,er := ⟪a ∈ μ | Formula.satisfies_isCofinality_iff(ω,a)⟫ using J
  have est : Oc_stationary_d μ E := by
    refine ⟨fun a aE => ((er a).mp aE).1,fun D dc => ?_⟩
    have wreg : M.IsRegularCardinal J ω := by
      let lw := hw.isLimitOrdinal (ZF.modelsKP z)
      exact (ZF.cf_omega_countable_l J z hw).mpr
        ⟨ω,⟨lw,fun _ h => h,fun n => ⟨fun nω => lw.2.2 n nω,
          fun ⟨i,iw,ni⟩ => lw.1.transitive i iw n ni⟩⟩,
          ZF.exists_inclusionInjection z J (show M.MemberSubset ω ω from fun _ h => h)⟩
    obtain ⟨a,aD,cf⟩ := club_meets_prescribed_cofinality_zf z reg wreg wμ dc
    exact ⟨a,(er a).mpr ⟨dc.1.1 a aD,cf⟩,aD⟩
  refine ⟨reg,E,er,est,?_⟩
  by_cases yes : ∃ U, M.mem U L ∧ M.mem E U ∧ OrdNormal z μ U
  · obtain ⟨U,UL,EU,norm⟩ := yes
    exact .inl ⟨U,(all U UL).1,(all U UL).2.1,norm,(all U UL).2.2,EU⟩
  obtain ⟨F,rf⟩ := oc_club_filter_exists_l z μ
  have hit T (st : Oc_stationary_d μ T) : ∃ U, M.mem U L ∧ M.mem T U := by
    obtain ⟨A,at',ast,atm⟩ := atoms μ reg (om.transitive η ημ d dη) T st
    obtain ⟨B,bb,E',EF,agree⟩ := limit_atom_representative z hw wμ reg rf ast atm
    obtain ⟨U,sl⟩ := oc_slice_exists_l z μ B
    obtain ⟨_,D,dc,de⟩ := (rf E').mp EF
    exact ⟨U,(spec U).mpr ⟨B,bb,sl⟩,(sl T).mpr
      ⟨st.1,D,dc,fun x xb xd => at' x ((agree x (de x xd)).mpr xb)⟩⟩
  have large U A (ua : M.PairMember J U A h) : M.mem A U := by
    obtain ⟨atom,sl⟩ := rows U A ua
    exact (sl A).mpr ⟨atom.1.1,μ,oc_self_club_l reg.isLimitOrdinal,fun _ ha _ => ha⟩
  obtain ⟨g,gg,gr,good⟩ := unify_unbounded_regressives_on_atom_cover z hw wη sing asc succ reg
    est.1 ee onto (fun U UL => ⟨(all U UL).1,(all U UL).2.1⟩)
    hh large disj hit (fun U UL EU n => yes ⟨U,UL,EU,n⟩)
  exact .inr ⟨g,gg,fun a y ae ay => gr a y ae
    (((er a).mp ae).2.hasCofinalSequence.choose_spec.isLimitOrdinal.2.1) ay,good⟩

#print axioms eventual_singular_asc_successor_normal_Eomega_or_unbounded_regressive
#print axioms nonnormal_total_unbounded_regressive
#print axioms unify_unbounded_regressives_on_atom_cover
end Goldberg.Internal
