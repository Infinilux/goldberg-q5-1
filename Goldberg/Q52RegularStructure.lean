import Goldberg.MahloReduction
import Goldberg.Q52Alternative
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! Ordinary club reflection of the regular cardinals without Choice.
Unlike a mere limit of regulars, stationarity at an unspecified limit ordinal
already implies that the ordinal is regular. All clubs and sequences below
are sets of the single ZF model. -/

set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- At a singular limit ordinal, an explicitly internal, ordinary club
avoids every regular cardinal. Its nonlimit-index values are successors;
each limit-index value has a shorter cofinal sequence. -/
theorem singular_limit_club_avoiding_regulars {γ δ : M.Domain}
    (cf : M.IsCofinality J γ δ) (short : M.mem γ δ) :
    ∃ C, Oc_club_d δ C ∧ ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a := by
  let kp := ZF.modelsKP z
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  have lm := fc.isLimitOrdinal
  obtainₛ S,sS := ⟪a ∈ δ | ¬ Formula.satisfies_isLimitOrdinal_iff(a)⟫
  have unb : ∀ b, M.mem b δ → ∃ y, M.mem y S ∧ M.mem b y := by
    intro b bd
    obtainₛ s,ss := ⟪succₛ(b)⟫
    obtain ⟨k,kd,bk⟩ := lm.2.2 b bd
    have sd := ordinal_down_l kp (KP.successor_isOrdinal kp (lm.1.mem bd) ss) lm.1
      (fun x hx => ((ss x).mp hx).elim ((lm.1.mem kd).transitive b bk x)
        (fun e => (z.1.eq_of_same_members x b e).symm ▸ bk)) kd
    have nl : ¬ M.IsLimitOrdinal s := by
      intro l
      obtain ⟨v,vs,bv⟩ := l.2.2 b ss.predecessor_mem
      exact ((ss v).mp vs).elim
        (fun vb => KP.mem_irrefl_d kp b ((l.1.mem ss.predecessor_mem).transitive v vb b bv))
        (fun e => KP.mem_irrefl_d kp b (z.1.eq_of_same_members v b e ▸ bv))
    exact ⟨s,(sS s).mpr ⟨sd,nl⟩,ss.predecessor_mem⟩
  obtain ⟨g,gc,gn,sel⟩ := ZF.cf_normal_cofinal_l J z cf (fun a ha => ((sS a).mp ha).1) unb
  obtainₛ R,rr := ⟪ranₛ(g)⟫ via gc.isSetFunctionFromTo
  have rc := oc_normal_range_club_l J z gc gn rr
  obtainₛ C,cr := ⟪a ∈ R | γ ∈ a⟫
  refine ⟨C,⟨⟨fun a ha => rc.1.1 a ((cr a).mp ha).1,?_⟩,?_⟩,?_⟩
  · intro a ad acc
    obtain ⟨v,va,vC⟩ := acc.1
    have accR : Oc_acc_d R a := ⟨⟨v,va,((cr v).mp vC).1⟩,by
      intro t ta
      obtain ⟨w,wa,tw,wC⟩ := acc.2 t ta
      exact ⟨w,wa,tw,((cr w).mp wC).1⟩⟩
    exact (cr a).mpr ⟨rc.1.2 a ad accR,(lm.1.mem ad).transitive v va γ ((cr v).mp vC).2⟩
  · intro b bd
    rcases lm.1.compare_eq_l z.1 bd short with e | bg | gb
    · obtain ⟨a,ar,ba⟩ := rc.2 b bd
      exact ⟨a,(cr a).mpr ⟨ar,e ▸ ba⟩,ba⟩
    · obtain ⟨a,ar,ga⟩ := rc.2 γ short
      exact ⟨a,(cr a).mpr ⟨ar,ga⟩,(lm.1.mem (rc.1.1 a ar)).transitive γ ga b bg⟩
    · obtain ⟨a,ar,ba⟩ := rc.2 b bd
      exact ⟨a,(cr a).mpr ⟨ar,(lm.1.mem (rc.1.1 a ar)).transitive b ba γ gb⟩,ba⟩
  · intro a ha reg
    obtain ⟨ar,ga⟩ := (cr a).mp ha
    obtain ⟨i,ig⟩ := (rr a).mp ar
    have iγ := gc.isSetFunctionFromTo.input_mem_of_pairMember ig
    by_cases li : M.IsLimitOrdinal i
    · obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J gc gn li ig
      have ia := reg.isCardinal.1.transitive γ ga i iγ
      rcases reg.minimal ⟨F,pc⟩ with eq | ai
      · exact KP.mem_irrefl_d kp a (eq ▸ ia)
      · exact KP.mem_irrefl_d kp a (reg.isCardinal.1.transitive i ia a ai)
    · exact ((sS a).mp (sel i a ig li)).2 reg.isLimitOrdinal

/-- Ordinary stationary reflection of regulars at a limit forces
regularity of the reflection point, in ZF. -/
theorem regular_of_stationary_regulars {δ : M.Domain} (lm : M.IsLimitOrdinal δ)
    (hit : ∀ C, Oc_club_d δ C → ∃ a, M.mem a C ∧ M.IsRegularCardinal J a) :
    M.IsRegularCardinal J δ := by
  obtain ⟨γ,cf⟩ := ZF.cofinality_exists_l J z lm
  rcases cf.minimal (lm.hasCofinalOrdinalSequence_self z J) with eq | short
  · exact eq ▸ cf
  · obtain ⟨C,cc,bad⟩ := singular_limit_club_avoiding_regulars z cf short
    obtain ⟨a,ha,reg⟩ := hit C cc
    exact (bad a ha reg).elim

/-- Eliminates the separate regularity requirement on a proposed reflection
point above λ. Finding any such stationary reflection point is still open. -/
theorem question52_iff_stationary_limit {ω lam : M.Domain} :
    Question52 z ω lam ↔ ∃ δ, M.mem lam δ ∧ M.mem ω δ ∧ M.IsLimitOrdinal δ ∧
      ∀ C, Oc_club_d δ C → ∃ a, M.mem a C ∧ M.IsRegularCardinal J a := by
  constructor
  · rintro ⟨δ,lδ,wδ,reg,hit⟩
    exact ⟨δ,lδ,wδ,reg.isLimitOrdinal,hit⟩
  · rintro ⟨δ,lδ,wδ,lm,hit⟩
    exact ⟨δ,lδ,wδ,regular_of_stationary_regulars z lm hit,hit⟩


/-- Whether j indexes a strictly larger value in f than the i-th value of g.
Taking the least such ordinal j needs no choice. -/
private set_predicate LargerIndex / largerIndex_m (i j f g) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(j,y,f) ∧ x ∈ y⟫

private set_predicate FirstLargerIndex / firstLargerIndex_m (κ i j f g) in M :=
  ⟪j ∈ κ ∧ LargerIndex(i,j,f,g) ∧ ∀ k ∈ j, ¬ LargerIndex(i,k,f,g)⟫

/-- A strictly increasing cofinal sequence of regular ordinal length computes
the target cofinality. This version replaces the ZFC witness selection in
the library's cf_regular_length_l by least-index separation in ZF. -/
theorem cofinality_of_regular_length_zf {κ α f : M.Domain}
    (reg : M.IsRegularCardinal J κ) (fc : M.IsCofinalOrdinalSequence J f κ α) :
    M.IsCofinality J κ α := by
  let ko := reg.isCardinal.1
  let ao := fc.isLimitOrdinal.1
  let ff := fc.isSetFunctionFromTo
  refine ⟨reg.isCardinal,⟨f,fc⟩,?_⟩
  rintro μ ⟨g,gc⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ko gc.isIncreasing.1.1.1 with eq | kμ | μk
  · exact Or.inl eq
  · exact Or.inr kμ
  apply False.elim
  let gf := gc.isSetFunctionFromTo
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  obtainₛ S,sr := ⟪ranₛ(g)⟫ via gc.isSetFunctionFromTo
  have ex (i : M.Domain) (hi : M.mem i μ) : ∃ j, FirstLargerIndex (M := M) κ i j f g := by
    obtain ⟨x,xa,ix⟩ := gf.2.2 i hi
    obtain ⟨y,yr,xy⟩ := ((fc.range_isCofinalSubset z.1 rr).2.2 x).mp xa
    obtain ⟨j,jy⟩ := (rr y).mp yr
    obtainₛ T,tt := ⟪k ∈ κ | LargerIndex(i,k,f,g)⟫
    obtain ⟨l,lt,least⟩ := ko.least_eq_l z.1 (fun v hv => ((tt v).mp hv).1)
      ⟨j,(tt j).mpr ⟨ff.input_mem_of_pairMember jy,x,y,ix,jy,xy⟩⟩
    obtain ⟨lk,above⟩ := (tt l).mp lt
    refine ⟨l,lk,above,fun k kl kth => ?_⟩
    rcases least k ((tt k).mpr ⟨ko.transitive l lk k kl,kth⟩) with e | lk'
    · exact KP.mem_irrefl_d (ZF.modelsKP z) l (e ▸ kl)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) l ((ko.mem lk).transitive k kl l lk')
  have uniq {i j k : M.Domain} (p : FirstLargerIndex (M := M) κ i j f g)
      (q : FirstLargerIndex (M := M) κ i k f g) : j = k := by
    rcases ko.compare_eq_l z.1 p.1 q.1 with eq | jk | kj
    · exact eq
    · exact (q.2.2 j jk p.2.1).elim
    · exact (p.2.2 k kj q.2.1).elim
  obtainₛ H,hh,read := ⟪i ∈ μ ↦ j ∈ κ | FirstLargerIndex(κ,i,j,f,g)⟫ using J
  · intro i j _ p
    exact p.1
  obtain ⟨b,bk,bound⟩ := ZF.ord_range_bound_l J z reg μk
    (ZF.exists_inclusionInjection z J (fun _ h => h)) hh
  obtain ⟨v,va,bv⟩ := ff.2.2 b bk
  obtain ⟨x,xs,vx⟩ := ((gc.range_isCofinalSubset z.1 sr).2.2 v).mp va
  obtain ⟨i,ix⟩ := (sr x).mp xs
  obtain ⟨j,jk,ij⟩ := hh.2.2 i (gf.input_mem_of_pairMember ix)
  obtain ⟨x',y,ix',jy,xy⟩ := ((read i j).mp ij).2.2.1
  obtain rfl := gf.1.2 i x x' ix ix'
  have yv := fc.isIncreasing.2 j jk b bk (bound.output_mem_of_pairMember ij) y v jy bv
  exact KP.mem_irrefl_d (ZF.modelsKP z) v ((ao.mem va).transitive x ((ao.mem va).transitive y yv x xy) v vx)

/-- Every ordinary club of an arbitrary limit ordinal of cofinality κ meets
every prescribed smaller regular cofinality, in the original ZF model.
This proves stationarity of each fixed cofinality class, *not* stationarity
of α satisfying cf(α)=α. -/
theorem club_meets_prescribed_cofinality_zf {δ κ θ C : M.Domain}
    (dc : M.IsCofinality J κ δ) (tr : M.IsRegularCardinal J θ) (small : M.mem θ κ)
    (club : Oc_club_d δ C) :
    ∃ a, M.mem a C ∧ M.IsCofinality J θ a := by
  obtain ⟨f,fc,fnorm,sel⟩ := ZF.cf_normal_cofinal_l J z dc club.1.1 club.2
  obtain ⟨a,_,ta⟩ := fc.isSetFunctionFromTo.2.2 θ small
  obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J fc fnorm tr.isLimitOrdinal ta
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  exact ⟨a,oc_normal_range_subset_l J z fc fnorm rr club.1 sel a ((rr a).mpr ⟨θ,ta⟩),
    cofinality_of_regular_length_zf z tr pc⟩

/-! ### ASC and Lindenbaum-number candidate screen (literature, not Lean declarations)

* Goldberg, *Choiceless cardinals and the continuum problem*, Proposition 6.1
  and Theorem 6.3: above a rank Berkeley cardinal, an isolated almost
  supercompact cardinal (the first one strictly above some ordinal) has
  cofinality ω. Thus a high regular ASC, if any, must be a genuine limit of
  ASCs. This does not assert existence of such a regular limit.
* In Corollary 8.4, ε is even and j : V_(ε+1) → V_(ε+1) has critical
  point κ. The regular cardinals in (θ_ε, θ_(ε+1)) have size < κ. Therefore
  no δ in (θ_ε, θ_(ε+1)] above κ is weakly Mahlo: otherwise the regular
  cardinals strictly between θ_ε and δ would be unbounded in the regular
  δ while injecting into an ordinal < κ < δ. The lower endpoint is not
  excluded, nor is the adjacent odd-to-even interval.
* These are source-level screens, not imported axioms or a solution of 5.2.
  Source: <https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf>,
  pp. 21–22, 31. -/

/-- Transitive restrictions can only see more regulars than the ambient model,
and every ordinary club of a member ordinal that they see is a real club.
This is the no-new-weak-Mahlo direction needed for a forcing countermodel;
it does not show preservation of rank Berkeley. -/
theorem weaklyMahlo_downward_transitive {W : M.Domain}
    (tr : M.TransitiveSet W) (nv : Nonempty {x : M.Domain // M.mem x W})
    (ω k : (rt_model_l W nv).Domain) (hm : WeaklyMahlo z ω.val k.val) :
    AltMahlo (M := rt_model_l W nv) ω k := by
  have regDown : ∀ a : (rt_model_l W nv).Domain, M.IsRegularCardinal J a.val →
      AltRegular (M := rt_model_l W nv) a := by
    intro a r
    refine ⟨(rt_limit_l tr nv (ZF.modelsKP z) a).mpr r.isLimitOrdinal, ?_⟩
    rintro ⟨i,f,h⟩
    have abs := rt_model_delta_l tr nv (shortCofinalMap_delta (.bound 0) (.bound 1) (.bound 2))
      (triple (rt_model_l W nv) a i f)
    rw [shortCofinalMap_sat (rt_model_ext_l z.1 tr nv),shortCofinalMap_sat z.1] at abs
    exact shortMap_not_regular z r (abs.mp h)
  refine ⟨hm.1,regDown k hm.2.1, ?_⟩
  intro C club
  let ρ : Env (rt_model_l W nv) 2 := ⟨Fin.cases k (fun _ => C),fun _ => k⟩
  have abs := rt_model_delta_l tr nv (oc_club_delta_l (.bound 0) (.bound 1)) ρ
  rw [oc_club_sat_l,oc_club_sat_l] at abs
  obtain ⟨a,ha,ar⟩ := hm.2.2 C.val (abs.mp club)
  have av := tr C.val C.property a ha
  exact ⟨⟨a,av⟩,ha,regDown ⟨a,av⟩ ar⟩

/-- In a commuting ordinal square, if the index map and right-hand enumerator
are cofinal then the bottom map has unbounded range. This is the internal
combinatorial core of the arbitrary-cofinality embedding-lift obstruction. -/
theorem cofinal_bottom_of_commuting_square
    {β β' δ δ' f g h k : M.Domain}
    (ff : M.IsSetFunctionFromTo J f β δ) (kk : M.IsSetFunctionFromTo J k δ δ')
    (hh : M.IsCofinalOrdinalSequence J h β β')
    (gg : M.IsCofinalOrdinalSequence J g β' δ')
    (comm : ∀ i i' a b c, M.PairMember J i i' h → M.PairMember J i a f →
      M.PairMember J a b k → M.PairMember J i' c g → b = c) :
    ∀ t, M.mem t δ' → ∃ a b, M.mem a δ ∧ M.mem b δ' ∧ M.PairMember J a b k ∧ M.mem t b := by
  intro t td
  obtainₛ R,rR := ⟪ranₛ(g)⟫ via gg.isSetFunctionFromTo
  obtain ⟨x,xR,tx⟩ := ((gg.range_isCofinalSubset z.1 rR).2.2 t).mp td
  obtain ⟨i,ig⟩ := (rR x).mp xR
  have iβ := gg.isSetFunctionFromTo.input_mem_of_pairMember ig
  obtainₛ H,rH := ⟪ranₛ(h)⟫ via hh.isSetFunctionFromTo
  obtain ⟨l,lH,il⟩ := ((hh.range_isCofinalSubset z.1 rH).2.2 i).mp iβ
  obtain ⟨j,jh⟩ := (rH l).mp lH
  obtain ⟨a,ad,jf⟩ := ff.2.2 j (hh.isSetFunctionFromTo.input_mem_of_pairMember jh)
  obtain ⟨b,bd,ak⟩ := kk.2.2 a ad
  have lβ := hh.isSetFunctionFromTo.output_mem_of_pairMember jh
  obtain ⟨c,cd,lg⟩ := gg.isSetFunctionFromTo.2.2 l lβ
  have xc := gg.isIncreasing.2 i iβ l lβ il x c ig lg
  have BC := comm j l a b c jh jf ak lg
  exact ⟨a,b,ad,bd,ak,BC.symm ▸ (gg.isLimitOrdinal.1.mem cd).transitive x xc t tx⟩

/-- If the lower map is bounded, an increasing cofinal right-hand enumerator
cannot commute with a cofinal index map. No uniform choice is needed. -/
theorem not_cofinal_index_of_bounded_commuting_square
    {β β' δ δ' f g h k t : M.Domain}
    (ff : M.IsSetFunctionFromTo J f β δ) (kk : M.IsSetFunctionFromTo J k δ δ')
    (gg : M.IsCofinalOrdinalSequence J g β' δ')
    (comm : ∀ i i' a b c, M.PairMember J i i' h → M.PairMember J i a f →
      M.PairMember J a b k → M.PairMember J i' c g → b = c)
    (td : M.mem t δ') (bound : ∀ a b, M.PairMember J a b k → M.mem b t) :
    ¬ M.IsCofinalOrdinalSequence J h β β' := by
  intro hh
  obtain ⟨a,b,_,bd,ab,tb⟩ := cofinal_bottom_of_commuting_square z ff kk hh gg comm t td
  exact KP.mem_irrefl_d (ZF.modelsKP z) b
    (((gg.isLimitOrdinal.1.mem bd).transitive t tb b (bound a b ab)))

end Goldberg.Internal

#print axioms Goldberg.Internal.singular_limit_club_avoiding_regulars
#print axioms Goldberg.Internal.regular_of_stationary_regulars
#print axioms Goldberg.Internal.question52_iff_stationary_limit

#print axioms Goldberg.Internal.cofinality_of_regular_length_zf
#print axioms Goldberg.Internal.club_meets_prescribed_cofinality_zf

#print axioms Goldberg.Internal.weaklyMahlo_downward_transitive

#print axioms Goldberg.Internal.cofinal_bottom_of_commuting_square
#print axioms Goldberg.Internal.not_cofinal_index_of_bounded_commuting_square
