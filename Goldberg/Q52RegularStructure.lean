import Goldberg.MahloReduction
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

end Goldberg.Internal

#print axioms Goldberg.Internal.singular_limit_club_avoiding_regulars
#print axioms Goldberg.Internal.regular_of_stationary_regulars
#print axioms Goldberg.Internal.question52_iff_stationary_limit
