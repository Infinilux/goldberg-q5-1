import Goldberg.Question
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.Tactic.Witness.Let

set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Every actual function graph indexed by A and valued in δ has a strict bound. -/
def BoundedIndex (A δ : M.Domain) : Prop :=
  ∀ f, M.IsSetFunctionFromTo I f A δ →
    ∃ b, M.mem b δ ∧ ∀ i x, M.PairMember I i x f → M.mem x b

private theorem above_two (z : M.Models ZF) {δ a b : M.Domain}
    (lim : M.IsLimitOrdinal δ) (ha : M.mem a δ) (hb : M.mem b δ) :
    ∃ c, M.mem c δ ∧ M.mem a c ∧ M.mem b c := by
  rcases lim.1.compare_eq_l z.1 ha hb with rfl | ab | ba
  · obtain ⟨c,hc,ac⟩ := lim.2.2 a ha
    exact ⟨c,hc,ac,ac⟩
  · obtain ⟨c,hc,bc⟩ := lim.2.2 b hb
    exact ⟨c,hc,(lim.1.mem hc).transitive b bc a ab,bc⟩
  · obtain ⟨c,hc,ac⟩ := lim.2.2 a ha
    exact ⟨c,hc,ac,(lim.1.mem hc).transitive a ac b ba⟩

private set_predicate NextClub / nextClub_m (a C b) in M :=
  ⟪a ∈ b ∧ b ∈ C⟫

private set_predicate StepClub / stepClub_m (A a b) in M :=
  ⟪a ∈ b ∧ ∀ C ∈ A, ∃ t ∈ C, a ∈ t ∧ t ∈ b⟫

private theorem common_step (z : M.Models ZF) {ω δ A a : M.Domain}
    (lim : M.IsLimitOrdinal δ) (small : BoundedIndex I A δ)
    (clubs : ∀ C, M.mem C A → OmegaClub I ω δ C) (ha : M.mem a δ) :
    ∃ b, M.mem b δ ∧ StepClub A a b := by
  let φ : BinarySchema 1 := {code := closedₛ nextClub_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => a⟩ : Env M 0).push a
  have sat C b : φ.denote ρ C b ↔ NextClub a C b := readₛ nextClub_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ lim.1 (fun C hc => by
    obtain ⟨b,bc,ab⟩ := (clubs C hc).2.1 a ha
    exact ⟨b,(clubs C hc).1 b bc,(sat C b).mpr ⟨ab,bc⟩⟩)
  obtain ⟨g,gf,gr⟩ := fn0_to_interp_l I z ff
  obtain ⟨c,hc,upper⟩ := small g gf
  obtain ⟨b,hb,ab,cb⟩ := above_two z lim ha hc
  refine ⟨b,hb,ab,?_⟩
  intro C hC
  obtain ⟨t,_,edge⟩ := gf.2.2 C hC
  obtain ⟨atc,tc⟩ := (sat C t).mp (fr C t ((gr C t).mp edge)).2.2
  exact ⟨t,tc,atc,(lim.1.mem hb).transitive c cb t (upper C t edge)⟩

/-- Internal induction, not Lean's external natural numbers. -/
private theorem increasing_iteration (z : M.Models ZF) {ω δ f : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal δ)
    (fn : M.IsSetFunctionFromTo I f ω δ)
    (step : ∀ i j x y, M.SuccessorOf j i → M.PairMember I i x f →
      M.PairMember I j y f → M.mem x y) :
    M.IsIncreasingOrdinalSequence I f ω := by
  let kp := ZF.modelsKP z
  have wo := hw.isOrdinal kp
  have inc : ∀ j, M.mem j ω → ∀ i, M.mem i j → ∀ x y,
      M.PairMember I i x f → M.PairMember I j y f → M.mem x y := by
    apply hw.induction
    · obtainₛ D,hD := ⟪j ∈ ω | ∀ i ∈ j, ∀ x y,
        Formula.satisfies_orderedPairMem_iff(i,x,f) →
        Formula.satisfies_orderedPairMem_iff(j,y,f) → x ∈ y⟫ using I
      exact ⟨D,hD⟩
    · intro e empty i hi
      exact (empty i hi).elim
    · intro j hj ih k suc i hi x y ix ky
      obtain ⟨t,ht,jt⟩ := fn.2.2 j hj
      have ty := step j k t y suc jt ky
      rcases (suc i).mp hi with ij | same
      · exact (ord.mem (fn.output_mem_of_pairMember ky)).transitive t ty x (ih i ij x t ix jt)
      · have eq := z.1.eq_of_same_members i j same
        subst i
        exact fn.1.2 j x t ix jt ▸ ty
  exact ⟨⟨⟨wo,fn.1,fn.2.1⟩,fun _ _ _ e => ord.mem (fn.output_mem_of_pairMember e)⟩,
    fun i _ j hj ij x y ix jy => inc j hj i ij x y ix jy⟩

/-- The exact intersection of a small internal family of ω-clubs is an ω-club. -/
theorem omegaClub_intersection (z : M.Models ZF) {ω δ A : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (small : BoundedIndex I A δ) (clubs : ∀ C, M.mem C A → OmegaClub I ω δ C) :
    ∃ D, OmegaClub I ω δ D ∧ ∀ x, M.mem x D ↔ M.mem x δ ∧ ∀ C, M.mem C A → M.mem x C := by
  let kp := ZF.modelsKP z
  have lim := reg.isLimitOrdinal
  have ord := reg.isCardinal.1
  obtainₛ D,hd := ⟪x ∈ δ | ∀ C ∈ A, x ∈ C⟫
  let φ : BinarySchema 1 := {code := closedₛ stepClub_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => A⟩ : Env M 0).push A
  have sat a b : φ.denote ρ a b ↔ StepClub A a b := readₛ stepClub_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ ord
    (fun a ha => (common_step I z lim small clubs ha).imp fun b h => ⟨h.1,(sat a b).mpr h.2⟩)
  obtain ⟨G,gf,gr⟩ := fn0_to_interp_l I z ff
  refine ⟨D,⟨fun x hx => ((hd x).mp hx).1,?_,?_⟩,hd⟩
  · intro a ha
    obtain ⟨a₀,ha₀,aa₀⟩ := lim.2.2 a ha
    obtain ⟨f,fn,start,next⟩ := ZFC.iterate_l I z hw gf ha₀
    obtainₛ R,rr := ⟪ranₛ(f)⟫ using I
    obtainₛ b,bu := ⟪⋃R⟫
    obtain ⟨c,hc,upper⟩ := (reg.range_bounded_of_domain_mem z I wd fn rr).exists_bound
    have ro t (tr : M.mem t R) : M.mem t δ :=
      ((rr t).mp tr).elim fun _ ft => fn.output_mem_of_pairMember ft
    have bo := Structure.IsOrdinal.of_union kp bu (fun t tr => ord.mem (ro t tr))
    have bd := ordinal_down_l kp bo ord (fun t ht => by
      obtain ⟨v,vr,tv⟩ := (bu t).mp ht
      exact (upper v vr).elim (fun eq => eq ▸ tv) (fun vc => (ord.mem hc).transitive v vc t tv)) hc
    obtain ⟨e,ee,ew⟩ := hw.1.1
    have ab : M.mem a b := (bu a).mpr ⟨a₀,(rr a₀).mpr ⟨e,start e ee⟩,aa₀⟩
    have step i j x y (s : M.SuccessorOf j i) (ix : M.PairMember I i x f)
        (jy : M.PairMember I j y f) : StepClub A x y :=
      (sat x y).mp (fr x y ((gr x y).mp (next i j x y s ix jy))).2.2
    have advance {t} (tr : M.mem t R) : ∃ w, M.mem w R ∧ StepClub A t w := by
      obtain ⟨n,nt⟩ := (rr t).mp tr
      obtain ⟨m,mn,mw⟩ := hw.1.2 n (fn.input_mem_of_pairMember nt)
      obtain ⟨w,_,mv⟩ := fn.2.2 m mw
      exact ⟨w,(rr w).mpr ⟨m,mv⟩,step n m t w mn nt mv⟩
    have inside {t} (tr : M.mem t R) : M.mem t b := by
      obtain ⟨w,wr,tw⟩ := advance tr
      exact (bu t).mpr ⟨w,wr,tw.1⟩
    have bl : M.IsLimitOrdinal b := ⟨bo,⟨a,ab⟩,fun t tb => by
      obtain ⟨w,wr,tw⟩ := (bu t).mp tb
      exact ⟨w,inside wr,tw⟩⟩
    have inc := increasing_iteration I z hw ord fn (fun i j x y s ix jy => (step i j x y s ix jy).1)
    have cof : M.HasCofinalOrdinalSequence I ω b :=
      ⟨f,bl,inc,⟨bo,inc.1,R,rr,bu⟩,fun i _ x ix => inside ((rr x).mpr ⟨i,ix⟩)⟩
    refine ⟨b,(hd b).mpr ⟨bd,fun C ca => (clubs C ca).2.2 b bd cof ?_⟩,ab⟩
    intro t tb
    obtain ⟨v,vr,tv⟩ := (bu t).mp tb
    obtain ⟨w,wr,vs⟩ := advance vr
    obtain ⟨η,ηC,vη,ηw⟩ := vs.2 C ca
    have wb := inside wr
    have ηb := bo.transitive w wb η ηw
    exact ⟨η,ηb,(bo.mem ηb).transitive v vη t tv,ηC⟩
  · intro b hb cof acc
    refine (hd b).mpr ⟨hb,fun C ca => (clubs C ca).2.2 b hb cof ?_⟩
    intro t ht
    obtain ⟨v,vb,tv,vd⟩ := acc t ht
    exact ⟨v,vb,tv,((hd v).mp vd).2 C ca⟩

#print axioms omegaClub_intersection
end Goldberg.Internal
