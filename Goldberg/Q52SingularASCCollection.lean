import Goldberg.Q52NonstationaryCompleteness
import Goldberg.Q52WellorderedCollection
import YesMetaZFC.SetTheory.Card.OrdinalCardinality

/-! At a singular almost-supercompact marker, the short wellordered
collection bound extends to its entire length. We form all candidate
short hitting maps and hit that family by a second short application.
No choice of a prefix witness is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate PrefixHitOptions / prefixHitOptions_m (A X P f q W i S) in M :=
  ⟪∃ b, rd_entry0_sat_l(i,b,q) ∧
    ∀ h, h ∈ S ↔ h ∈ W ∧ HitPrefix(A,X,P,f,b,h)⟫

theorem singular_asc_full_length_hitting
    {ω η A X P f v : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (sing : M.IsSingularCardinal J η)
    (asc : AlmostSupercompactLimit z ω η)
    (rankA : V_d J η A) (pow : M.IsPowerSetOf P X)
    (fn : M.IsSetFunctionFromTo J f η P) (vX : M.mem v X)
    (positive : ∀ i S, M.PairMember J i S f → ∃ y, M.mem y S) :
    ∃ h, HitPrefix (M := M) A X P f η h := by
  let kp := ZF.modelsKP z
  have oe := sing.1.1
  have lim := asc_threshold_is_limit z oe wη asc
  obtain ⟨κ,kη,co⟩ := sing.2
  obtain ⟨q,cq⟩ := co.hasCofinalSequence
  have qf := cq.isSetFunctionFromTo
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct z J A X
  obtainₛ W,pW := ⟪𝒫(Y)⟫
  obtainₛ PW,pPW := ⟪𝒫(W)⟫
  have memberW {h : M.Domain} (hh : Fn0_d A X h) : M.mem h W := by
    apply (pW h).mpr
    intro p ph
    have hf := fn0_function_l kp hh
    obtain ⟨a,x,ax⟩ := hf.1.1 p ph
    have hx : M.PairMember J a x h := ⟨p,ax,ph⟩
    exact (prod p).mpr ⟨a,hf.input_mem_of_pairMember hx,x,hf.output_mem_of_pairMember hx,ax⟩
  have vW : ∃ h, M.mem h W := by
    obtainₛ h,hf,hr := ⟪a ∈ A ↦ y ∈ X | y = v⟫ using J
    exact ⟨h,memberW (fn0_of_function_l kp hf)⟩
  have hits (b : M.Domain) (bη : M.mem b η) :
      ∃ h, HitPrefix (M := M) A X P f b h := by
    obtainₛ fb,ff,fr := ⟪i ∈ b ↦ S ∈ P | rd_entry0_sat_l(i,S,f)⟫ using J
    · intro i ib
      obtain ⟨S,_,iS⟩ := fn.2.2 i (oe.transitive b bη i ib)
      exact ⟨S,iS⟩
    · intro i _ S T s t
      exact fn.1.2 i S T s t
    · intro i S _ iS
      exact fn.output_mem_of_pairMember iS
    obtain ⟨h,hf,read⟩ := wellordered_hitting_function_of_asc z hw lim wη asc rankA bη pow ff vX
      (fun i S iS => positive i S ((fr i S).mp iS).2)
    exact ⟨h,hf,fun i ib S SP iS => read i ib S SP ((fr i S).mpr ⟨ib,iS⟩)⟩
  have cand (i : M.Domain) (ik : M.mem i κ) :
      ∃ S, M.mem S PW ∧ PrefixHitOptions (M := M) A X P f q W i S ∧
        ∃ h, M.mem h S := by
    obtain ⟨b,bη,ib⟩ := qf.2.2 i ik
    obtainₛ S,sr := ⟪h ∈ W | HitPrefix(A,X,P,f,b,h)⟫
    obtain ⟨h,hh⟩ := hits b bη
    exact ⟨S,(pPW S).mpr (fun t ht => ((sr t).mp ht).1),⟨b,ib,sr⟩,
      h,(sr h).mpr ⟨memberW hh.1,hh⟩⟩
  have unique {i S T : M.Domain}
      (s : PrefixHitOptions (M := M) A X P f q W i S)
      (t : PrefixHitOptions (M := M) A X P f q W i T) : S = T := by
    obtain ⟨b,ib,sr⟩ := s
    obtain ⟨d,id',tr⟩ := t
    obtain rfl := qf.1.2 i b d ib id'
    exact z.1.eq_of_same_members S T (fun h => (sr h).trans (tr h).symm)
  obtainₛ (point) g,gf,gr := ⟪i ∈ κ ↦ S ∈ PW | PrefixHitOptions(A,X,P,f,q,W,i,S)⟫ using J
  case bound =>
    intro i S ik s
    obtain ⟨T,TP,t,_⟩ := cand i ik
    exact (unique s t).symm ▸ TP
  have pos (i S : M.Domain) (iS : M.PairMember J i S g) : ∃ h, M.mem h S := by
    obtain ⟨T,_,t,nt⟩ := cand i (gf.input_mem_of_pairMember iS)
    exact (unique ((gr i S).mp iS).2 t).symm ▸ nt
  obtain ⟨v',v'W⟩ := vW
  obtain ⟨G,gg,hit⟩ := wellordered_hitting_function_of_asc z hw lim wη asc rankA kη pPW gf v'W pos
  obtain ⟨H,hH,ev⟩ := image_function_evaluation_cover z lim rankA (fun _ h => h) gg vX
  refine ⟨H,hH,?_⟩
  intro i iη S SP iS
  obtain ⟨R,rr,ru⟩ := cq.2.2.1.2.2
  obtain ⟨b,bR,ib⟩ := (ru i).mp iη
  obtain ⟨j,jb⟩ := (rr b).mp bR
  have jk := qf.input_mem_of_pairMember jb
  obtain ⟨T,TP,jT⟩ := gf.2.2 j jk
  obtain ⟨a,_,h,hT,ah⟩ := hit j jk T TP jT
  obtain ⟨d,jd,tr⟩ := ((gr j T).mp jT).2
  obtain rfl := qf.1.2 j b d jb jd
  have hh := ((tr h).mp hT).2
  obtain ⟨x,_,y,yS,xy⟩ := hh.2 i ib S SP iS
  obtain ⟨p,pA,py⟩ := ev a h x y ah hh.1 xy
  exact ⟨p,pA,y,yS,py⟩


/-- In bare ZF, every ordinal below a cardinal successor injects into
the predecessor. This is a single actual ordinal injection. -/
theorem below_cardinal_successor_injects_predecessor
    {η μ b : M.Domain} (oe : M.IsOrdinal η)
    (succ : M.IsCardinalSuccessor J μ η) (bm : M.mem b μ) :
    M.CardinalLessOrEqual J b η := by
  let kp := ZF.modelsKP z
  obtain ⟨k,kc,_⟩ := ZF.ordinalCardinal_existsUnique z J (succ.1.1.mem bm)
  have kb : M.MemberSubset k b := by
    rcases KP.ordinal_trichotomy_l kp kc.1.1 (succ.1.1.mem bm) with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact (succ.1.1.mem bm).transitive k lt
    · exact (kc.1.2 b gt (kc.2.symm z J)).elim
  have km : M.mem k μ := by
    rcases KP.ordinal_trichotomy_l kp kc.1.1 succ.1.1 with eq | lt | gt
    · have bk : M.mem b k := eq.symm ▸ bm
      exact (KP.mem_irrefl_d kp b (kb b bk)).elim
    · exact lt
    · exact (KP.mem_irrefl_d kp μ (succ.1.1.transitive b bm μ (kb μ gt))).elim
  have ke : M.MemberSubset k η := by
    rcases KP.ordinal_trichotomy_l kp kc.1.1 oe with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact oe.transitive k lt
    · rcases succ.2.2 k kc.1 gt with eq | mk
      · exact (KP.mem_irrefl_d kp μ (eq.symm ▸ km)).elim
      · exact (KP.mem_irrefl_d kp μ (succ.1.1.transitive k km μ mk)).elim
  obtain ⟨f,fi⟩ := kc.2.symm z J
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J ke
  exact ZF.exists_compositionInjection z J fi.1 gi

set_predicate PaddedHitRow / paddedHitRow_m (f g X i T) in M :=
  ⟪(∃ a, rd_entry0_sat_l(a,i,g) ∧ rd_entry0_sat_l(a,T,f)) ∨
    (T = X ∧ ¬ ∃ a, rd_entry0_sat_l(a,i,g))⟫

/-- A singular ASC's full-length hitting map works for every
shorter-than-successor ordinal family, by padding an actual injection
into η. The padding row is the nonempty carrier itself. -/
theorem singular_asc_successor_short_hitting
    {ω η μ b A X P f v : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (sing : M.IsSingularCardinal J η)
    (asc : AlmostSupercompactLimit z ω η)
    (succ : M.IsCardinalSuccessor J μ η) (bm : M.mem b μ)
    (rankA : V_d J η A) (pow : M.IsPowerSetOf P X)
    (fn : M.IsSetFunctionFromTo J f b P) (vX : M.mem v X)
    (positive : ∀ i S, M.PairMember J i S f → ∃ y, M.mem y S) :
    ∃ h, HitPrefix (M := M) A X P f b h := by
  let kp := ZF.modelsKP z
  obtain ⟨g,gi⟩ := below_cardinal_successor_injects_predecessor z sing.1.1 succ bm
  obtainₛ F,Ff,Fr := ⟪i ∈ η ↦ T ∈ P | PaddedHitRow(f,g,X,i,T)⟫ using J
  · intro i _
    by_cases ex : ∃ a, M.PairMember J a i g
    · obtain ⟨a,ai⟩ := ex
      obtain ⟨T,_,aT⟩ := fn.2.2 a (gi.1.input_mem_of_pairMember ai)
      exact ⟨T,.inl ⟨a,ai,aT⟩⟩
    · exact ⟨X,.inr ⟨fun _ => Iff.rfl,ex⟩⟩
  · intro i _ T S ht hs
    rcases ht with ⟨a,ai,aT⟩ | ⟨te,hn⟩ <;>
      rcases hs with ⟨a',a'i,a's⟩ | ⟨se,hn'⟩
    · obtain rfl := gi.2 a a' i ai a'i
      exact fn.1.2 a T S aT a's
    · exact (hn' ⟨a,ai⟩).elim
    · exact (hn ⟨a',a'i⟩).elim
    · exact z.1.eq_of_same_members T S (fun x => (te x).trans (se x).symm)
  · intro i T _ ht
    rcases ht with ⟨a,_,aT⟩ | ⟨te,_⟩
    · exact fn.output_mem_of_pairMember aT
    · exact (pow T).mpr (fun x hx => (te x).mp hx)
  have pos (i T : M.Domain) (it : M.PairMember J i T F) : ∃ y, M.mem y T := by
    rcases ((Fr i T).mp it).2 with ⟨a,_,aT⟩ | ⟨te,_⟩
    · exact positive a T aT
    · exact ⟨v,(te v).mpr vX⟩
  obtain ⟨h,hf,read⟩ := singular_asc_full_length_hitting z hw wη sing asc rankA pow Ff vX pos
  refine ⟨h,hf,fun i ib S SP iS => ?_⟩
  obtain ⟨j,jη,ij⟩ := gi.1.2.2 i ib
  exact read j jη S SP ((Fr j S).mpr ⟨jη,.inl ⟨i,ij,iS⟩⟩)

/-- Actual representative pool for an arbitrary nonempty family
indexed below η⁺, not just separate pools for prefixes. -/
theorem singular_asc_successor_wellordered_collection
    {ω η μ b A B : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (sing : M.IsSingularCardinal J η)
    (asc : AlmostSupercompactLimit z ω η)
    (succ : M.IsCardinalSuccessor J μ η) (bm : M.mem b μ)
    (rankA : V_d J η A) (powA : M.IsPowerSetOf B A) :
    ∀ F f, M.IsSetFunctionFromTo J f b F →
      (∀ i S, M.PairMember J i S f → ∃ y, M.mem y S) →
      ∃ S, M.CardinalLessOrEqual J S B ∧
        (∀ i T, M.PairMember J i T f → ∃ y, M.mem y S ∧ M.mem y T) ∧
        ((∀ x, ¬ M.mem x S) ∨ ModelOnto z A S) := by
  intro F f ff positive
  obtainₛ X,hX := ⟪⋃F⟫
  obtainₛ P,hP := ⟪𝒫(X)⟫
  have fP : M.IsSetFunctionFromTo J f b P := ⟨ff.1,ff.2.1,fun i ib => by
    obtain ⟨T,TF,iT⟩ := ff.2.2 i ib
    exact ⟨T,(hP T).mpr (fun x xT => (hX x).mpr ⟨T,TF,xT⟩),iT⟩⟩
  by_cases ne : ∃ v, M.mem v X
  · obtain ⟨v,vX⟩ := ne
    obtain ⟨h,hFn,under⟩ := singular_asc_successor_short_hitting z hw wη sing asc succ bm rankA hP fP vX positive
    let hf := fn0_function_l (ZF.modelsKP z) hFn
    obtainₛ S,rr := ⟪ranₛ(h)⟫ using J
    have hS : M.IsSetFunctionFromTo J h A S := ⟨hf.1,hf.2.1,fun x xA => by
      obtain ⟨y,yX,xy⟩ := hf.2.2 x xA
      exact ⟨y,(rr y).mpr ⟨x,xy⟩,xy⟩⟩
    have onto : M.IsSetSurjectiveOnto J h A S := fun y hy => by
      obtain ⟨x,xy⟩ := (rr y).mp hy
      exact ⟨x,hf.input_mem_of_pairMember xy,xy⟩
    refine ⟨S,onto_injects_into_power z hS onto powA,?_,.inr ⟨h,hS,onto⟩⟩
    intro i T iT
    obtain ⟨x,_,y,yT,xy⟩ := under i (ff.input_mem_of_pairMember iT) T (fP.output_mem_of_pairMember iT) iT
    exact ⟨y,(rr y).mpr ⟨x,xy⟩,yT⟩
  · obtain ⟨e,ee,_⟩ := hw.1.1
    refine ⟨e,ZF.exists_inclusionInjection z J (fun x hx => (ee x hx).elim),?_,.inl ee⟩
    intro i T iT
    obtain ⟨y,yT⟩ := positive i T iT
    exact (ne ⟨y,(hX y).mpr ⟨T,ff.output_mem_of_pairMember iT,yT⟩⟩).elim

#print axioms singular_asc_full_length_hitting
#print axioms below_cardinal_successor_injects_predecessor
#print axioms singular_asc_successor_short_hitting
#print axioms singular_asc_successor_wellordered_collection
end Goldberg.Internal
