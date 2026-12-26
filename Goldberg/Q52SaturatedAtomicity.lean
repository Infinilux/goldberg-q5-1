import Goldberg.Q52DerivedSaturation
import Goldberg.Q52ThinAtomicity

/-! A saturated highly complete ordinal filter admits small actual
pattern decompositions. We use the already verified weak ordinal
collection of separators, and ultrafilters complete above the
saturation index. Neither arbitrary choices nor U-completeness
above the rank Berkeley cardinal are assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The absence of an internally indexed disjoint positive family. -/
def Q52Saturated (δ G k : M.Domain) : Prop :=
  ∀ f P, M.IsPowerSetOf P δ → M.IsSetFunctionFromTo J f k P →
    (∀ i A, M.PairMember J i A f → Q52Positive (M := M) δ G A) →
    (∀ i l A B, M.PairMember J i A f → M.PairMember J l B f → i ≠ l →
      ∀ x, M.mem x A → ¬ M.mem x B) → False

private set_predicate SaturatedBadFiberComplement / saturatedBadFiberComplement_m (δ G R p C) in M :=
  ⟪∃ A, PatternFiber(δ,R,p,A) ∧
    ∀ x, x ∈ C ↔ x ∈ δ ∧ (Q52Positive(δ,G,A) ∨ x ∉ A)⟫
private set_predicate LeastFiberMember / leastFiberMember_m (A i) in M :=
  ⟪i ∈ A ∧ ∀ x ∈ A, x = i ∨ i ∈ x⟫

/-- Every small actual membership-pattern pool partitions a G-large
set into at most the saturation bound many positive fibres. The
enumeration is actual, using the least ordinal in each disjoint
positive fibre. -/
theorem saturated_pattern_partition
    {δ ε G k R PR PPR P : M.Domain}
    (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε) (ok : M.IsOrdinal k)
    (fil : IsFilter_d (ℳ := M) δ G) (_proper : Proper_d G) (complete : OrdComplete z ε G)
    (sat : Q52Saturated z δ G k)
    (pow : M.IsPowerSetOf P δ) (_rp : M.MemberSubset R P)
    (pr : M.IsPowerSetOf PR R) (ppr : M.IsPowerSetOf PPR PR)
    (small : ¬ M.CardinalLessOrEqual J ε PPR) :
    ∃ At D τ f, M.mem D G ∧ M.mem τ k ∧ M.IsSetBijectionFromTo J f τ At ∧
      (∀ A, M.mem A At ↔ M.mem A P ∧ (∃ p, M.mem p PR ∧ PatternFiber (M := M) δ R p A) ∧
        Q52Positive (M := M) δ G A) ∧
      (∀ x, M.mem x D → ∃ A, M.mem A At ∧ M.mem x A) ∧
      ∀ A B x, M.mem A At → M.mem B At → M.mem x A → M.mem x B → A = B := by
  classical
  have pat_exists (p : M.Domain) : ∃ A, PatternFiber (M := M) δ R p A := by
    obtainₛ A,ar := ⟪x ∈ δ | PatternCode(R,x,p)⟫
    exact ⟨A,ar⟩
  have patEq {p q x : M.Domain} (hp : PatternCode (M := M) R x p) (hq : PatternCode (M := M) R x q) :
      p = q := z.1.eq_of_same_members p q (fun B => (hp B).trans (hq B).symm)
  have comp_exists (p : M.Domain) : ∃ C, M.mem C G ∧ SaturatedBadFiberComplement (M := M) δ G R p C := by
    obtain ⟨A,ar⟩ := pat_exists p
    by_cases pos : Q52Positive (M := M) δ G A
    · exact ⟨δ,fil.2.1,A,ar,fun x => ⟨fun xd => ⟨xd,.inl pos⟩,And.left⟩⟩
    · obtainₛ C,cr := ⟪x ∈ δ | x ∉ A⟫
      have ad : M.MemberSubset A δ := fun x xa => ((ar x).mp xa).1
      have ex : ∃ B, M.mem B G ∧ ∀ x, M.mem x B → ¬ M.mem x A := by
        apply Classical.byContradiction
        intro no
        apply pos
        exact ⟨ad,fun B BG => by
          apply Classical.byContradiction
          intro bad
          exact no ⟨B,BG,fun x xb xa => bad ⟨x,xa,xb⟩⟩⟩
      obtain ⟨B,BG,sub⟩ := ex
      exact ⟨C,fil.2.2.1 B C BG (fun x xb => (cr x).mpr ⟨fil.1 B BG x xb,sub x xb⟩)
        (fun x xc => ((cr x).mp xc).1),A,ar,fun x => (cr x).trans
          ⟨fun h => ⟨h.1,.inr h.2⟩,fun h => ⟨h.1,h.2.resolve_left pos⟩⟩⟩
  have comp_unique {p C D : M.Domain}
      (h : SaturatedBadFiberComplement (M := M) δ G R p C)
      (h' : SaturatedBadFiberComplement (M := M) δ G R p D) : C = D := by
    obtain ⟨A,ar,cr⟩ := h
    obtain ⟨B,br,dr⟩ := h'
    obtain rfl := z.1.eq_of_same_members A B (fun x => (ar x).trans (br x).symm)
    exact z.1.eq_of_same_members C D (fun x => (cr x).trans (dr x).symm)
  obtainₛ (point) g,gg,gr := ⟪p ∈ PR ↦ C ∈ G | SaturatedBadFiberComplement(δ,G,R,p,C)⟫ using J
  case bound =>
    intro p C _ h
    obtain ⟨D,DG,h'⟩ := comp_exists p
    exact (comp_unique h h').symm ▸ DG
  obtainₛ H,hr := ⟪ranₛ(g)⟫ via gg
  have hG : M.MemberSubset H G := fun C ch => ((hr C).mp ch).elim fun p pc => gg.output_mem_of_pairMember pc
  have gH : M.IsSetFunctionFromTo J g PR H := ⟨gg.1,gg.2.1,fun p hp => by
    obtain ⟨C,_,pC⟩ := gg.2.2 p hp
    exact ⟨C,(hr C).mpr ⟨p,pC⟩,pC⟩⟩
  have ontoH : M.IsSetSurjectiveOnto J g PR H := fun C ch =>
    ((hr C).mp ch).imp fun p pc => ⟨gg.input_mem_of_pairMember pc,pc⟩
  obtainₛ PH,hPH := ⟪𝒫(H)⟫
  have noH : ¬ M.CardinalLessOrEqual J ε PH := by
    intro ⟨j,ji⟩
    obtain ⟨l,li⟩ := power_preimage_injection_of_onto z gH ontoH hPH ppr
    exact small (ZF.exists_compositionInjection z J ji li)
  obtain ⟨D,DG,sub⟩ := ordinal_filter_small_family_intersection z od oe fil complete hG hPH noH
  obtainₛ At,ar := ⟪A ∈ P | (∃ p ∈ PR, PatternFiber(δ,R,p,A)) ∧ Q52Positive(δ,G,A)⟫
  have cover x (xd : M.mem x D) : ∃ A, M.mem A At ∧ M.mem x A := by
    have xδ := fil.1 D DG x xd
    obtainₛ p,pc := ⟪B ∈ R | x ∈ B⟫
    have pPR := (pr p).mpr fun B BP => ((pc B).mp BP).1
    obtain ⟨T,_,pT⟩ := gg.2.2 p pPR
    obtain ⟨A,ac,tc⟩ := ((gr p T).mp pT).2
    have xa := (ac x).mpr ⟨xδ,pc⟩
    have xt := sub T ((hr T).mpr ⟨p,pT⟩) x xd
    have pos := ((tc x).mp xt).2.resolve_right (fun no => no xa)
    exact ⟨A,(ar A).mpr ⟨(pow A).mpr pos.1,⟨p,pPR,ac⟩,pos⟩,xa⟩
  have disjoint (A B x : M.Domain) (aa : M.mem A At) (ba : M.mem B At)
      (xa : M.mem x A) (xb : M.mem x B) : A = B := by
    obtain ⟨_,⟨p,_,ac⟩,_⟩ := (ar A).mp aa
    obtain ⟨_,⟨q,_,bc⟩,_⟩ := (ar B).mp ba
    obtain rfl := patEq ((ac x).mp xa).2 ((bc x).mp xb).2
    exact z.1.eq_of_same_members A B (fun t => (ac t).trans (bc t).symm)
  have noAt : ¬ M.CardinalLessOrEqual J k At := by
    rintro ⟨e,ei⟩
    have fP := ei.1.mono_target_l J (fun A aa => ((ar A).mp aa).1)
    apply sat e P pow fP (fun i A ia => ((ar A).mp (ei.1.output_mem_of_pairMember ia)).2.2)
    intro i l A B ia lb ne x xa xb
    obtain eq := disjoint A B x (ei.1.output_mem_of_pairMember ia) (ei.1.output_mem_of_pairMember lb) xa xb
    exact ne (ei.2 i l A ia (eq.symm ▸ lb))
  obtainₛ m,mf,mr := ⟪A ∈ At ↦ i ∈ δ | LeastFiberMember(A,i)⟫
  case total =>
    intro A aa
    have pos := ((ar A).mp aa).2.2
    obtain ⟨i,ia,min⟩ := od.least_eq_l z.1 pos.1 (pos.2 δ fil.2.1 |>.imp fun x h => h.1)
    exact ⟨i,ia,fun x xa => (min x xa).elim (fun eq => .inl (eq ▸ fun _ => Iff.rfl)) Or.inr⟩
  case unique =>
    intro A aa i l hi hl
    rcases hi.2 l hl.1 with eq | il
    · exact (z.1.eq_of_same_members l i eq).symm
    · rcases hl.2 i hi.1 with eq | li
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) l ((z.1.eq_of_same_members i l eq) ▸ il)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) i
          ((od.mem (((ar A).mp aa).2.2.1 i hi.1)).transitive l li i il)).elim
  case bound =>
    intro A i aa hi
    exact ((ar A).mp aa).2.2.1 i hi.1
  have inj : M.IsSetInjectionFromTo J m At δ := ⟨mf,fun A B i ai bi =>
    disjoint A B i (mf.input_mem_of_pairMember ai) (mf.input_mem_of_pairMember bi)
      ((mr A i).mp ai).2.1 ((mr B i).mp bi).2.1⟩
  obtainₛ Q,qr := ⟪ranₛ(m)⟫ via mf
  have qδ : M.MemberSubset Q δ := fun i iq =>
    ((qr i).mp iq).elim fun A ai => mf.output_mem_of_pairMember ai
  have mb : M.IsSetBijectionFromTo J m At Q :=
    ⟨⟨⟨mf.1,mf.2.1,fun A aa => by
      obtain ⟨i,_,ai⟩ := mf.2.2 A aa
      exact ⟨i,(qr i).mpr ⟨A,ai⟩,ai⟩⟩,inj.2⟩,
      fun i iq => ((qr i).mp iq).imp fun A ai => ⟨mf.input_mem_of_pairMember ai,ai⟩⟩
  obtain ⟨τ,t,trank⟩ := or_subset_rank_l J z od qδ
  obtain ⟨v,vb⟩ := ZF.exists_compositionBijection z J mb trank.2.1
  obtain ⟨f,fb,_⟩ := ZF.exists_inverseBijectionWithPairs z J vb
  have tk : M.mem τ k := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) trank.1 ok with eq | lt | gt
    · exact (noAt ⟨f,eq ▸ fb.1⟩).elim
    · exact lt
    · obtain ⟨w,wi⟩ := ZF.exists_inclusionInjection z J (trank.1.transitive k gt)
      exact (noAt (ZF.exists_compositionInjection z J wi fb.1)).elim
  exact ⟨At,D,τ,f,DG,tk,fb,ar,cover,disjoint⟩

#print axioms saturated_pattern_partition
theorem ultrafilter_selects_from_complete_small_cover {δ ν U S I P L : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := M) δ U)
    (complete : OrdComplete z ν U) (small : M.mem I ν)
    (sU : M.mem S U) (lU : M.mem L U)
    (bounds : ∀ i B, M.PairMember J i B P → M.MemberSubset B δ)
    (cover : ∀ a, M.mem a S → M.mem a L → ∃ i B, M.mem i I ∧ M.PairMember J i B P ∧ M.mem a B)
    (rows : ∀ i, M.mem i I → ∃ B, M.PairMember J i B P)
    (functional : ∀ i B B', M.PairMember J i B P → M.PairMember J i B' P → B = B') :
    ∃ i B, M.mem i I ∧ M.PairMember J i B P ∧ M.mem B U := by
  classical
  apply Classical.byContradiction
  intro none
  obtainₛ Q,hQ := ⟪𝒫(δ)⟫
  obtainₛ (point) g,gf,gr := ⟪i ∈ I ↦ T ∈ U |
    ∃ B, Formula.satisfies_orderedPairMem_iff(i,B,P) ∧
      ∀ a, a ∈ T ↔ a ∈ δ ∧ a ∉ B⟫ using J
  case value =>
    intro i hi
    obtain ⟨B,iB⟩ := rows i hi
    obtainₛ T,tr := ⟪a ∈ δ | a ∉ B⟫
    have TU : M.mem T U := (FilterZF.maximal_decides_d (ZF.modelsKP z) hQ ultra (bounds i B iB) tr).elim
      (fun bU => (none ⟨i,B,hi,iB,bU⟩).elim) id
    refine ⟨T,TU,⟨B,iB,tr⟩,?_⟩
    intro D hd
    obtain ⟨B',iB',dr⟩ := hd
    obtain rfl := functional i B B' iB iB'
    exact z.1.eq_of_same_members T D (fun a => (tr a).trans (dr a).symm)
  obtain ⟨T,TU,tr⟩ := complete I g small gf
  obtain ⟨X,xU,xS,xL⟩ := ultra.1.2.2.2 S L sU lU
  obtain ⟨Y,yU,yX,yT⟩ := ultra.1.2.2.2 X T xU TU
  obtain ⟨a,ay⟩ := ultra.2.1 Y yU
  have as' := xS a (yX a ay)
  have al := xL a (yX a ay)
  obtain ⟨i,B,hi,iB,aB⟩ := cover a as' al
  obtain ⟨T',_,iT'⟩ := gf.2.2 i hi
  obtain ⟨B',iB',read⟩ := ((gr i T').mp iT').2
  obtain rfl := functional i B B' iB iB'
  exact ((read a).mp (tr i T' hi iT' a (yT a ay))).2 aB


/-- Two ultrafilters that contain the same pattern fibre agree
on every set from the actual distinguishing pool. -/
theorem same_pattern_fiber_membership
    {δ R p A U W B : M.Domain}
    (u : Maximal_d (ℳ := M) δ U) (w : Maximal_d (ℳ := M) δ W)
    (fiber : PatternFiber (M := M) δ R p A)
    (au : M.mem A U) (aw : M.mem A W)
    (br : M.mem B R) (bd : M.MemberSubset B δ) :
    M.mem B U ↔ M.mem B W := by
  have value (x : M.Domain) (xa : M.mem x A) : M.mem B p ↔ M.mem x B :=
    ((((fiber x).mp xa).2 B)).trans ⟨And.right,fun xb => ⟨br,xb⟩⟩
  have both {T : M.Domain} (t : Maximal_d (ℳ := M) δ T) (at' : M.mem A T) :
      M.mem B p ↔ M.mem B T := by
    refine ⟨fun bp => t.1.2.2.1 A B at' (fun x xa => (value x xa).mp bp) bd,?_⟩
    intro bt
    obtain ⟨C,ct,ca,cb⟩ := t.1.2.2.2 A B at' bt
    obtain ⟨x,xc⟩ := t.2.1 C ct
    exact (value x (ca x xc)).mpr (cb x xc)
  exact (both u au).symm.trans (both w aw)

/-- Every ultrafilter in a sufficiently complete family extending G
selects a unique positive fibre of the small partition. The
distinguishing pool makes that fibre unique to the ultrafilter. -/
theorem measure_family_injects_into_saturated_pattern_fibers
    {δ G k ν R PR P At D τ f L : M.Domain}
    (kt : M.mem τ k) (kn : M.mem k ν) (on : M.IsOrdinal ν)
    (fb : M.IsSetBijectionFromTo J f τ At) (DG : M.mem D G)
    (pow : M.IsPowerSetOf P δ) (rp : M.MemberSubset R P)
    (ar : ∀ A, M.mem A At ↔ M.mem A P ∧ (∃ p, M.mem p PR ∧ PatternFiber (M := M) δ R p A) ∧
      Q52Positive (M := M) δ G A)
    (cover : ∀ x, M.mem x D → ∃ A, M.mem A At ∧ M.mem x A)
    (disj : ∀ A B x, M.mem A At → M.mem B At → M.mem x A → M.mem x B → A = B)
    (members : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U ∧ OrdComplete z ν U ∧ M.MemberSubset G U)
    (separate : ∀ U W, M.mem U L → M.mem W L → U ≠ W →
      ∃ B, M.mem B R ∧ ¬ (M.mem B U ↔ M.mem B W)) :
    M.CardinalLessOrEqual J L At := by
  have picks (U : M.Domain) (ul : M.mem U L) : ∃ A, M.mem A At ∧ M.mem A U := by
    obtain ⟨u,comp,sub⟩ := members U ul
    obtain ⟨i,A,_,ia,au⟩ := ultrafilter_selects_from_complete_small_cover z u comp
      (on.transitive k kn τ kt) u.1.2.1 (sub D DG)
      (fun i A ia => (pow A).mp ((ar A).mp (fb.1.1.output_mem_of_pairMember ia)).1)
      (fun x _ xd => by
        obtain ⟨A,aa,xa⟩ := cover x xd
        obtain ⟨i,it,ia⟩ := fb.2 A aa
        exact ⟨i,A,it,ia,xa⟩)
      (fun i it => by obtain ⟨A,_,ia⟩ := fb.1.1.2.2 i it; exact ⟨A,ia⟩)
      fb.1.1.1.2
    exact ⟨A,fb.1.1.output_mem_of_pairMember ia,au⟩
  obtainₛ m,mf,mr := ⟪U ∈ L ↦ A ∈ At | A ∈ U ∧ A ∈ At⟫
  case total =>
    intro U ul
    obtain ⟨A,aa,au⟩ := picks U ul
    exact ⟨A,au,aa⟩
  case unique =>
    intro U ul A B ha hb
    have u := (members U ul).1
    obtain ⟨C,cu,ca,cb⟩ := u.1.2.2.2 A B ha.1 hb.1
    obtain ⟨x,xc⟩ := u.2.1 C cu
    exact disj A B x ha.2 hb.2 (ca x xc) (cb x xc)
  refine ⟨m,⟨mf,fun U W A ua wa => ?_⟩⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨B,br,diff⟩ := separate U W (mf.input_mem_of_pairMember ua) (mf.input_mem_of_pairMember wa) ne
  obtain ⟨_,⟨p,_,fiber⟩,_⟩ := (ar A).mp (mf.output_mem_of_pairMember ua)
  exact diff (same_pattern_fiber_membership (members U (mf.input_mem_of_pairMember ua)).1
    (members W (mf.input_mem_of_pairMember wa)).1 fiber
    ((mr U A).mp ua).2.1 ((mr W A).mp wa).2.1 br ((pow B).mp (rp B br)))

#print axioms measure_family_injects_into_saturated_pattern_fibers
end Goldberg.Internal
