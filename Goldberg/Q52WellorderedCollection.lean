import Goldberg.AscCover
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! Uniform wellordered collection via almost-supercompact rank graphs.
A single low rank is enough for the hitting map. At a limit of short
prefixes, reflect short hitting maps into one graph's image and evaluate
all of them at once. This is not a sequence of chosen witnesses. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate HitPrefix / hitPrefix_m (A X P f b h) in M :=
  ⟪fn0_sat_l(A,X,h) ∧ ∀ i ∈ b, ∀ S ∈ P, rd_entry0_sat_l(i,S,f) →
    ∃ x ∈ A, ∃ y ∈ S, rd_entry0_sat_l(x,y,h)⟫

theorem hitPrefix_delta {n : Nat} (A X P f b h : Term n) :
    Formula.IsDelta0 (hitPrefix_m A X P f b h) :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _ (rd_entry0_delta_l ..))))))

private set_predicate HitPrefixBad / hitPrefixBad_m (A X P f b) in M :=
  ⟪¬ ∃ h, HitPrefix(A,X,P,f,b,h)⟫

include z in
private theorem least_bad_hit_prefix {A X P f b : M.Domain}
    (ob : M.IsOrdinal b) (bad : HitPrefixBad (M := M) A X P f b) :
    ∃ a, (a = b ∨ M.mem a b) ∧ HitPrefixBad (M := M) A X P f a ∧
      ∀ i, M.mem i a → ∃ h, HitPrefix (M := M) A X P f i h := by
  let kp := ZF.modelsKP z
  obtainₛ t,ht := ⟪succₛ(b)⟫
  have ot := KP.successor_isOrdinal kp ob ht
  obtainₛ S,hS := ⟪i ∈ t | HitPrefixBad(A,X,P,f,i)⟫
  obtain ⟨a,as,least⟩ := ot.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨b,(hS b).mpr ⟨ht.predecessor_mem,bad⟩⟩
  have atS := ((hS a).mp as).1
  refine ⟨a,?_,((hS a).mp as).2,?_⟩
  · rcases (ht a).mp atS with ab | eq
    · exact .inr ab
    · exact .inl (z.1.eq_of_same_members a b eq)
  · intro i ia
    apply Classical.byContradiction
    intro no
    have ist := (hS i).mpr ⟨ot.transitive a atS i ia,no⟩
    rcases least i ist with eq | ai
    · exact KP.mem_irrefl_d kp a (eq.symm ▸ ia)
    · exact KP.mem_irrefl_d kp a ((ot.mem atS).transitive i ia a ai)

private set_predicate HitTagged / hitTagged_m (p A e h y) in M :=
  ⟪∃ x ∈ A, KPair_d(p,x,e) ∧ rd_entry0_sat_l(x,y,h)⟫

/-- The old hitting function is preserved on tagged inputs while
one additional point is given a separate position. -/
theorem hit_function_add_point
    {η A X e h v : M.Domain}
    (lim : M.IsLimitOrdinal η) (rank : V_d J η A)
    (ee : (∀ x, ¬ M.mem x e)) (eA : M.mem e A) (vX : M.mem v X)
    (hf : Fn0_d A X h) :
    ∃ H, Fn0_d A X H ∧ Rd_entry_d e v H ∧
      ∀ x y, Rd_entry_d x y h → ∃ p, M.mem p A ∧ Rd_entry_d p y H := by
  let kp := ZF.modelsKP z
  let ff := fn0_function_l kp hf
  have unique p y y' (hy : HitTagged (M := M) p A e h y)
      (hy' : HitTagged (M := M) p A e h y') : y = y' := by
    obtain ⟨x,_,xy,hh⟩ := hy
    obtain ⟨x',_,xy',hh'⟩ := hy'
    obtain ⟨rfl,_⟩ := kpair_injective_l M xy xy'
    exact ff.1.2 x y y' hh hh'
  obtainₛ H,hH,read := ⟪p ∈ A ↦ y ∈ X |
    HitTagged(p,A,e,h,y) ∨ (y = v ∧ ¬ ∃ t, HitTagged(p,A,e,h,t))⟫ using J
  · intro p _
    by_cases ex : ∃ t, HitTagged (M := M) p A e h t
    · exact ex.imp fun _ ht => .inl ht
    · exact ⟨v,.inr ⟨rfl,ex⟩⟩
  · intro p _ x y hx hy
    rcases hx with h | ⟨rfl,h⟩ <;> rcases hy with h' | ⟨rfl,h'⟩
    · exact unique p x y h h'
    · exact (h' ⟨x,h⟩).elim
    · exact (h ⟨y,h'⟩).elim
    · rfl
  · intro p y _ hy
    rcases hy with ⟨x,_,_,xy⟩ | ⟨rfl,_⟩
    · exact ff.output_mem_of_pairMember xy
    · exact vX
  · refine ⟨H,fn0_of_function_l kp hH,(read e v).mpr ⟨eA,.inr ⟨rfl,?_⟩⟩,?_⟩
    · rintro ⟨t,x,_,pair,_⟩
      obtain ⟨s,_,_,_,members⟩ := pair
      exact ee s ((members s).mpr (.inl rfl))
    · intro x y xy
      obtain ⟨p,pair⟩ := (J).total x e
      have pA := ZF.v_kpair_mem_l z lim rank (ff.input_mem_of_pairMember xy) eA pair
      exact ⟨p,pA,(read p y).mpr ⟨pA,.inl ⟨x,ff.input_mem_of_pairMember xy,pair,xy⟩⟩⟩

private set_predicate HitEval / hitEval_m (p V A X g y) in M :=
  ⟪∃ a ∈ V, ∃ x ∈ A, ∃ h, KPair_d(p,a,x) ∧ rd_entry0_sat_l(a,h,g) ∧
    fn0_sat_l(A,X,h) ∧ rd_entry0_sat_l(x,y,h)⟫

/-- Combine all actual evaluations of image functions into one rank
bounded map, without making a choice of any of the component functions. -/
theorem image_function_evaluation_cover
    {η A V W g X v : M.Domain}
    (lim : M.IsLimitOrdinal η) (rank : V_d J η A)
    (sub : M.MemberSubset V A) (vg : Fn0_d V W g) (vX : M.mem v X) :
    ∃ H, Fn0_d A X H ∧ ∀ a h x y,
      Rd_entry_d a h g → Fn0_d A X h → Rd_entry_d x y h →
      ∃ p, M.mem p A ∧ Rd_entry_d p y H := by
  let kp := ZF.modelsKP z
  let gg := fn0_function_l kp vg
  have unique p y y' (hy : HitEval (M := M) p V A X g y)
      (hy' : HitEval (M := M) p V A X g y') : y = y' := by
    obtain ⟨a,_,x,_,h,pax,ah,hf,xy⟩ := hy
    obtain ⟨a',_,x',_,h',pa'x',a'h',_,xy'⟩ := hy'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pax pa'x'
    obtain rfl := gg.1.2 a h h' ah a'h'
    exact (fn0_function_l kp hf).1.2 x y y' xy xy'
  obtainₛ H,hH,read := ⟪p ∈ A ↦ y ∈ X |
    HitEval(p,V,A,X,g,y) ∨ (y = v ∧ ¬ ∃ t, HitEval(p,V,A,X,g,t))⟫ using J
  · intro p _
    by_cases ex : ∃ t, HitEval (M := M) p V A X g t
    · exact ex.imp fun _ ht => .inl ht
    · exact ⟨v,.inr ⟨rfl,ex⟩⟩
  · intro p _ x y hx hy
    rcases hx with h | ⟨rfl,h⟩ <;> rcases hy with h' | ⟨rfl,h'⟩
    · exact unique p x y h h'
    · exact (h' ⟨x,h⟩).elim
    · exact (h ⟨y,h'⟩).elim
    · rfl
  · intro p y _ hy
    rcases hy with ⟨a,_,x,_,h,_,_,hf,xy⟩ | ⟨rfl,_⟩
    · exact (fn0_function_l kp hf).output_mem_of_pairMember xy
    · exact vX
  · refine ⟨H,fn0_of_function_l kp hH,?_⟩
    intro a h x y ah hf xy
    have aV := gg.input_mem_of_pairMember ah
    have xA := (fn0_function_l kp hf).input_mem_of_pairMember xy
    obtain ⟨p,pair⟩ := (J).total a x
    have pA := ZF.v_kpair_mem_l z lim rank (sub a aV) xA pair
    exact ⟨p,pA,(read p y).mpr ⟨pA,.inl ⟨a,aV,x,xA,h,pair,ah,hf,xy⟩⟩⟩

/-- Actual hitting function into the union-carrier of an arbitrary
ordinal-indexed nonempty family. One fixed limit rank Vη works for
every index length b<η. -/
theorem wellordered_hitting_function_of_asc
    {ω η A X P b f v : M.Domain}
    (hw : M.IsOmega ω) (limη : M.IsLimitOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η) (rankA : V_d J η A)
    (bη : M.mem b η) (pow : M.IsPowerSetOf P X)
    (fn : M.IsSetFunctionFromTo J f b P) (vX : M.mem v X)
    (positive : ∀ i S, M.PairMember J i S f → ∃ y, M.mem y S) :
    ∃ h, HitPrefix (M := M) A X P f b h := by
  let kp := ZF.modelsKP z
  obtain ⟨e,ee,ew⟩ := hw.1.1
  have eA := (v_transitive_l J rankA) ω (ZF.v_ordinal_mem_l J z rankA wη) e ew
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ab,aBad,earlier⟩ := least_bad_hit_prefix z (limη.1.mem bη) bad
  have aη : M.mem a η := ab.elim (fun eq => eq.symm ▸ bη)
    (fun h => limη.1.transitive b bη a h)
  have oa := limη.1.mem aη
  have asub : M.MemberSubset a b := ab.elim (fun eq => eq ▸ fun _ h => h)
    (fun h => (limη.1.mem bη).transitive a h)
  have al : M.IsLimitOrdinal a := by
    refine ⟨oa,?_,?_⟩
    · apply Classical.byContradiction
      intro no
      obtainₛ H,hH,read := ⟪p ∈ A ↦ y ∈ X | y = v⟫ using J
      exact aBad ⟨H,fn0_of_function_l kp hH,fun i ia => (no ⟨i,ia⟩).elim⟩
    · intro i ia
      apply Classical.byContradiction
      intro no
      obtain ⟨h,hh,under⟩ := earlier i ia
      obtain ⟨S,SP,iS⟩ := fn.2.2 i (asub i ia)
      obtain ⟨y,yS⟩ := positive i S iS
      obtain ⟨H,hH,edge,cover⟩ := hit_function_add_point z limη rankA ee eA ((pow S).mp SP y yS) hh
      apply aBad
      refine ⟨H,hH,fun j ja T TP jT => ?_⟩
      rcases oa.compare_eq_l z.1 ja ia with eq | ji | ij
      · subst j
        have eq := fn.1.2 i T S jT iS
        exact ⟨e,eA,y,eq.symm ▸ yS,edge⟩
      · obtain ⟨x,_,w,wT,xw⟩ := under j ji T TP jT
        obtain ⟨p,pA,pw⟩ := cover x w xw
        exact ⟨p,pA,w,wT,pw⟩
      · exact (no ⟨j,ja,ij⟩).elim
  obtain ⟨p₀,hp₀⟩ := (J).total A X
  obtain ⟨p₁,hp₁⟩ := (J).total P f
  obtain ⟨p,hp⟩ := (J).total p₀ p₁
  obtain ⟨α,W,rW,lW,pW,eW,_,_⟩ := limit_rank_for_parameters z (A := p) (ρ := η) (lam := η) (ζ := η)
  have eα := ZF.v_ordinal_height_l z rW limη.1 eW
  obtain ⟨ν,V,c,d,R,T,g,p',ne,rV,lV,src,dst,map,fix,ep⟩ :=
    asc a α W p aη eα rW lW pW
  have tv := v_transitive_l J rV
  have tw := v_transitive_l J rW
  obtain ⟨u,u',_,_,_,eu,eu'⟩ := map.kpair_preimage_l z hw tv tw src dst ep hp
  obtain ⟨A',X',_,_,_,eA',eX'⟩ := map.kpair_preimage_l z hw tv tw src dst eu hp₀
  obtain ⟨P',f',_,_,_,eP',ef'⟩ := map.kpair_preimage_l z hw tv tw src dst eu' hp₁
  have aV := map.1.1.input_mem_of_pairMember fix
  have AW := map.1.1.output_mem_of_pairMember eA'
  have XW := map.1.1.output_mem_of_pairMember eX'
  have sub := ZF.v_mono_l J z rV rankA (limη.1.transitive ν ne)
  obtain ⟨H,hH,cover⟩ := image_function_evaluation_cover z limη rankA sub
    (fn0_of_function_l kp map.1.1) vX
  apply aBad
  refine ⟨H,hH,?_⟩
  intro i ia S SP iS
  obtain ⟨j,ja,ij⟩ := al.2.2 i ia
  obtain ⟨j',_,jj⟩ := map.1.1.2.2 j (tv a aV j ja)
  have j'a := (map.member_l J z hw src dst jj fix).mp ja
  have ij' := map.ordinal_le_l z hw tv tw src dst jj (oa.mem ja) i ij
  obtain ⟨h,hh,under⟩ := earlier j' j'a
  have ff := fn0_function_l kp hh
  obtain ⟨Z,zW,aZ,xZ⟩ := v_joint_bound_l J rW AW XW
  have hW := v_relation_mem_l J rW lW zW (F := h) (fun p hp => by
    obtain ⟨a,x,pair⟩ := ff.1.1 p hp
    have edge : M.PairMember J a x h := ⟨p,pair,hp⟩
    exact ⟨a,aZ a (ff.input_mem_of_pairMember edge),x,xZ x (ff.output_mem_of_pairMember edge),pair⟩)
  let env (A X P f b : M.Domain) : Env M 5 :=
    ⟨Fin.cases A (Fin.cases X (Fin.cases P (Fin.cases f (fun _ => b)))),fun _ => A⟩
  let φ : Formula 1 6 := hitPrefix_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
  have sat (A X P f b h : M.Domain) :
      Formula.satisfies ((env A X P f b).push h) φ ↔ HitPrefix (M := M) A X P f b h := by
    rw [show φ = hitPrefix_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest from rfl,
      hitPrefix_sat_l z.1]
    rfl
  have ex := map.exists_delta_l z hw tv tw src dst φ (by decide) (hitPrefix_delta ..)
    (env A' X' P' f' j) (env A X P f j') (Fin.cases eA' (Fin.cases eX' (Fin.cases eP' (Fin.cases ef' (fun _ => jj)))))
  obtain ⟨t,tV,tc⟩ := ex.mpr ⟨h,hW,(sat A X P f j' h).mpr ⟨hh,under⟩⟩
  obtain ⟨L,_,te⟩ := map.1.1.2.2 t tV
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have tr := bd φ (hitPrefix_delta ..) (by decide)
    ((env A' X' P' f' j).push t) ((env A X P f j').push L)
    (Fin.cases te (Fin.cases eA' (Fin.cases eX' (Fin.cases eP' (Fin.cases ef' (fun _ => jj))))))
  obtain ⟨lFn,lUnder⟩ := (sat A X P f j' L).mp (tr.mp tc)
  obtain ⟨x,_,y,yS,xy⟩ := lUnder i ij' S SP iS
  obtain ⟨p,pA,py⟩ := cover t L x y te lFn xy
  exact ⟨p,pA,y,yS,py⟩

private set_predicate HitFiber / hitFiber_m (A H y C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ A ∧ rd_entry0_sat_l(x,y,H)⟫

/-- All nonempty fibers of an actual function are pairwise distinct
subsets of its domain. No representative of a fiber is selected. -/
theorem onto_injects_into_power {A S H B : M.Domain}
    (fn : M.IsSetFunctionFromTo J H A S)
    (onto : M.IsSetSurjectiveOnto J H A S)
    (pow : M.IsPowerSetOf B A) :
    M.CardinalLessOrEqual J S B := by
  obtainₛ g,gf,read := ⟪y ∈ S ↦ C ∈ B | HitFiber(A,H,y,C)⟫ using J
  · intro y _
    obtainₛ C,hC := ⟪x ∈ A | rd_entry0_sat_l(x,y,H)⟫
    exact ⟨C,hC⟩
  · intro y _ C D hc hd
    exact z.1.eq_of_same_members C D (fun x => (hc x).trans (hd x).symm)
  · intro y C _ hc
    exact (pow C).mpr (fun x hx => ((hc x).mp hx).1)
  · exact ⟨g,gf,fun y y' C yc y'c => by
      obtain ⟨x,xA,xy⟩ := onto y (gf.input_mem_of_pairMember yc)
      have hy := ((read y C).mp yc).2
      have hy' := ((read y' C).mp y'c).2
      exact fn.1.2 x y y' xy ((hy' x).mp ((hy x).mpr ⟨xA,xy⟩)).2⟩

/-- Almost-supercompact thresholds furnished by the common Scott
construction give actual limit ranks. This also follows directly
from the fixed-ordinal clause of the rank-map definition. -/
theorem asc_threshold_is_limit {ω η : M.Domain}
    (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η) :
    M.IsLimitOrdinal η := by
  refine ⟨oe,⟨ω,wη⟩,?_⟩
  obtain ⟨α,W,rW,lW,ηW,_,_,_⟩ := limit_rank_for_parameters z (A := η) (ρ := η) (lam := η) (ζ := η)
  have eα := ZF.v_ordinal_height_l z rW oe ηW
  intro ξ ξη
  obtain ⟨β,V,c,d,R,T,g,B,be,rV,lV,src,dst,map,fix,_⟩ :=
    asc ξ α W η ξη eα rW lW ηW
  have ξV := map.1.1.input_mem_of_pairMember fix
  exact ⟨β,be,ZF.v_ordinal_height_l z rV (oe.mem ξη) ξV⟩

/-- The uniform bound is fixed *before* the ordinal-indexed family
is given. The actual hitting set injects into the powerset of that
one rank, and for nonempty carrier it is a quotient of the rank. -/
theorem wellordered_collection_bound_of_asc
    {ω η A B b : M.Domain}
    (hw : M.IsOmega ω) (limη : M.IsLimitOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η) (rankA : V_d J η A)
    (bη : M.mem b η) (powA : M.IsPowerSetOf B A) :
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
    obtain ⟨h,hFn,under⟩ := wellordered_hitting_function_of_asc z hw limη wη asc rankA bη hP fP vX positive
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

/-- Goldberg 2.24 from rank Berkeley. The bound contains a genuine
Scott type, a low rank domain and one powerset; it does not depend
on the ranks of the members of the input family. -/
theorem wellordered_collection_of_rankBerkeley {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ η A B ρ a, M.mem b η ∧ M.IsLimitOrdinal η ∧ V_d J η A ∧
      M.IsPowerSetOf B A ∧ ScottType J B ρ a ∧
      ∀ F f, M.IsSetFunctionFromTo J f b F →
        (∀ i S, M.PairMember J i S f → ∃ y, M.mem y S) →
        ∃ S, M.CardinalLessOrEqual J S B ∧
          (∀ i T, M.PairMember J i T f → ∃ y, M.mem y S ∧ M.mem y T) ∧
          ((∀ x, ¬ M.mem x S) ∨ ModelOnto z A S) := by
  obtainₛ P,pair := ⟪{ω,ω}⟫
  obtain ⟨b',ob',bb',up⟩ := ordinal_member_bound z ob P
  have wb' := up ω ((pair ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  obtain ⟨η,b'η,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb ob'
  have wη := oe.transitive b' b'η ω wb'
  have bη := oe.transitive b' b'η b bb'
  have lim := asc_threshold_is_limit z oe wη asc
  obtain ⟨A,rankA⟩ := ZF.v_exists_l J z oe
  obtainₛ B,powA := ⟪𝒫(A)⟫
  obtain ⟨ρ,a,typ,_⟩ := scottType_exists J z B
  exact ⟨η,A,B,ρ,a,bη,lim,rankA,powA,typ,wellordered_collection_bound_of_asc z hw lim wη asc rankA bη powA⟩

#print axioms wellordered_collection_of_rankBerkeley
#print axioms wellordered_collection_bound_of_asc
#print axioms onto_injects_into_power
#print axioms asc_threshold_is_limit
#print axioms wellordered_hitting_function_of_asc
#print axioms hit_function_add_point
#print axioms image_function_evaluation_cover
end Goldberg.Internal
