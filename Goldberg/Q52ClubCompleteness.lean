import Goldberg.AscCover
import Goldberg.MahloEmbedding
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.Tactic.Witness.Let

/-! Goldberg Theorem 3.3: ordinary club completeness without choice.
The proof uses a least failing prefix and one actual almost-supercompact
rank graph, instead of first constructing an entire family of choices.
All ordinal sequences and all club intersections are internal sets. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

include z in
private theorem clubAboveTwo {δ a b : M.Domain}
    (lim : M.IsLimitOrdinal δ) (ha : M.mem a δ) (hb : M.mem b δ) :
    ∃ c, M.mem c δ ∧ M.mem a c ∧ M.mem b c := by
  rcases lim.1.compare_eq_l z.1 ha hb with rfl | ab | ba
  · obtain ⟨c,hc,ac⟩ := lim.2.2 a ha
    exact ⟨c,hc,ac,ac⟩
  · obtain ⟨c,hc,bc⟩ := lim.2.2 b hb
    exact ⟨c,hc,(lim.1.mem hc).transitive b bc a ab,bc⟩
  · obtain ⟨c,hc,ac⟩ := lim.2.2 a ha
    exact ⟨c,hc,ac,(lim.1.mem hc).transitive a ac b ba⟩

private set_predicate OcNext / ocNext_m (a C b) in M :=
  ⟪a ∈ b ∧ b ∈ C⟫

private set_predicate OcStep / ocStep_m (A a b) in M :=
  ⟪a ∈ b ∧ ∀ C ∈ A, ∃ t ∈ C, a ∈ t ∧ t ∈ b⟫

private theorem common_oc_step {δ A a : M.Domain}
    (lim : M.IsLimitOrdinal δ) (small : BoundedIndex J A δ)
    (clubs : ∀ C, M.mem C A → Oc_club_d δ C) (ha : M.mem a δ) :
    ∃ b, M.mem b δ ∧ OcStep A a b := by
  let φ : BinarySchema 1 := {code := closedₛ ocNext_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0,fun _ => a⟩ : Env M 0).push a
  have sat C b : φ.denote ρ C b ↔ OcNext a C b := readₛ ocNext_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ lim.1 (fun C hc => by
    obtain ⟨b,bc,ab⟩ := (clubs C hc).2 a ha
    exact ⟨b,(clubs C hc).1.1 b bc,(sat C b).mpr ⟨ab,bc⟩⟩)
  obtain ⟨g,gf,gr⟩ := fn0_to_interp_l J z ff
  obtain ⟨c,hc,upper⟩ := small g gf
  obtain ⟨b,hb,ab,cb⟩ := clubAboveTwo z lim ha hc
  refine ⟨b,hb,ab,?_⟩
  intro C hC
  obtain ⟨t,_,edge⟩ := gf.2.2 C hC
  obtain ⟨atc,tc⟩ := (sat C t).mp (fr C t ((gr C t).mp edge)).2.2
  exact ⟨t,tc,atc,(lim.1.mem hb).transitive c cb t (upper C t edge)⟩

/-- Exact ordinary-club intersection for any bounded index family,
on any limit ordinal with bounded internal omega sequences. -/
theorem ordinaryClub_intersection_bounded {ω δ A : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ) (count : BoundedIndex J ω δ)
    (small : BoundedIndex J A δ) (clubs : ∀ C, M.mem C A → Oc_club_d δ C) :
    ∃ D, Oc_club_d δ D ∧ ∀ x, M.mem x D ↔ M.mem x δ ∧ ∀ C, M.mem C A → M.mem x C := by
  let kp := ZF.modelsKP z
  have ord := lim.1
  obtainₛ D,hd := ⟪x ∈ δ | ∀ C ∈ A, x ∈ C⟫
  let φ : BinarySchema 1 := {code := closedₛ ocStep_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0,fun _ => A⟩ : Env M 0).push A
  have sat a b : φ.denote ρ a b ↔ OcStep A a b := readₛ ocStep_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ ord
    (fun a ha => (common_oc_step z lim small clubs ha).imp fun b h => ⟨h.1,(sat a b).mpr h.2⟩)
  obtain ⟨G,gf,gr⟩ := fn0_to_interp_l J z ff
  refine ⟨D,⟨⟨fun x hx => ((hd x).mp hx).1,?_⟩,?_⟩,hd⟩
  · intro b hb acc
    refine (hd b).mpr ⟨hb,fun C ca => (clubs C ca).1.2 b hb ?_⟩
    exact ⟨by obtain ⟨v,vb,vd⟩ := acc.1; exact ⟨v,vb,((hd v).mp vd).2 C ca⟩,fun t ht => by
      obtain ⟨v,vb,tv,vd⟩ := acc.2 t ht
      exact ⟨v,vb,tv,((hd v).mp vd).2 C ca⟩⟩
  · intro a ha
    obtain ⟨a₀,ha₀,aa₀⟩ := lim.2.2 a ha
    obtain ⟨f,fn,start,next⟩ := ZFC.iterate_l J z hw gf ha₀
    obtainₛ R,rr := ⟪ranₛ(f)⟫ using J
    obtainₛ b,bu := ⟪⋃R⟫
    obtain ⟨c,hc,upper⟩ := count f fn
    have ro t (tr : M.mem t R) : M.mem t δ :=
      ((rr t).mp tr).elim fun _ ft => fn.output_mem_of_pairMember ft
    have bo := Structure.IsOrdinal.of_union kp bu (fun t tr => ord.mem (ro t tr))
    have bd := ordinal_down_l kp bo ord (fun t ht => by
      obtain ⟨v,vr,tv⟩ := (bu t).mp ht
      obtain ⟨i,iv⟩ := (rr v).mp vr
      exact (ord.mem hc).transitive v (upper i v iv) t tv) hc
    obtain ⟨e,ee,ew⟩ := hw.1.1
    have ab : M.mem a b := (bu a).mpr ⟨a₀,(rr a₀).mpr ⟨e,start e ee⟩,aa₀⟩
    have step i j x y (s : M.SuccessorOf j i) (ix : M.PairMember J i x f)
        (jy : M.PairMember J j y f) : OcStep A x y :=
      (sat x y).mp (fr x y ((gr x y).mp (next i j x y s ix jy))).2.2
    have advance {t} (tr : M.mem t R) : ∃ w, M.mem w R ∧ OcStep A t w := by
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
    refine ⟨b,(hd b).mpr ⟨bd,fun C ca => (clubs C ca).mem_of_limit_subset_l bl bd ?_⟩,ab⟩
    intro t tb
    obtain ⟨v,vr,tv⟩ := (bu t).mp tb
    obtain ⟨w,wr,vs⟩ := advance vr
    obtain ⟨η,ηC,vη,ηw⟩ := vs.2 C ca
    have wb := inside wr
    have ηb := bo.transitive w wb η ηw
    exact ⟨η,ηb,(bo.mem ηb).transitive v vη t tv,ηC⟩

private set_predicate CofIndex / cofIndex_m (s x i) in M :=
  ⟪∃ y, rd_entry0_sat_l(i,y,s) ∧ x ∈ y⟫

/-- Boundedness for values in a limit ordinal follows from boundedness
for values in its cofinality. The least index above any input makes the
comparison function internal and avoids any choice of cofinal maps. -/
theorem boundedIndex_of_cofinality {A κ δ : M.Domain}
    (cf : M.IsCofinality J κ δ) (small : BoundedIndex J A κ) : BoundedIndex J A δ := by
  obtain ⟨s,co⟩ := cf.hasCofinalSequence
  obtain ⟨R,rr,ru⟩ := co.isLimit.2.2
  let ff := co.isSetFunctionFromTo
  have above b (bd : M.mem b δ) : ∃ i, M.mem i κ ∧ ∃ y, Rd_entry_d i y s ∧ M.mem b y := by
    obtain ⟨v,vr,bv⟩ := (ru b).mp bd
    obtain ⟨i,iv⟩ := (rr v).mp vr
    exact ⟨i,ff.input_mem_of_pairMember iv,v,iv,bv⟩
  let φ : BinarySchema 1 := {code := closedₛ cofIndex_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0,fun _ => s⟩ : Env M 0).push s
  have sat b i : φ.denote ρ b i ↔ CofIndex s b i := readₛ cofIndex_sat_l (hE := z.1) ..
  obtain ⟨G,gg,gr⟩ := zf_least_in_ordinal_l z φ ρ cf.1.1
    (fun b bd => (above b bd).imp fun i hi => ⟨hi.1,(sat b i).mpr hi.2⟩)
  obtain ⟨h,hf,hr⟩ := fn0_to_interp_l J z gg
  intro f fg
  obtain ⟨g,gf,read⟩ := ZF.exists_compositionFunction z J fg hf
  obtain ⟨k,kκ,up⟩ := small g gf
  obtain ⟨v,vδ,kv⟩ := ff.2.2 k kκ
  refine ⟨v,vδ,?_⟩
  intro x y xy
  obtain ⟨i,_,yi⟩ := hf.2.2 y (fg.output_mem_of_pairMember xy)
  have less := up x i ((read x i).mpr ⟨fg.input_mem_of_pairMember xy,y,xy,yi⟩)
  obtain ⟨w,iw,yw⟩ := (sat y i).mp (gr y i ((hr y i).mp yi)).2.2
  have wv := co.isIncreasing.2 i (ff.input_mem_of_pairMember iw) k kκ less w v iw kv
  exact (co.isLimitOrdinal.1.mem vδ).transitive w wv y yw

#print axioms ordinaryClub_intersection_bounded

set_predicate ClubPrefix / clubPrefix_m (δ P f b C) in M :=
  ⟪oc_club_sat_l(δ,C) ∧ ∀ i ∈ b, ∀ A ∈ P, rd_entry0_sat_l(i,A,f) →
    ∀ x ∈ C, x ∈ A⟫

theorem clubPrefix_delta {n : Nat} (δ P f b C : Term n) :
    Formula.IsDelta0 (clubPrefix_m δ P f b C) :=
  .conj (oc_club_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.forallMem _ (.mem ..)))))

private set_predicate ClubPrefixBad / clubPrefixBad_m (δ P f b) in M :=
  ⟪¬ ∃ C, ClubPrefix(δ,P,f,b,C)⟫

include z in
/-- The least failed prefix has an actual club for every strictly shorter
prefix. The failure set is separated inside the ZF model. -/
private theorem least_bad_club_prefix {δ P f b : M.Domain}
    (ob : M.IsOrdinal b) (bad : ClubPrefixBad (M := M) δ P f b) :
    ∃ a, (a = b ∨ M.mem a b) ∧ ClubPrefixBad (M := M) δ P f a ∧
      ∀ i, M.mem i a → ∃ C, ClubPrefix (M := M) δ P f i C := by
  let kp := ZF.modelsKP z
  obtainₛ t,ht := ⟪succₛ(b)⟫
  have ot := KP.successor_isOrdinal kp ob ht
  obtainₛ S,hS := ⟪i ∈ t | ClubPrefixBad(δ,P,f,i)⟫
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

#print axioms boundedIndex_of_cofinality


theorem ordinaryClub_pair_bounded {ω δ C D : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ) (count : BoundedIndex J ω δ)
    (cc : Oc_club_d δ C) (dc : Oc_club_d δ D) :
    ∃ E, Oc_club_d δ E ∧ M.MemberSubset E C ∧ M.MemberSubset E D := by
  obtain ⟨A,pair⟩ := KP.exists_pair (ZF.modelsKP z) C D
  have cA := (pair C).mpr (.inl rfl)
  have dA := (pair D).mpr (.inr rfl)
  have sm : BoundedIndex J A δ := by
    intro f fn
    obtain ⟨x,xd,cx⟩ := fn.2.2 C cA
    obtain ⟨y,yd,dy⟩ := fn.2.2 D dA
    obtain ⟨b,bd,xb,yb⟩ := clubAboveTwo z lim xd yd
    refine ⟨b,bd,fun i t it => ?_⟩
    rcases (pair i).mp (fn.input_mem_of_pairMember it) with e | e
    · subst i
      exact fn.1.2 C t x it cx ▸ xb
    · subst i
      exact fn.1.2 D t y it dy ▸ yb
  obtain ⟨E,he,e⟩ := ordinaryClub_intersection_bounded z hw lim count sm (fun K hk =>
    ((pair K).mp hk).elim (fun eq => eq.symm ▸ cc) (fun eq => eq.symm ▸ dc))
  exact ⟨E,he,fun x hx => ((e x).mp hx).2 C cA,fun x hx => ((e x).mp hx).2 D dA⟩

/-- An actual family graph of club-containing subsets has a common
ordinary club for every index ordinal below the ASC threshold. -/
theorem ordinaryClub_etaComplete_of_asc
    {ω η δ κ P b f : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η) (cf : M.IsCofinality J κ δ)
    (ηκ : M.MemberSubset η κ) (pow : M.IsPowerSetOf P δ)
    (bη : M.mem b η) (fn : M.IsSetFunctionFromTo J f b P)
    (positive : ∀ i A, M.PairMember J i A f →
      ∃ C, Oc_club_d δ C ∧ M.MemberSubset C A) :
    ∃ C, Oc_club_d δ C ∧ ∀ i A, M.PairMember J i A f → M.MemberSubset C A := by
  let kp := ZF.modelsKP z
  have reg := cf.isRegularCardinal z J
  obtain ⟨s,co⟩ := cf.hasCofinalSequence
  have lim := co.isLimitOrdinal
  have wκ := ηκ ω wη
  have smallω : BoundedIndex J ω δ := boundedIndex_of_cofinality z cf (fun g gf => by
    obtainₛ D,rd := ⟪ranₛ(g)⟫ using J
    obtain ⟨c,hc,upper⟩ := (reg.range_bounded_of_domain_mem z J wκ gf rd).exists_bound
    obtain ⟨d,hd,cd⟩ := reg.isLimitOrdinal.2.2 c hc
    exact ⟨d,hd,fun i y iy => (upper y ((rd y).mpr ⟨i,iy⟩)).elim
      (fun eq => eq.symm ▸ cd) (fun yc => (reg.1.1.mem hd).transitive c cd y yc)⟩)
  have nonemptyδ := lim.2.1
  apply Classical.byContradiction
  intro bad
  have no : ClubPrefixBad (M := M) δ P f b := by
    intro h
    obtain ⟨C,cc,under⟩ := h
    exact bad ⟨C,cc,fun i A ia => under i (fn.input_mem_of_pairMember ia) A (fn.output_mem_of_pairMember ia) ia⟩
  obtain ⟨a,ab,aBad,earlier⟩ := least_bad_club_prefix z (oe.mem bη) no
  have aη : M.mem a η := ab.elim (fun e => e.symm ▸ bη) (fun h => oe.transitive b bη a h)
  have oa := oe.mem aη
  have asub : M.MemberSubset a b := ab.elim (fun e => e ▸ fun _ h => h)
    (fun h => (oe.mem bη).transitive a h)
  have al : M.IsLimitOrdinal a := by
    refine ⟨oa,?_,?_⟩
    · apply Classical.byContradiction
      intro no
      exact aBad ⟨δ,⟨⟨fun _ h => h,fun _ h _ => h⟩,lim.2.2⟩,
        fun i ia => (no ⟨i,ia⟩).elim⟩
    · intro i ia
      apply Classical.byContradiction
      intro no
      obtain ⟨K,kc,ku⟩ := earlier i ia
      obtain ⟨A,AP,iA⟩ := fn.2.2 i (asub i ia)
      obtain ⟨L,lc,lu⟩ := positive i A iA
      obtain ⟨D,dc,dk,dl⟩ := ordinaryClub_pair_bounded z hw lim smallω kc lc
      apply aBad
      refine ⟨D,dc,fun j ja X XP jX x hx => ?_⟩
      rcases oa.compare_eq_l z.1 ja ia with eq | ji | ij
      · subst j
        have e := fn.1.2 i X A jX iA
        exact e.symm ▸ lu x (dl x hx)
      · exact ku j ji X XP jX x (dk x hx)
      · exact (no ⟨j,ja,ij⟩).elim
  obtain ⟨p₀,pδP⟩ := (kp_pair_l kp).total δ P
  obtain ⟨p,pf⟩ := (kp_pair_l kp).total p₀ f
  obtain ⟨α,W,rw,lw,pW,eW,_,_⟩ := limit_rank_for_parameters z (A := p) (ρ := η) (lam := η) (ζ := η)
  have eα := ZF.v_ordinal_height_l z rw oe eW
  obtain ⟨ν,V,c,d,R,T,g,p',ne,rv,lv,src,dst,map,fix,ep⟩ :=
    asc a α W p aη eα rw lw pW
  have tv := v_transitive_l J rv
  have tw := v_transitive_l J rw
  obtain ⟨u,f',_,_,_,eu,ef⟩ := map.kpair_preimage_l z hw tv tw src dst ep pf
  obtain ⟨δ',P',_,_,_,ed,eP⟩ := map.kpair_preimage_l z hw tv tw src dst eu pδP
  have δW := map.1.1.output_mem_of_pairMember ed
  have aV := map.1.1.input_mem_of_pairMember fix
  obtainₛ B,hB := ⟪C ∈ P | oc_club_sat_l(δ,C) ∧ ∃ t ∈ V, rd_entry0_sat_l(t,C,g)⟫
  have idx := boundedIndex_of_almostSupercompactLimit z Classical.em hw oe asc ne rv ηκ reg
  obtain ⟨default,dd⟩ := nonemptyδ
  have sm := boundedIndex_of_graph_image z Classical.em dd (boundedIndex_of_cofinality z cf idx)
    (fn0_of_function_l kp map.1.1) (A := B) (fun C cb => ((hB C).mp cb).2.2)
  obtain ⟨C,cc,read⟩ := ordinaryClub_intersection_bounded z hw lim smallω sm
    (fun K kb => ((hB K).mp kb).2.1)
  have lift {i : M.Domain} (ia : M.mem i a) (ex : ∃ j, M.mem i j ∧ M.mem j a) :
      ∃ K, M.mem K B ∧ ∀ A, M.mem A P → M.PairMember J i A f → M.MemberSubset K A := by
    obtain ⟨j,ij,ja⟩ := ex
    obtain ⟨j',_,jj⟩ := map.1.1.2.2 j (tv a aV j ja)
    have j'a := (map.member_l J z hw src dst jj fix).mp ja
    have ij' := map.ordinal_le_l z hw tv tw src dst jj (oa.mem ja) i ij
    obtain ⟨K,kclub,under⟩ := earlier j' j'a
    have KW := v_subset_mem_l J rw δW kclub.1.1
    let env (δ P f b : M.Domain) : Env M 4 :=
      ⟨Fin.cases δ (Fin.cases P (Fin.cases f (fun _ => b))),fun _ => δ⟩
    let φ : Formula 1 5 := clubPrefix_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    have sat (δ P f b C : M.Domain) :
      Formula.satisfies ((env δ P f b).push C) φ ↔ ClubPrefix (M := M) δ P f b C := by
        rw [show φ = clubPrefix_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest from rfl,
          clubPrefix_sat_l z.1]
        exact Iff.rfl
    have ex := map.exists_delta_l z hw tv tw src dst φ (by decide) (clubPrefix_delta ..)
      (env δ' P' f' j) (env δ P f j') (Fin.cases ed (Fin.cases eP (Fin.cases ef (fun _ => jj))))
    obtain ⟨t,tV,tc⟩ := ex.mpr ⟨K,KW,(sat δ P f j' K).mpr ⟨kclub,under⟩⟩
    obtain ⟨L,_,te⟩ := map.1.1.2.2 t tV
    have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
    have tr := bd φ (clubPrefix_delta ..) (by decide)
      ((env δ' P' f' j).push t) ((env δ P f j').push L)
      (Fin.cases te (Fin.cases ed (Fin.cases eP (Fin.cases ef (fun _ => jj)))))
    obtain ⟨lc,lu⟩ := (sat δ P f j' L).mp (tr.mp tc)
    exact ⟨L,(hB L).mpr ⟨(pow L).mpr lc.1.1,lc,t,tV,te⟩,fun A AP iA => lu i ij' A AP iA⟩
  apply aBad
  refine ⟨C,cc,?_⟩
  intro i ia A AP iA
  obtain ⟨K,kB,ku⟩ := lift ia ((al.2.2 i ia).imp fun j h => ⟨h.2,h.1⟩)
  exact fun x hx => ku A AP iA x (((read x).mp hx).2 K kB)

#print axioms ordinaryClub_etaComplete_of_asc
end Goldberg.Internal
