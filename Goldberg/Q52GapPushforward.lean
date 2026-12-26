import Goldberg.Q52MinimalTraceExtension

/-! The remaining small-cofinality obstruction on a single actual
Ketonen-minimal trace-preserving ultrafilter. Its preceding regular
supremum is unbounded, but every actual regressive move below that
supremum is bounded. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52SmallGapValue / q52SmallGapValue_m[𝒞] (ε a s) in M using I :=
  ⟪∃ r q, isCof(r,a) ∧ ε ∈ r ∧ Q52RegularSup(r,s) ∧ ε ∈ s ∧
    s ∈ r ∧ isCof(q,s) ∧ (q = ε ∨ q ∈ ε)⟫
private set_predicate GapMapValue / gapMapValue_m[𝒞] (ε A d a s) in M using I :=
  ⟪(a ∈ A ∧ Q52SmallGapValue(ε,a,s)) ∨ (a ∉ A ∧ s = d)⟫
private set_predicate GapLeastRegular / gapLeastRegular_m[𝒞] (f g a θ) in M using I :=
  ⟪∃ s v r, rd_entry0_sat_l(a,s,f) ∧ rd_entry0_sat_l(a,v,g) ∧
    isCof(r,a) ∧ θ ∈ r ∧ v ∈ θ ∧ Formula.satisfies_isRegularCardinal_iff(θ) ∧
    ∀ u ∈ θ, v ∈ u → ¬ Formula.satisfies_isRegularCardinal_iff(u)⟫
end

/-- A single actual minimal ultrafilter extending F concentrates on
the remaining small-cofinality singular regular-supremum branch.
This strengthens mere positivity of the bad branch. -/
theorem minimal_trace_small_gap_concentration
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F U K, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F →
        KetWfFilter (M := M) δ U → Maximal_d (ℳ := M) δ U →
        M.MemberSubset F U →
        (∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V) →
        (∀ V, KetWfFilter (M := M) δ V → Maximal_d (ℳ := M) δ V →
          M.MemberSubset F V → ¬ KetLt (M := M) K V U) →
        ∃ A f, M.mem A U ∧ M.IsSetFunctionFromTo J f δ δ ∧
          (∀ a s, M.mem a A → M.PairMember J a s f → Q52SmallGapValue J ε a s) ∧
          UnboundedMod δ U f ∧
          ∀ B g, M.mem B U → M.IsSetFunctionFromTo J g δ δ →
            (∀ a s v, M.mem a B → M.PairMember J a s f →
              M.PairMember J a v g → M.mem v s) →
            ¬ UnboundedMod δ U g := by
  obtain ⟨e1,o1,l1,lower⟩ := minimal_trace_no_unbounded_lower_regular_map z hw rb
  obtain ⟨e2,o2,l2,tail⟩ := minimal_trace_no_unbounded_high_local_sup_map z hw rb
  obtainₛ P,pP := ⟪{e1,e2}⟫
  obtain ⟨ε,oe,e1ε,up⟩ := ordinal_member_bound z o1 P
  have e2ε := up e2 ((pP e2).mpr (.inr rfl)) o2
  have le := oe.transitive e1 e1ε lam l1
  have we := oe.transitive lam le ω rb.2.1
  refine ⟨ε,oe,le,fun δ F U K reg εδ read uwf ul ext allK min => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε εδ ω we
  have e1δ := od.transitive ε εδ e1 e1ε
  have e2δ := od.transitive ε εδ e2 e2ε
  have proper : Proper_d F := fun B BF => uwf.2.1 B (ext B BF)
  obtain ⟨θ,θδ,eθ,rt⟩ := proper_trace_regulars_unbounded z wd reg proper read ε εδ
  obtain ⟨clubs,tails⟩ := trace_filter_contains z wd reg read
  obtain ⟨T,tf,tr⟩ := tails θ θδ
  have tU := ext T tf
  obtainₛ H,hH := ⟪a ∈ T | ∃ s, Q52HighLocalSup(e2,a,s)⟫ using J
  have noH : ¬ M.mem H U := by
    intro hU
    obtainₛ g,gf,gr := ⟪a ∈ H ↦ s ∈ δ | Q52HighLocalSup(e2,a,s)⟫ using J
    case unique =>
      intro a _ s t hs ht
      obtain ⟨r,q,cf,_,sr,_,_⟩ := hs
      obtain ⟨r',q',cf',_,sr',_,_⟩ := ht
      obtain rfl := cf.eq cf'
      exact z.1.eq_of_same_members s t (fun x => (sr x).trans (sr' x).symm)
    case bound =>
      intro a s ah hs
      obtain ⟨r,q,cf,_,sr,cs,_⟩ := hs
      have ad := uwf.1.1 H hU a ah
      obtain ⟨g,hg⟩ := cf.hasCofinalSequence
      have rd := (cf.minimal (hg.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
        (fun e => e.symm ▸ ad) (fun ra => od.transitive a ad r ra)
      have sub : M.MemberSubset s r := fun x xs => by
        obtain ⟨t,tr,_,xt⟩ := (sr x).mp xs
        exact (od.mem rd).transitive t tr x xt
      obtain ⟨g',hg'⟩ := cs.hasCofinalSequence
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) hg'.isLimitOrdinal.1 (od.mem rd) with eq | lt | gt
      · exact eq.symm ▸ rd
      · exact od.transitive r rd s lt
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) r (sub r gt)).elim
    refine tail δ F U K H g reg e2δ read uwf ul ext allK min hU gf (fun a s as => ?_) (fun b bd => ?_)
    · obtain ⟨r,q,cf,er,sr,cs,eq⟩ := ((gr a s).mp as).2
      exact ⟨r,q,cf,er,cs,eq,fun b bs => by
        obtain ⟨t,tr,rt,bt⟩ := (sr b).mp bs
        exact ⟨t,rt,bt,tr⟩⟩
    · obtain ⟨t,td,bt,rT⟩ := proper_trace_regulars_unbounded z wd reg proper read b bd
      obtain ⟨S,SF,rs⟩ := tails t td
      obtain ⟨B,BU,bh,bs⟩ := uwf.1.2.2.2 H S hU (ext S SF)
      refine ⟨B,BU,bh,fun a s ab as => ?_⟩
      obtain ⟨r,q,cf,_,sr,_,_⟩ := ((gr a s).mp as).2
      obtain ⟨r',tr',cf'⟩ := ((rs a).mp (bs a ab)).2
      obtain rfl := cf.eq cf'
      exact (sr b).mpr ⟨t,tr',rT,bt⟩
  obtainₛ P,p := ⟪𝒫(δ)⟫
  obtainₛ E,eE := ⟪a ∈ δ | a ∉ H⟫
  have hsub : M.MemberSubset H δ := fun a ha => uwf.1.1 T tU a ((hH a).mp ha).1
  have eU := (maximal_decides_d (ZF.modelsKP z) p ul hsub eE).resolve_left noH
  obtain ⟨A,AU,aT,aE⟩ := uwf.1.2.2.2 T E tU eU
  have val a (aA : M.mem a A) : ∃ s, M.mem s δ ∧ Q52SmallGapValue J ε a s := by
    obtain ⟨ad,r,θr,cf⟩ := (tr a).mp (aT a aA)
    have er := cf.1.1.transitive θ θr ε eθ
    obtain ⟨s,os,sr,readS⟩ := regular_sup_exists z cf.1.1
    have es := (readS ε).mpr ⟨θ,θr,rt,eθ⟩
    have ls := regular_sup_limit z os readS ⟨ε,es⟩
    obtain ⟨q,cs⟩ := ZF.cofinality_exists_l J z ls
    have qe : ¬ M.mem e2 q := fun gt => ((eE a).mp (aE a aA)).2
      ((hH a).mpr ⟨aT a aA,s,r,q,cf,cf.1.1.transitive ε er e2 e2ε,readS,cs,gt⟩)
    have qε : q = ε ∨ M.mem q ε := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cs.1.1 oe with eq | lt | gt
      · exact .inl eq
      · exact .inr lt
      · exact (qe (cs.1.1.transitive ε gt e2 e2ε)).elim
    have ns : ¬ M.IsRegularCardinal J s := fun rs => by
      have eq := cs.eq rs
      exact qε.elim (fun e => KP.mem_irrefl_d (ZF.modelsKP z) ε ((eq.symm.trans e) ▸ es))
        (fun lt => KP.mem_irrefl_d (ZF.modelsKP z) ε (oe.transitive s (eq ▸ lt) ε es))
    have sR : M.mem s r := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) os cf.1.1 with eq | lt | gt
      · exact (ns (eq.symm ▸ cf.isRegularCardinal z J)).elim
      · exact lt
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) r (sr r gt)).elim
    obtain ⟨g,hg⟩ := cf.hasCofinalSequence
    have rd := (cf.minimal (hg.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
      (fun e => e.symm ▸ ad) (fun ra => od.transitive a ad r ra)
    exact ⟨s,od.transitive r rd s sR,r,q,cf,er,readS,es,sR,cs,qε.elim (fun e => .inl (e ▸ fun _ => Iff.rfl)) Or.inr⟩
  obtainₛ (point) f,ff,fr := ⟪a ∈ δ ↦ s ∈ δ | GapMapValue(ε,A,ω,a,s)⟫ using J
  case value =>
    intro a ad
    by_cases aa : M.mem a A
    · obtain ⟨s,sd,sv⟩ := val a aa
      refine ⟨s,sd,.inl ⟨aa,sv⟩,fun t tv => ?_⟩
      rcases tv with ⟨_,tv⟩ | ⟨no,_⟩
      · obtain ⟨r,q,cf,_,sr,_,_,_,_⟩ := sv
        obtain ⟨r',q',cf',_,sr',_,_,_,_⟩ := tv
        obtain rfl := cf.eq cf'
        exact z.1.eq_of_same_members s t (fun x => (sr x).trans (sr' x).symm)
      · exact (no aa).elim
    · exact ⟨ω,wd,.inr ⟨aa,fun _ => Iff.rfl⟩,fun t tv =>
        tv.elim (fun tv => (aa tv.1).elim)
          (fun tv => z.1.eq_of_same_members ω t (fun x => (tv.2 x).symm))⟩
  have gap a s (aa : M.mem a A) (as' : M.PairMember J a s f) : Q52SmallGapValue J ε a s :=
    (((fr a s).mp as').2).elim And.right (fun no => (no.1 aa).elim)
  have un : UnboundedMod δ U f := by
    intro b bd
    obtain ⟨t,td,bt,rT⟩ := proper_trace_regulars_unbounded z wd reg proper read b bd
    obtain ⟨S,SF,rs⟩ := tails t td
    obtain ⟨B,BU,ba,bs⟩ := uwf.1.2.2.2 A S AU (ext S SF)
    refine ⟨B,BU,fun a ab => ?_⟩
    obtain ⟨s,_,as'⟩ := ff.2.2 a (uwf.1.1 B BU a ab)
    obtain ⟨r,q,cf,_,sr,_,_,_,_⟩ := gap a s (ba a ab) as'
    obtain ⟨r',tr',cf'⟩ := ((rs a).mp (bs a ab)).2
    obtain rfl := cf.eq cf'
    exact ⟨s,as',(sr b).mpr ⟨t,tr',rT,bt⟩⟩
  refine ⟨A,f,AU,ff,gap,un,?_⟩
  intro B g BU gf down gu
  obtain ⟨D,DU,dA,dB⟩ := uwf.1.2.2.2 A B AU BU
  obtainₛ (point) k,kf,kr := ⟪a ∈ D ↦ θ ∈ δ | GapLeastRegular(f,g,a,θ)⟫ using J
  case value =>
    intro a ad
    have adδ := uwf.1.1 D DU a ad
    obtain ⟨s,_,as'⟩ := ff.2.2 a adδ
    obtain ⟨v,_,av⟩ := gf.2.2 a adδ
    obtain ⟨r,q,cf,_,sr,_,_,_,_⟩ := gap a s (dA a ad) as'
    have vs := down a s v (dB a ad) as' av
    obtain ⟨u,ur,rt,vu⟩ := (sr v).mp vs
    obtainₛ P,readP := ⟪θ ∈ r | v ∈ θ ∧ Formula.satisfies_isRegularCardinal_iff(θ)⟫ using J
    obtain ⟨θ,θP,least⟩ := cf.1.1.least_eq_l z.1 (fun t tp => ((readP t).mp tp).1)
      ⟨u,(readP u).mpr ⟨ur,vu,rt⟩⟩
    obtain ⟨θr,vθ,rθ⟩ := (readP θ).mp θP
    obtain ⟨c,cc⟩ := cf.hasCofinalSequence
    have rd := (cf.minimal (cc.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
      (fun e => e.symm ▸ adδ) (fun ra => od.transitive a adδ r ra)
    have ml : ∀ t, M.mem t θ → M.mem v t → ¬ M.IsRegularCardinal J t := by
      intro t tθ vt rt
      rcases least t ((readP t).mpr ⟨cf.1.1.transitive θ θr t tθ,vt,rt⟩) with eq | lt
      · exact KP.mem_irrefl_d (ZF.modelsKP z) t (eq ▸ tθ)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) t ((cf.1.1.mem (cf.1.1.transitive θ θr t tθ)).transitive θ lt t tθ)
    refine ⟨θ,od.transitive r rd θ θr,⟨s,v,r,as',av,cf,θr,vθ,rθ,ml⟩,?_⟩
    intro t tv
    obtain ⟨s',v',r',as'',av',cf',tr,v't,rt',ml'⟩ := tv
    obtain rfl := ff.1.2 a s s' as' as''
    obtain rfl := gf.1.2 a v v' av av'
    obtain rfl := cf.eq cf'
    rcases cf.1.1.compare_eq_l z.1 θr tr with eq | lt | gt
    · exact eq
    · exact (ml' θ lt vθ rθ).elim
    · exact (ml t gt v't rt').elim
  refine lower δ F U K D k reg e1δ read uwf ul ext allK min DU kf
    (fun a θ aθ => ?_) (fun b bd => ?_)
  · obtain ⟨s,v,r,as',av,cf,θr,vθ,rθ,ml⟩ := ((kr a θ).mp aθ).2
    obtain ⟨r',q,cf',er,_,_,_,_,_⟩ := gap a s (dA a (kf.input_mem_of_pairMember aθ)) as'
    obtain rfl := cf.eq cf'
    exact ⟨rθ,r,cf,cf.1.1.transitive ε er e1 e1ε,θr⟩
  · obtain ⟨T,TU,all⟩ := gu b bd
    obtain ⟨P,PU,pD,pT⟩ := uwf.1.2.2.2 D T DU TU
    refine ⟨P,PU,pD,fun a θ ap aθ => ?_⟩
    obtain ⟨s,v,r,as',av,cf,θr,vθ,rθ,ml⟩ := ((kr a θ).mp aθ).2
    obtain ⟨v',av',bv⟩ := all a (pT a ap)
    obtain rfl := gf.1.2 a v v' av av'
    exact rθ.1.1.transitive v vθ b bv


section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate GapSupSupport / gapSupSupport_m[𝒞] (δ ε S) in M using I :=
  ⟪∀ s, s ∈ S ↔ s ∈ δ ∧ ∃ a, Q52SmallGapValue(ε,a,s)⟫
private set_predicate GapClubCut / gapClubCut_m (C a b) in M :=
  ⟪∀ x, x ∈ b ↔ ∃ c ∈ C, c ∈ a ∧ x ∈ c⟫
private set_predicate GapClubCutDefault / gapClubCutDefault_m (C A d a b) in M :=
  ⟪(a ∈ A ∧ GapClubCut(C,a,b)) ∨ (a ∉ A ∧ b = d)⟫
end

/-- The singular-supremum pushforward remains fully well-founded and
uniform and is weakly normal, but it lies on bounded cofinalities.
It is emphatically not claimed to preserve the cofinality tails. -/
theorem gap_pushforward_weakly_normal {δ ε ω U A f : M.Domain}
    (_hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (uwf : KetWfFilter (M := M) δ U) (ul : Maximal_d (ℳ := M) δ U)
    (AU : M.mem A U) (ff : M.IsSetFunctionFromTo J f δ δ)
    (gap : ∀ a s, M.mem a A → M.PairMember J a s f → Q52SmallGapValue J ε a s)
    (un : UnboundedMod δ U f)
    (noreg : ∀ B g, M.mem B U → M.IsSetFunctionFromTo J g δ δ →
      (∀ a s v, M.mem a B → M.PairMember J a s f →
        M.PairMember J a v g → M.mem v s) → ¬ UnboundedMod δ U g) :
    ∃ V S, Fi_push_d J δ f U V ∧ KetWfFilter (M := M) δ V ∧
      Maximal_d (ℳ := M) δ V ∧ M.mem S V ∧ GapSupSupport J δ ε S ∧
      (∀ b, M.mem b δ → ∃ T, M.mem T V ∧ ∀ s, M.mem s T → M.mem b s) ∧
      (∀ B g, M.mem B V → M.IsSetFunctionFromTo J g δ δ →
        (∀ s v, M.mem s B → M.PairMember J s v g → M.mem v s) →
        ¬ UnboundedMod δ V g) ∧
      (∀ C, Oc_club_d δ C → M.mem C V) := by
  let kp := ZF.modelsKP z
  have od := reg.1.1
  obtain ⟨V,push,vu⟩ := fi_push_ultra_l J z ff ul
  have vw : KetWfFilter (M := M) δ V := ⟨vu.1,vu.2.1,fun ξ oξ =>
    (ketReducedWf_iff z).mpr (push_reduced_wellfounded z ff push ((ketReducedWf_iff z).mp (uwf.2.2 ξ oξ)))⟩
  obtainₛ S,readS := ⟪s ∈ δ | ∃ a, Q52SmallGapValue(ε,a,s)⟫ using J
  obtain ⟨B,pre⟩ := fe_pull_exists_l J z ff S
  have BU : M.mem B U := uwf.1.2.2.1 A B AU (fun a aa => by
    obtain ⟨s,sd,as'⟩ := ff.2.2 a (uwf.1.1 A AU a aa)
    exact (pre a).mpr ⟨s,(readS s).mpr ⟨sd,a,gap a s aa as'⟩,as'⟩)
    (fun a ab => ((pre a).mp ab).elim fun s hs => ff.input_mem_of_pairMember hs.2)
  have SV := (push S).mpr ⟨fun s ss => ((readS s).mp ss).1,B,BU,pre⟩
  have uniform b (bd : M.mem b δ) : ∃ T, M.mem T V ∧ ∀ s, M.mem s T → M.mem b s := by
    obtainₛ T,readT := ⟪s ∈ δ | b ∈ s⟫
    obtain ⟨B,pre⟩ := fe_pull_exists_l J z ff T
    obtain ⟨D,DU,all⟩ := un b bd
    have bu := uwf.1.2.2.1 D B DU (fun a aa => by
      obtain ⟨s,as',bs⟩ := all a aa
      exact (pre a).mpr ⟨s,(readT s).mpr ⟨ff.output_mem_of_pairMember as',bs⟩,as'⟩)
      (fun a ab => ((pre a).mp ab).elim fun s hs => ff.input_mem_of_pairMember hs.2)
    exact ⟨T,(push T).mpr ⟨fun s st => ((readT s).mp st).1,B,bu,pre⟩,fun s st => ((readT s).mp st).2⟩
  have weak B g (BV : M.mem B V) (gf : M.IsSetFunctionFromTo J g δ δ)
      (down : ∀ s v, M.mem s B → M.PairMember J s v g → M.mem v s) :
      ¬ UnboundedMod δ V g := by
    intro gu
    obtain ⟨h,hf,hr⟩ := ZF.exists_compositionFunction z J ff gf
    obtain ⟨_,D,DU,pre⟩ := (push B).mp BV
    refine (noreg D h DU hf ?_) ?_
    · intro a s v ad as' av
      obtain ⟨s',bs,as''⟩ := (pre a).mp ad
      obtain rfl := ff.1.2 a s s' as' as''
      obtain ⟨_,t,at',tv⟩ := (hr a v).mp av
      obtain rfl := ff.1.2 a s t as' at'
      exact down s v bs tv
    · intro b bd
      obtain ⟨E,EV,all⟩ := gu b bd
      obtain ⟨_,D,DU,pre⟩ := (push E).mp EV
      refine ⟨D,DU,fun a ad => ?_⟩
      obtain ⟨s,se,as'⟩ := (pre a).mp ad
      obtain ⟨v,sv,bv⟩ := all s se
      exact ⟨v,(hr a v).mpr ⟨ff.input_mem_of_pairMember as',s,as',sv⟩,bv⟩
  refine ⟨V,S,push,vw,vu,SV,readS,uniform,weak,?_⟩
  intro C cc
  apply Classical.byContradiction
  intro no
  obtainₛ P,p := ⟪𝒫(δ)⟫
  obtainₛ D,readD := ⟪a ∈ δ | a ∉ C⟫
  have DV := (maximal_decides_d kp p vu cc.1.1 readD).resolve_left no
  obtain ⟨A,AV,aS,aD⟩ := vu.1.2.2.2 S D SV DV
  have lim a (aa : M.mem a A) : M.IsLimitOrdinal a := by
    obtain ⟨_,x,r,q,cf,er,sr,es,sr',cs,qs⟩ := (readS a).mp (aS a aa)
    obtain ⟨g,hg⟩ := cs.hasCofinalSequence
    exact hg.isLimitOrdinal
  have cut a (aa : M.mem a A) : ∃ b, M.mem b a ∧ GapClubCut (M := M) C a b := by
    obtainₛ T,readT := ⟪t ∈ C | t ∈ a⟫
    obtainₛ b,readB := ⟪⋃T⟫
    have la := lim a aa
    have ob := Structure.IsOrdinal.of_union kp readB (fun t tt => la.1.mem ((readT t).mp tt).2)
    have ba : M.MemberSubset b a := fun x xb => by
      obtain ⟨t,tT,xt⟩ := (readB x).mp xb
      exact la.1.transitive t ((readT t).mp tT).2 x xt
    have br : GapClubCut (M := M) C a b := fun x => (readB x).trans ⟨
      fun ⟨t,tT,xt⟩ => ⟨t,((readT t).mp tT).1,((readT t).mp tT).2,xt⟩,
      fun ⟨t,tc,ta,xt⟩ => ⟨t,(readT t).mpr ⟨tc,ta⟩,xt⟩⟩
    rcases KP.ordinal_trichotomy_l kp ob la.1 with eq | lt | gt
    · exact (((readD a).mp (aD a aa)).2 (cc.mem_of_limit_subset_l la
        (vu.1.1 A AV a aa) (fun x xa => by
          obtain ⟨t,tc,ta,xt⟩ := (br x).mp (eq.symm ▸ xa)
          exact ⟨t,ta,xt,tc⟩))).elim
    · exact ⟨b,lt,br⟩
    · exact (KP.mem_irrefl_d kp a (ba a gt)).elim
  obtainₛ (point) g,gf,gr := ⟪a ∈ δ ↦ b ∈ δ | GapClubCutDefault(C,A,ω,a,b)⟫ using J
  case value =>
    intro a ad
    by_cases aa : M.mem a A
    · obtain ⟨b,ba,br⟩ := cut a aa
      refine ⟨b,od.transitive a ad b ba,.inl ⟨aa,br⟩,fun t tr => ?_⟩
      rcases tr with ⟨_,tr⟩ | ⟨no,_⟩
      · exact z.1.eq_of_same_members b t (fun x => (br x).trans (tr x).symm)
      · exact (no aa).elim
    · exact ⟨ω,wδ,.inr ⟨aa,fun _ => Iff.rfl⟩,fun t tr => tr.elim
        (fun h => (aa h.1).elim) (fun h => z.1.eq_of_same_members ω t (fun x => (h.2 x).symm))⟩
  have cutg a b (aa : M.mem a A) (ab : M.PairMember J a b g) :
      GapClubCut (M := M) C a b :=
    ((gr a b).mp ab).2.elim And.right (fun h => (h.1 aa).elim)
  refine (weak A g AV gf ?_) ?_
  · intro a b aa ab
    obtain ⟨c,ca,cr⟩ := cut a aa
    obtain rfl := z.1.eq_of_same_members c b (fun x => (cr x).trans ((cutg a b aa ab) x).symm)
    exact ca
  · intro b bd
    obtain ⟨c,cC,bc⟩ := cc.2 b bd
    obtain ⟨T,TV,up⟩ := uniform c (cc.1.1 c cC)
    obtain ⟨B,BV,bA,bT⟩ := vu.1.2.2.2 A T AV TV
    refine ⟨B,BV,fun a ab => ?_⟩
    obtain ⟨d,_,ad⟩ := gf.2.2 a (vu.1.1 B BV a ab)
    exact ⟨d,ad,((cutg a d (bA a ab) ad) b).mpr ⟨c,cC,up a (bT a ab),bc⟩⟩

#print axioms minimal_trace_small_gap_concentration
#print axioms gap_pushforward_weakly_normal
end Goldberg.Internal
