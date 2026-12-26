import Goldberg.Q52WellorderedUltrafilters
import YesMetaZFC.SetTheory.Collapse.RelationRank

/-! Internal rank certificates for Goldberg's well-founded filters.
All nonempty families and comparisons here are model-owned. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate KetReducedWf / ketReducedWf_m (D ξ W) in M :=
  ⟪∀ S, (∀ f ∈ S, fn0_sat_l(D,ξ,f)) → (∃ f ∈ S, ¬ ⊥) →
    ∃ f ∈ S, ∀ g ∈ S, ¬ BelowMod(W,g,f)⟫

include z in
theorem ketReducedWf_iff {D ξ W : M.Domain} :
    KetReducedWf (M := M) D ξ W ↔ ReducedWellFoundedOn z D ξ W := by
  let K := ZF.modelsKP z
  constructor
  · intro h S sf ne
    exact h S (fun f fs => fn0_of_function_l K (sf f fs)) (ne.imp fun _ fs => ⟨fs,id⟩)
  · intro h S sf ne
    exact h S (fun f fs => fn0_function_l K (sf f fs)) (ne.imp fun _ h => h.1)

set_predicate KetWfFilter / ketWfFilter_m (D W) in M :=
  ⟪IsFilter_d(D,W) ∧ Proper_d(W) ∧
    ∀ ξ, Formula.satisfies_isOrdinal_iff(ξ) → KetReducedWf(D,ξ,W)⟫

set_predicate TaggedValue / taggedValue_m (r i f a) in M :=
  ⟪∃ p, kpair0_sat_l(p,i,f) ∧ rd_entry0_sat_l(p,a,r)⟫

/-- A single disjoint union of internal well-founded relations admits one
ordinal-valued rank certificate. This avoids making an external choice
of each row's collapse/rank function. -/
theorem tagged_relation_rank {D P X R : M.Domain}
    (xsub : ∀ p, M.mem p X → ∃ i f, M.mem i D ∧ M.mem f P ∧ KPair_d M p i f)
    (same : ∀ p q, Rd_entry_d p q R → ∃ i f g, KPair_d M p i f ∧ KPair_d M q i g)
    (rowwf : ∀ i S, M.mem i D →
      (∀ f, M.mem f S → ∃ p, KPair_d M p i f ∧ M.mem p X) →
      (∃ f, M.mem f S) → ∃ f, M.mem f S ∧
        ∀ g p q, M.mem g S → KPair_d M p i g → KPair_d M q i f → ¬ Rd_entry_d p q R) :
    ∃ ξ r, M.IsOrdinal ξ ∧ M.IsSetFunctionFromTo J r X ξ ∧ Wr_d J X R r := by
  have wf : Wf_rel_d X R := by
    intro S sub ne
    obtain ⟨p,pS⟩ := ne
    obtain ⟨i,f,iD,fP,pif⟩ := xsub p (sub p pS)
    obtainₛ T,hT := ⟪g ∈ P | ∃ q ∈ S, kpair0_sat_l(q,i,g)⟫
    have rowdom : ∀ g, M.mem g T → ∃ q, KPair_d M q i g ∧ M.mem q X := by
      intro g gT
      obtain ⟨_,q,qS,qig⟩ := (hT g).mp gT
      exact ⟨q,qig,sub q qS⟩
    obtain ⟨g,gT,min⟩ := rowwf i T iD rowdom ⟨f,(hT f).mpr ⟨fP,p,pS,pif⟩⟩
    obtain ⟨_,q,qS,qig⟩ := (hT g).mp gT
    refine ⟨q,qS,fun t tS tr => ?_⟩
    obtain ⟨i',f',g',ti',qi'⟩ := same t q tr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qi' qig
    obtain ⟨j,h,_,hP,tjh⟩ := xsub t (sub t tS)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tjh ti'
    exact min h t q ((hT h).mpr ⟨hP,t,tS,ti'⟩) ti' qig tr
  obtain ⟨ξ,r,oξ,rf,_,wr⟩ := wr_exists_l J z wf
  exact ⟨ξ,r,oξ,rf,wr⟩

include z in
theorem tagged_rank_strict {X R r p q a b : M.Domain}
    (wr : Wr_d J X R r) (pX : M.mem p X) (pq : Rd_entry_d p q R)
    (pa : M.PairMember J p a r) (qb : M.PairMember J q b r) : M.mem a b :=
  ((wr.2.2 q b qb).2 a).mpr ⟨p,a,pX,pq,pa,Or.inl rfl⟩


set_predicate KetLimit / ketLimit_m (X Y W h U) in M :=
  ⟪∀ B, B ∈ U ↔ B ⊆ Y ∧
    ∃ A ∈ W, ∀ i ∈ A, ∃ V, rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫

set_predicate KetRankProfile / ketRankProfile_m (D e r f i a) in M :=
  ⟪(i ∈ D ∧ TaggedValue(r,i,f,a)) ∨ (i ∉ D ∧ a = e)⟫

/-- Goldberg 4.1 (limit part): the ordinal reduced product of a limit
filter is internally well-founded. The one rank function on the
tagged row relations simultaneously ranks every possible function in
the inner reduced product, without a choice of row rank functions. -/
theorem ketonen_limit_wellfounded {X Y W D h U : M.Domain}
    (outer : KetWfFilter (M := M) X W) (DW : M.mem D W)
    (rows : ∀ i, M.mem i D → ∃ V, M.PairMember J i V h ∧ KetWfFilter (M := M) Y V)
    (hfun : M.IsSetFunction J h)
    (lim : KetLimit (M := M) X Y W h U) :
    KetWfFilter (M := M) Y U := by
  let K := ZF.modelsKP z
  refine ⟨⟨fun B BU => ((lim B).mp BU).1,?_,?_,?_⟩,?_,?_⟩
  · exact (lim Y).mpr ⟨fun _ h => h,D,DW,fun i iD => by
      obtain ⟨V,iV,vwf⟩ := rows i iD
      exact ⟨V,iV,vwf.1.2.1⟩⟩
  · intro B C BU BC CY
    obtain ⟨_,A,AW,all⟩ := (lim B).mp BU
    obtain ⟨E,EW,eD,eA⟩ := outer.1.2.2.2 D A DW AW
    refine (lim C).mpr ⟨CY,E,EW,fun i iE => ?_⟩
    obtain ⟨V,iV,vwf⟩ := rows i (eD i iE)
    obtain ⟨T,iT,BT⟩ := all i (eA i iE)
    obtain rfl := hfun.2 i T V iT iV
    exact ⟨T,iT,vwf.1.2.2.1 B C BT BC CY⟩
  · intro B C BU CU
    obtain ⟨_,A,AW,a⟩ := (lim B).mp BU
    obtain ⟨_,E,EW,b⟩ := (lim C).mp CU
    obtain ⟨L,LW,lA,lE⟩ := outer.1.2.2.2 A E AW EW
    obtain ⟨G,GW,gD,gL⟩ := outer.1.2.2.2 D L DW LW
    obtainₛ T,hT := ⟪y ∈ B | y ∈ C⟫
    refine ⟨T,(lim T).mpr ⟨fun y yT => ((lim B).mp BU).1 y ((hT y).mp yT).1,
      G,GW,fun i iG => ?_⟩,
      fun y yT => ((hT y).mp yT).1,fun y yT => ((hT y).mp yT).2⟩
    obtain ⟨V,iV,vwf⟩ := rows i (gD i iG)
    obtain ⟨V',iV',BV'⟩ := a i (lA i (gL i iG))
    obtain ⟨V'',iV'',CV''⟩ := b i (lE i (gL i iG))
    have BV : M.mem B V := (hfun.2 i V' V iV' iV) ▸ BV'
    have CV : M.mem C V := (hfun.2 i V'' V iV'' iV) ▸ CV''
    exact ⟨V,iV,inter_mem_d vwf.1 BV CV hT⟩
  · intro B BU
    obtain ⟨_,A,AW,a⟩ := (lim B).mp BU
    obtain ⟨G,GW,gD,gA⟩ := outer.1.2.2.2 D A DW AW
    obtain ⟨i,iG⟩ := outer.2.1 G GW
    obtain ⟨V,iV,vwf⟩ := rows i (gD i iG)
    obtain ⟨V',iV',BV'⟩ := a i (gA i iG)
    obtain rfl := hfun.2 i V' V iV' iV
    exact vwf.2.1 B BV'
  · intro η oη
    apply (ketReducedWf_iff z).mpr
    intro S sfun ne
    obtainₛ T,hT := ⟪D × S⟫ using J
    obtainₛ R,rr,hR := ⟪a,b ∈ T | ∃ i f g V,
      kpair0_sat_l(a,i,f) ∧ kpair0_sat_l(b,i,g) ∧
      rd_entry0_sat_l(i,V,h) ∧ BelowMod(V,f,g)⟫ using J
    have prod p : M.mem p T ↔ ∃ i f, M.mem i D ∧ M.mem f S ∧ KPair_d M p i f :=
      (hT p).trans ⟨fun ⟨i,iD,f,fS,pair⟩ => ⟨i,f,iD,fS,pair⟩,fun ⟨i,f,iD,fS,pair⟩ => ⟨i,iD,f,fS,pair⟩⟩
    obtain ⟨ξ,r,oξ,rf,wr⟩ := tagged_relation_rank z (D:=D) (P:=S) (X:=T) (R:=R)
      (fun p => (prod p).mp) (fun p q pq => by
        obtain ⟨_,_,i,f,g,V,pif,qig,_,_⟩ := (hR p q).mp pq
        exact ⟨i,f,g,pif,qig⟩) (by
        intro i B iD bsub bne
        obtain ⟨V,iV,vwf⟩ := rows i iD
        have bfun : ∀ f, M.mem f B → M.IsSetFunctionFromTo J f Y η := by
          intro f fB
          obtain ⟨p,pif,pT⟩ := bsub f fB
          obtain ⟨i',f',_,f'S,pif'⟩ := (prod p).mp pT
          have eq := (kpair_injective_l M pif' pif).2
          exact eq ▸ sfun f' f'S
        obtain ⟨f,fB,min⟩ := (ketReducedWf_iff z).mp (vwf.2.2 η oη) B bfun bne
        refine ⟨f,fB,fun g p q gB pig qif pq => ?_⟩
        obtain ⟨_,_,i',g',f',V',pig',qif',iV',lt⟩ := (hR p q).mp pq
        obtain ⟨ei,eg⟩ := kpair_injective_l M pig' pig
        have ef := (kpair_injective_l M qif' qif).2
        have vEq := hfun.2 i V' V (ei ▸ iV') iV
        exact min g gB (vEq ▸ eg ▸ ef ▸ lt))
    obtainₛ e,he := ⟪∅[M]⟫
    obtainₛ ν,hν := ⟪succₛ(ξ)⟫
    have on := KP.successor_isOrdinal K oξ hν
    have ξν := (hν ξ).mpr (.inr fun _ => Iff.rfl)
    have eν : M.mem e ν := by
      obtain ⟨a,aν,min⟩ := on.least_eq_l z.1 (fun _ h => h) ⟨ξ,ξν⟩
      have ae : a = e := z.1.eq_of_same_members a e (fun b => by
        constructor
        · intro ba
          have bν := on.transitive a aν b ba
          rcases min b bν with eq | ab
          · exact (KP.mem_irrefl_d K a (eq ▸ ba)).elim
          · exact (KP.mem_irrefl_d K a ((on.mem aν).transitive b ba a ab)).elim
        · intro be
          exact (he b be).elim)
      exact ae ▸ aν
    have ranks (i f : M.Domain) (iD : M.mem i D) (fS : M.mem f S) :
        ∃ a, M.mem a ξ ∧ TaggedValue (M := M) r i f a := by
      obtain ⟨p,pif⟩ := (J).total i f
      have pT := (prod p).mpr ⟨i,f,iD,fS,pif⟩
      obtain ⟨a,aξ,pa⟩ := rf.2.2 p pT
      exact ⟨a,aξ,p,pif,pa⟩
    have ranksUnique (i f a b : M.Domain) (ha : TaggedValue (M := M) r i f a)
        (hb : TaggedValue (M := M) r i f b) : a = b := by
      obtain ⟨p,pif,pa⟩ := ha
      obtain ⟨q,qif,qb⟩ := hb
      obtain rfl := kpair_unique_l M z.1 pif qif
      exact rf.1.2 p a b pa qb
    have profiles (f : M.Domain) (fS : M.mem f S) :
        ∃ g, M.IsSetFunctionFromTo J g X ν ∧
          ∀ i a, M.PairMember J i a g → KetRankProfile (M := M) D e r f i a := by
      obtainₛ g,gf,hg := ⟪i ∈ X ↦ a ∈ ν | KetRankProfile(D,e,r,f,i,a)⟫ using J
      case total =>
        intro i iX
        by_cases iD : M.mem i D
        · obtain ⟨a,aξ,ha⟩ := ranks i f iD fS
          exact ⟨a,Or.inl ⟨iD,ha⟩⟩
        · exact ⟨e,Or.inr ⟨iD,fun _ => Iff.rfl⟩⟩
      case unique =>
        intro i _ a b ha hb
        rcases ha with ⟨iD,ha⟩ | ⟨ni,ha⟩
        · rcases hb with ⟨_,hb⟩ | ⟨ni,_⟩
          · exact ranksUnique i f a b ha hb
          · exact (ni iD).elim
        · rcases hb with ⟨iD,_⟩ | ⟨_,hb⟩
          · exact (ni iD).elim
          · exact (z.1.eq_of_same_members a e ha).trans (z.1.eq_of_same_members b e hb).symm
      case bound =>
        intro i a _ ha
        rcases ha with ⟨iD,pa⟩ | ⟨_,eq⟩
        · obtain ⟨u,uξ,pu⟩ := ranks i f iD fS
          exact (ranksUnique i f a u pa pu).symm ▸ (hν u).mpr (.inl uξ)
        · exact (z.1.eq_of_same_members a e eq).symm ▸ eν
      exact ⟨g,gf,fun i a ia => ((hg i a).mp ia).2⟩
    obtain ⟨Space,hSpace⟩ := ZF.exists_functionSpace z J X ν
    obtainₛ Profiles,hProfiles := ⟪g ∈ Space | ∃ f ∈ S, ∀ i a,
      rd_entry0_sat_l(i,a,g) → KetRankProfile(D,e,r,f,i,a)⟫ using J
    obtain ⟨f,fS⟩ := ne
    obtain ⟨g,gf,prof⟩ := profiles f fS
    obtain ⟨p,pP,min⟩ := (ketReducedWf_iff z).mp (outer.2.2 ν on) Profiles
      (fun g gP => hSpace g |>.mp ((hProfiles g).mp gP).1)
      ⟨g,(hProfiles g).mpr ⟨(hSpace g).mpr gf,f,fS,prof⟩⟩
    obtain ⟨pSpace,f,fS,pf⟩ := (hProfiles p).mp pP
    have pfun := (hSpace p).mp pSpace
    refine ⟨f,fS,fun g gS lt => ?_⟩
    obtain ⟨q,qfun,qprof⟩ := profiles g gS
    have qP := (hProfiles q).mpr ⟨(hSpace q).mpr qfun,g,gS,qprof⟩
    apply min q qP
    obtain ⟨B,BU,small⟩ := lt
    obtain ⟨_,A,AW,all⟩ := (lim B).mp BU
    obtain ⟨C,CW,cD,cA⟩ := outer.1.2.2.2 D A DW AW
    refine ⟨C,CW,fun i iC => ?_⟩
    have iD := cD i iC
    have iX := outer.1.1 D DW i iD
    obtain ⟨V,iV,BV⟩ := all i (cA i iC)
    obtain ⟨a,aν,ia⟩ := qfun.2.2 i iX
    obtain ⟨b,bν,ib⟩ := pfun.2.2 i iX
    obtain ⟨_,u,uig,ua⟩ := ((qprof i a ia).resolve_right fun h => h.1 iD)
    obtain ⟨_,v,vif,vb⟩ := ((pf i b ib).resolve_right fun h => h.1 iD)
    have uT := (prod u).mpr ⟨i,g,iD,gS,uig⟩
    have vT := (prod v).mpr ⟨i,f,iD,fS,vif⟩
    have uv := (hR u v).mpr ⟨uT,vT,i,g,f,V,uig,vif,iV,B,BV,small⟩
    exact ⟨a,b,ia,ib,tagged_rank_strict z wr uT uv ua vb⟩


theorem ketonen_limit_exists {X Y W D h : M.Domain}
    (outer : KetWfFilter (M := M) X W) (DW : M.mem D W)
    (rows : ∀ i, M.mem i D → ∃ V, M.PairMember J i V h ∧ KetWfFilter (M := M) Y V)
    (hfun : M.IsSetFunction J h) :
    ∃ U, KetLimit (M := M) X Y W h U ∧ KetWfFilter (M := M) Y U := by
  obtainₛ U,hU := ⟪B ∈ 𝒫(Y) | ∃ A ∈ W, ∀ i ∈ A, ∃ V,
    rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫ using J
  exact ⟨U,hU,ketonen_limit_wellfounded z outer DW rows hfun hU⟩

#print axioms ketReducedWf_iff
#print axioms tagged_relation_rank
#print axioms ketonen_limit_wellfounded
#print axioms ketonen_limit_exists
end Goldberg.Internal
