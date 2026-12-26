import Goldberg.Q52SmallColorRange

/-! At a fully complete sample filter above the rank-Berkeley bound,
there is no simultaneous internal table of injections from every initial
segment of a regular cardinal into a single smaller cardinal ≥ λ.
This is stronger than the absence of a uniform choice of Ulam rows at
those successor cardinals: each individual row may still exist. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate FirstTwoOfSample / firstTwoOfSample_m (x a b) in M :=
  ⟪a ∈ x ∧ b ∈ x ∧ a ∈ b ∧
     (∀ t ∈ x, t = a ∨ a ∈ t) ∧
     (∀ t ∈ x, t = a ∨ t = b ∨ b ∈ t)⟫

include z in
private theorem ordinal_traces_asymm {a b : M.Domain}
    (oa : M.IsOrdinal a) (ab : M.mem a b) (ba : M.mem b a) : False :=
  KP.mem_irrefl_d (ZF.modelsKP z) a (oa.transitive b ba a ab)

include z in
private theorem sample_first_two_unique {μ x a b c d : M.Domain}
    (om : M.IsOrdinal μ) (sub : M.MemberSubset x μ)
    (h : FirstTwoOfSample (M := M) x a b)
    (g : FirstTwoOfSample (M := M) x c d) : a = c ∧ b = d := by
  have ac : a = c := by
    rcases h.2.2.2.1 c g.1 with eq | lt
    · exact (z.1.eq_of_same_members c a eq).symm
    · rcases g.2.2.2.1 a h.1 with eq | gt
      · exact z.1.eq_of_same_members a c eq
      · exact (ordinal_traces_asymm z (om.mem (sub a h.1)) lt gt).elim
  subst c
  have bd : b = d := by
    rcases h.2.2.2.2 d g.2.1 with eq | eq | lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) a ((z.1.eq_of_same_members d a eq) ▸ g.2.2.1)).elim
    · exact (z.1.eq_of_same_members d b eq).symm
    · rcases g.2.2.2.2 b h.2.1 with eq | eq | gt
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) a ((z.1.eq_of_same_members b a eq) ▸ h.2.2.1)).elim
      · exact z.1.eq_of_same_members b d eq
      · exact (ordinal_traces_asymm z (om.mem (sub b h.2.1)) lt gt).elim
  exact ⟨rfl,bd⟩

private theorem sample_first_two_exists {ω μ x : M.Domain}
    (hw : M.IsOmega ω) (om : M.IsOrdinal μ) (sub : M.MemberSubset x μ)
    (eq : M.Equinumerous J x ω) :
    ∃ a b, FirstTwoOfSample (M := M) x a b := by
  obtain ⟨f,fb⟩ := eq
  obtain ⟨n,nw⟩ := (hw.isLimitOrdinal (ZF.modelsKP z)).2.1
  obtain ⟨a,ax,an⟩ := fb.2 n nw
  obtain ⟨c,cx,cl⟩ := om.least_eq_l z.1 sub ⟨a,ax⟩
  obtain ⟨m,mw,cm⟩ := fb.1.1.2.2 c cx
  obtain ⟨j,jw,mj⟩ := (hw.isLimitOrdinal (ZF.modelsKP z)).2.2 m mw
  obtain ⟨b,bx,bj⟩ := fb.2 j jw
  have bc : b ≠ c := fun h => KP.mem_irrefl_d (ZF.modelsKP z) m
    ((fb.1.1.1.2 c m j cm (h ▸ bj)).symm ▸ mj)
  obtainₛ Y,hY := ⟪t ∈ x | t ≠ c⟫
  obtain ⟨d,dY,dl⟩ := om.least_eq_l z.1 (fun t ht => sub t ((hY t).mp ht).1)
    ⟨b,(hY b).mpr ⟨bx,bc⟩⟩
  have dx := ((hY d).mp dY).1
  have dc := ((hY d).mp dY).2
  refine ⟨c,d,cx,dx,(cl d dx).resolve_left (fun e => dc e.symm),?_,?_⟩
  · intro t ht
    exact (cl t ht).elim (fun e => .inl (fun x => e ▸ Iff.rfl)) Or.inr
  · intro t ht
    by_cases tc : t = c
    · exact .inl (fun x => tc ▸ Iff.rfl)
    · exact .inr ((dl t ((hY t).mpr ⟨ht,tc⟩)).elim (fun e => .inl (fun x => e ▸ Iff.rfl)) Or.inr)

/-- Adjoin one actual point to a countably infinite subset. All graphs
and unions belong to the internal ZF model. -/
private theorem sample_adjoin_point {ω C R y : M.Domain}
    (hw : M.IsOmega ω) (rC : M.MemberSubset R C)
    (eq : M.Equinumerous J R ω) (yC : M.mem y C) :
    ∃ A, M.MemberSubset A C ∧ M.Equinumerous J A ω ∧
      ∀ x, M.mem x A ↔ M.mem x R ∨ x = y := by
  obtain ⟨f,fb⟩ := eq
  obtainₛ T,hT := ⟪{y}⟫
  obtain ⟨n,nw⟩ := (hw.isLimitOrdinal (ZF.modelsKP z)).2.1
  obtainₛ g,gg,hg := ⟪x ∈ T ↦ v ∈ ω | v = n⟫ using J
  have tω : M.CardinalLessOrEqual J T ω := ⟨g,gg,fun a b v av bv =>
    ((hT a).mp (gg.input_mem_of_pairMember av)).trans ((hT b).mp (gg.input_mem_of_pairMember bv)).symm⟩
  obtainₛ A,hA := ⟪x ∈ C | x ∈ R ∨ x ∈ T⟫
  have union : M.IsUnionOfTwo A R T := fun x =>
    ⟨fun hx => ((hA x).mp hx).2,fun ht => (hA x).mpr
      ⟨ht.elim (rC x) (fun xt => ((hT x).mp xt).symm ▸ yC),ht⟩⟩
  have aω := ZF.countable_union_two_l J z hw ⟨f,fb.1⟩ tω union
  obtain ⟨k,kb⟩ := ZF.exists_inverseBijection z J fb
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection z J (source := R) (target := A)
    (fun x xr => (union x).mpr (.inl xr))
  exact ⟨A,fun x xa => ((hA x).mp xa).1,
    ZF.equinumerous_of_cardinalLessOrEqual z J aω (ZF.exists_compositionInjection z J kb.1 li),
    fun x => (union x).trans (or_congr Iff.rfl (hT x))⟩

/-- Every pair of actual points of a genuine ω-club can be made the
first two points of one actual countably infinite sample of that club. -/
theorem omegaClub_sample_with_first_two {ω μ C a b : M.Domain}
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (om : M.IsOrdinal μ)
    (hc : OmegaClub J ω μ C) (aC : M.mem a C) (bC : M.mem b C)
    (ab : M.mem a b) :
    ∃ A, M.MemberSubset A C ∧ M.Equinumerous J A ω ∧
      FirstTwoOfSample (M := M) A a b := by
  obtainₛ D,hD := ⟪x ∈ C | b ∈ x⟫
  have bμ := hc.1 b bC
  have hd : OmegaClub J ω μ D := by
    refine ⟨fun x hx => hc.1 x ((hD x).mp hx).1,?_,?_⟩
    · intro x xμ
      rcases om.compare_eq_l z.1 xμ bμ with e | lt | gt
      · obtain ⟨y,yC,by'⟩ := hc.2.1 b bμ
        exact ⟨y,(hD y).mpr ⟨yC,by'⟩,e.symm ▸ by'⟩
      · obtain ⟨y,yC,by'⟩ := hc.2.1 b bμ
        exact ⟨y,(hD y).mpr ⟨yC,by'⟩,(om.mem (hc.1 y yC)).transitive b by' x lt⟩
      · obtain ⟨y,yC,xy⟩ := hc.2.1 x xμ
        exact ⟨y,(hD y).mpr ⟨yC,(om.mem (hc.1 y yC)).transitive x xy b gt⟩,xy⟩
    · intro t tμ co acc
      have tc : M.mem t C := hc.2.2 t tμ co (fun v vt => by
        obtain ⟨u,ut,vu,uD⟩ := acc v vt
        exact ⟨u,ut,vu,((hD u).mp uD).1⟩)
      obtain ⟨f,hf⟩ := co
      obtain ⟨n,nw⟩ := (hw.isLimitOrdinal (ZF.modelsKP z)).2.1
      obtain ⟨v,vt,nv⟩ := hf.isSetFunctionFromTo.2.2 n nw
      obtain ⟨u,ut,vu,uD⟩ := acc v vt
      exact (hD t).mpr ⟨tc,(om.mem tμ).transitive u ut b ((hD u).mp uD).2⟩
  obtain ⟨R,rD,eqR⟩ := omegaClub_sample J z hw wm om hd
  have rC : M.MemberSubset R C := fun t rt => ((hD t).mp (rD t rt)).1
  obtain ⟨A₀,a₀C,eq₀,sp₀⟩ := sample_adjoin_point z hw rC eqR bC
  obtain ⟨A,a'C,eq,sp⟩ := sample_adjoin_point z hw a₀C eq₀ aC
  have ax := (sp a).mpr (.inr rfl)
  have bx := (sp b).mpr (.inl ((sp₀ b).mpr (.inr rfl)))
  refine ⟨A,a'C,eq,ax,bx,ab,?_,?_⟩
  · intro t ht
    rcases (sp t).mp ht with h | e
    · rcases (sp₀ t).mp h with r | e
      · exact .inr ((om.mem (rC t r |> hc.1 t)).transitive b ((hD t).mp (rD t r)).2 a ab)
      · exact .inr (e.symm ▸ ab)
    · exact .inl (fun x => e ▸ Iff.rfl)
  · intro t ht
    rcases (sp t).mp ht with h | e
    · rcases (sp₀ t).mp h with r | e
      · exact .inr (.inr ((hD t).mp (rD t r)).2)
      · exact .inr (.inl (fun x => e ▸ Iff.rfl))
    · exact .inl (fun x => e ▸ Iff.rfl)

/-- An actual single table chooses one injection into η for each β<μ.
This is not the assertion that each row exists separately. -/
def UniformInitialSegmentInjectionTable (μ η G : M.Domain) : Prop :=
  ∃ T, M.IsSetFunctionFromTo J G μ T ∧
    ∀ β e, M.PairMember J β e G → M.IsSetInjectionFromTo J e β η

private set_predicate InitialSegmentPairColor / initialSegmentPairColor_m (x G i) in M :=
  ⟪∃ a ∈ x, ∃ b ∈ x, FirstTwoOfSample(x,a,b) ∧
    ∃ e, rd_entry0_sat_l(b,e,G) ∧ rd_entry0_sat_l(a,i,e)⟫

/-- The first-two-points coloring of countable samples from the supplied
table, without choosing any countable enumeration of samples. -/
private theorem table_sample_coloring
    {ω μ η X S F G : M.Domain} (hw : M.IsOmega ω)
    (om : M.IsOrdinal μ) (p : Presentation J ω μ X S F)
    (table : UniformInitialSegmentInjectionTable z μ η G) :
    ∃ f, M.IsSetFunctionFromTo J f X η ∧
      ∀ x i, M.PairMember J x i f ↔ M.mem x X ∧ InitialSegmentPairColor (M := M) x G i := by
  obtain ⟨T,gf,inj⟩ := table
  obtainₛ f,ff,fr := ⟪x ∈ X ↦ i ∈ η | InitialSegmentPairColor(x,G,i)⟫ using J
  · intro x xX
    obtain ⟨sub,eq⟩ := (p.space x).mp xX
    obtain ⟨a,b,hab⟩ := sample_first_two_exists z hw om sub eq
    obtain ⟨e,eT,be⟩ := gf.2.2 b (sub b hab.2.1)
    obtain ⟨i,iη,ai⟩ := (inj b e be).1.2.2 a hab.2.2.1
    exact ⟨i,a,hab.1,b,hab.2.1,hab,e,be,ai⟩
  · intro x xX i j hi hj
    obtain ⟨a,ax,b,bx,hab,e,be,ai⟩ := hi
    obtain ⟨c,cx,d,dx,hcd,e',de',cj⟩ := hj
    obtain ⟨rfl,rfl⟩ := sample_first_two_unique z om ((p.space x).mp xX).1 hab hcd
    have eqee := gf.1.2 b e e' be de'
    subst e'
    exact (inj b e be).1.1.2 a i j ai cj
  · intro x i _ hi
    obtain ⟨a,ax,b,bx,hab,e,be,ai⟩ := hi
    exact (inj b e be).1.output_mem_of_pairMember ai
  · exact ⟨f,ff,fr⟩

/-- With the genuine fully complete ω-club sample filter, rank Berkeley
rules out simultaneous Ulam-style injections into a smaller cardinal
at least λ. This includes η⁺ whenever its sample filter has been proved
fully complete. No assertion is made against existence row by row. -/
theorem no_uniform_initial_segment_injections_of_sample_complete
    {ω lam μ η X S F G : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal J μ) (cardη : M.IsCardinal J η)
    (le : M.MemberSubset lam η) (em : M.mem η μ)
    (p : Presentation J ω μ X S F) (complete : OrdComplete z μ F) :
    ¬ UniformInitialSegmentInjectionTable z μ η G := by
  intro table
  obtain ⟨f,ff,fr⟩ := table_sample_coloring z hw reg.1.1 p table
  obtain ⟨τ,T,C,tl,tη,eq,hc,into⟩ :=
    small_color_range_of_complete_sample_filter z hw rb wm reg p complete em ff
  have co : M.IsCofinalSubset C μ :=
    ⟨reg.isLimitOrdinal,hc.1,fun x => ⟨hc.2.1 x,fun ⟨c,cC,xc⟩ =>
      reg.1.1.transitive c (hc.1 c cC) x xc⟩⟩
  obtain ⟨g,gc,inC⟩ := ZF.cofinal_subset_sequence_l J z reg co
  have gf := gc.isSetFunctionFromTo
  obtain ⟨b,bμ,ηb⟩ := gf.2.2 η em
  obtain ⟨D,GG,rows⟩ := table
  obtain ⟨e,eD,be⟩ := GG.2.2 b bμ
  have ei := rows b e be
  have first (i : M.Domain) (iη : M.mem i η) :
      ∃ a, M.mem a b ∧ M.PairMember J i a g := by
    have iμ := reg.1.1.transitive η em i iη
    obtain ⟨a,aμ,ia⟩ := gf.2.2 i iμ
    exact ⟨a,gc.isIncreasing.2 i iμ η em iη a b ia ηb,ia⟩
  obtainₛ h,hf,hr := ⟪i ∈ η ↦ v ∈ T |
    ∃ a ∈ b, rd_entry0_sat_l(i,a,g) ∧ rd_entry0_sat_l(a,v,e)⟫ using J
  · intro i iη
    obtain ⟨a,ab,ia⟩ := first i iη
    obtain ⟨v,vη,av⟩ := ei.1.2.2 a ab
    exact ⟨v,a,ab,ia,av⟩
  · intro i _ v w hv hw'
    obtain ⟨a,ab,ia,av⟩ := hv
    obtain ⟨c,cb,ic,cw⟩ := hw'
    have eqac := gf.1.2 i a c ia ic
    subst c
    exact ei.1.1.2 a v w av cw
  · intro i v iη hv
    obtain ⟨a,ab,ia,av⟩ := hv
    obtain ⟨A,aC,aeq,hab⟩ := omegaClub_sample_with_first_two z hw wm reg.1.1 hc (inC i a ia) (inC η b ηb) ab
    have aX := (p.space A).mpr ⟨fun t ht => hc.1 t (aC t ht),aeq⟩
    exact into A v aX aC ((fr A v).mpr ⟨aX,a,hab.1,b,hab.2.1,hab,e,be,av⟩)
  · have hi : M.IsSetInjectionFromTo J h η T := ⟨hf,fun i j v iv jv => by
      obtain ⟨a,ab,ia,av⟩ := ((hr i v).mp iv).2
      obtain ⟨c,cb,jc,cv⟩ := ((hr j v).mp jv).2
      have eqac := ei.2 a c v av cv
      subst c
      exact (gc.isSetInjectionFromTo z J).2 i j a ia jc⟩
    obtain ⟨k,kb⟩ := eq
    have tη' := le τ tl
    exact cardη.2 τ tη' (ZF.equinumerous_of_cardinalLessOrEqual z J
      (ZF.exists_inclusionInjection z J (cardη.1.transitive τ tη'))
      (ZF.exists_compositionInjection z J hi kb.1))


/-- A choice of rows even on one actual unbounded subset. -/
def UnboundedInitialSegmentInjectionTable (μ η D G : M.Domain) : Prop :=
  M.MemberSubset D μ ∧ (∀ α, M.mem α μ → ∃ β, M.mem β D ∧ M.mem α β) ∧
    ∃ T, M.IsSetFunctionFromTo J G D T ∧
      ∀ β e, M.PairMember J β e G → M.IsSetInjectionFromTo J e β η

private set_predicate RestrictedLeastRow / restrictedLeastRow_m (α D G r) in M :=
  ⟪∃ β ∈ D, α ∈ β ∧ (∀ b ∈ D, α ∈ b → β = b ∨ β ∈ b) ∧
    ∃ e, rd_entry0_sat_l(β,e,G) ∧
      (∀ p ∈ r, ∃ a, ∃ v, KPair_d(p,a,v)) ∧
      ∀ a v, rd_entry0_sat_l(a,v,r) ↔ a ∈ α ∧ rd_entry0_sat_l(a,v,e)⟫

private theorem restricted_row_injection {μ η D G T α r : M.Domain}
    (om : M.IsOrdinal μ) (sub : M.MemberSubset D μ)
    (_hf : M.IsSetFunctionFromTo J G D T)
    (rows : ∀ b e, M.PairMember J b e G → M.IsSetInjectionFromTo J e b η)
    (h : RestrictedLeastRow (M := M) α D G r) :
    M.IsSetInjectionFromTo J r α η := by
  obtain ⟨b,bD,ab,least,e,be,rel,read⟩ := h
  have rr : M.IsRestrictionOf J r e α := ⟨rel,read⟩
  have ei := rows b e be
  exact ⟨rr.isSetFunctionFromTo ei.1 ((om.mem (sub b bD)).transitive α ab),
    fun a c v av cv => ei.2 a c v ((read a v).mp av).2 ((read c v).mp cv).2⟩

/-- A simultaneous partial choice of injections on a cofinal domain
affords a full table by taking the first larger index and restricting
its existing graph. This uses no further choice in the model. -/
theorem unbounded_initial_segment_table_extends
    {μ η D G : M.Domain} (om : M.IsOrdinal μ)
    (h : UnboundedInitialSegmentInjectionTable z μ η D G) :
    ∃ W, UniformInitialSegmentInjectionTable z μ η W := by
  obtain ⟨sub,co,T,hf,rows⟩ := h
  obtainₛ B,prod := ⟪μ × η⟫ using J
  obtainₛ P,pow := ⟪𝒫(B)⟫
  obtainₛ W,wf,wr := ⟪a ∈ μ ↦ r ∈ P | RestrictedLeastRow(a,D,G,r)⟫ using J
  · intro a aμ
    obtain ⟨b,bD,ab⟩ := co a aμ
    obtainₛ Y,hY := ⟪t ∈ D | a ∈ t⟫
    obtain ⟨c,cY,lc⟩ := om.least_eq_l z.1
      (fun t ty => sub t ((hY t).mp ty).1) ⟨b,(hY b).mpr ⟨bD,ab⟩⟩
    have cD := ((hY c).mp cY).1
    have ac := ((hY c).mp cY).2
    obtain ⟨e,eT,ce⟩ := hf.2.2 c cD
    obtain ⟨r,rr⟩ := ZF.exists_restriction z J e a
    exact ⟨r,c,cD,ac,fun b bD ab =>
      (lc b ((hY b).mpr ⟨bD,ab⟩)).elim (fun eq => .inl (fun x => eq ▸ Iff.rfl)) Or.inr,
      e,ce,rr.1,rr.2⟩
  · intro a _ r r' hr hr'
    obtain ⟨b,bD,ab,least,e,be,rel,read⟩ := hr
    obtain ⟨c,cD,ac,least',e',ce',rel',read'⟩ := hr'
    have bc : b = c := by
      rcases least c cD ac with e | lt
      · exact z.1.eq_of_same_members b c e
      · rcases least' b bD ab with e | gt
        · exact (z.1.eq_of_same_members c b e).symm
        · exact (ordinal_traces_asymm z (om.mem (sub b bD)) lt gt).elim
    subst c
    have ee := hf.1.2 b e e' be ce'
    subst e'
    have rr : M.IsRestrictionOf J r e a := ⟨rel,read⟩
    have rr' : M.IsRestrictionOf J r' e a := ⟨rel',read'⟩
    exact rr.1.eq_of_pairMember_iff z.1 rr'.1
      (fun x y => (rr.2 x y).trans (rr'.2 x y).symm)
  · intro a r aμ hr
    have ri := restricted_row_injection z om sub hf rows hr
    apply (pow r).mpr
    intro p hp
    obtain ⟨x,y,xy⟩ := ri.1.1.1 p hp
    have xr : M.PairMember J x y r := ⟨p,xy,hp⟩
    exact (prod p).mpr ⟨x,om.transitive a aμ x (ri.1.input_mem_of_pairMember xr),
      y,ri.1.output_mem_of_pairMember xr,xy⟩
  · exact ⟨W,P,wf,fun β r br =>
      restricted_row_injection z om sub hf rows ((wr β r).mp br).2⟩

/-- Not even an actual unbounded partial choice of rows can exist at
such a regular μ. In particular at a genuine η⁺ with the complete
sample filter, every individual injection exists by successorhood,
but the family of those nonempty choices has no unbounded partial
choice function. -/
theorem no_unbounded_initial_segment_injections_of_sample_complete
    {ω lam μ η X S F D G : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal J μ) (cardη : M.IsCardinal J η)
    (le : M.MemberSubset lam η) (em : M.mem η μ)
    (p : Presentation J ω μ X S F) (complete : OrdComplete z μ F) :
    ¬ UnboundedInitialSegmentInjectionTable z μ η D G := by
  intro h
  obtain ⟨W,table⟩ := unbounded_initial_segment_table_extends z reg.1.1 h
  exact no_uniform_initial_segment_injections_of_sample_complete
    z (G := W) hw rb wm reg cardη le em p complete table

#print axioms unbounded_initial_segment_table_extends
#print axioms no_unbounded_initial_segment_injections_of_sample_complete

#print axioms omegaClub_sample_with_first_two
#print axioms no_uniform_initial_segment_injections_of_sample_complete
end Goldberg.Internal
