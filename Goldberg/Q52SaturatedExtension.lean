import Goldberg.Q52SaturatedAtomicity

/-! Actual restriction, the uniform saturated-filter atom partition,
and highly complete atom ultrafilters. This is the ordinal-filter
part of Goldberg 3.12, in the form needed for the invariant case of
4.14. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate Q52FilterSlice / q52FilterSlice_m (δ G A U) in M :=
  ⟪∀ X, X ∈ U ↔ X ⊆ δ ∧ ∃ B ∈ G, ∀ x ∈ B, x ∈ A → x ∈ X⟫
private set_predicate SliceMeetRow / sliceMeetRow_m (δ A f i B) in M :=
  ⟪∃ X, rd_entry0_sat_l(i,X,f) ∧ ∀ x, x ∈ B ↔ x ∈ δ ∧ (x ∉ A ∨ x ∈ X)⟫

/-- Restrict an arbitrary complete proper filter to one positive set.
Completeness is preserved by the canonically defined complements
of the positive-set slices; no collection of row witnesses is needed. -/
theorem complete_positive_filter_restriction
    {δ ε G A : M.Domain}
    (fil : IsFilter_d (ℳ := M) δ G) (_proper : Proper_d G)
    (complete : OrdComplete z ε G) (pos : Q52Positive (M := M) δ G A) :
    ∃ U, Q52FilterSlice (M := M) δ G A U ∧ IsFilter_d (ℳ := M) δ U ∧ Proper_d U ∧
      OrdComplete z ε U ∧ M.mem A U ∧ M.MemberSubset G U := by
  obtainₛ P,pP := ⟪𝒫(δ)⟫
  obtainₛ U,uU := ⟪X ∈ P | ∃ B ∈ G, ∀ x ∈ B, x ∈ A → x ∈ X⟫
  have read : Q52FilterSlice (M := M) δ G A U := fun X =>
    (uU X).trans ⟨fun ⟨xp,h⟩ => ⟨(pP X).mp xp,h⟩,fun ⟨xd,h⟩ => ⟨(pP X).mpr xd,h⟩⟩
  have sub : M.MemberSubset G U := fun B bg =>
    (read B).mpr ⟨fil.1 B bg,B,bg,fun x xb _ => xb⟩
  have au := (read A).mpr ⟨pos.1,δ,fil.2.1,fun x _ xa => xa⟩
  refine ⟨U,read,⟨fun X XU => ((read X).mp XU).1,sub δ fil.2.1,?_,?_⟩,?_,?_,au,sub⟩
  · intro B C BU bc cd
    obtain ⟨_,A',ag,ab⟩ := (read B).mp BU
    exact (read C).mpr ⟨cd,A',ag,fun x xa xA => bc x (ab x xa xA)⟩
  · intro B C BU CU
    obtain ⟨bd,X,xg,xb⟩ := (read B).mp BU
    obtain ⟨_,Y,yg,yc⟩ := (read C).mp CU
    obtain ⟨Z,zg,zx,zy⟩ := fil.2.2.2 X Y xg yg
    obtainₛ H,hH := ⟪x ∈ B | x ∈ C⟫
    exact ⟨H,(read H).mpr ⟨fun x xh => bd x ((hH x).mp xh).1,Z,zg,fun x xz xa =>
      (hH x).mpr ⟨xb x (zx x xz) xa,yc x (zy x xz) xa⟩⟩,
      fun x xh => ((hH x).mp xh).1,fun x xh => ((hH x).mp xh).2⟩
  · intro B BU
    obtain ⟨_,C,cg,cb⟩ := (read B).mp BU
    obtain ⟨x,xa,xc⟩ := pos.2 C cg
    exact ⟨x,cb x xc xa⟩
  · intro γ f γε ff
    obtainₛ g,gg,gr := ⟪i ∈ γ ↦ B ∈ G | SliceMeetRow(δ,A,f,i,B)⟫ using J
    case total =>
      intro i iγ
      obtain ⟨X,xu,ix⟩ := ff.2.2 i iγ
      obtainₛ B,hB := ⟪x ∈ δ | x ∉ A ∨ x ∈ X⟫
      exact ⟨B,X,ix,hB⟩
    case unique =>
      intro i _ B C b c
      obtain ⟨X,ix,bx⟩ := b
      obtain ⟨Y,iy,cy⟩ := c
      obtain rfl := ff.1.2 i X Y ix iy
      exact z.1.eq_of_same_members B C (fun x => (bx x).trans (cy x).symm)
    case bound =>
      intro i B _ h
      obtain ⟨X,ix,br⟩ := h
      obtain ⟨_,C,cg,cx⟩ := (read X).mp (ff.output_mem_of_pairMember ix)
      exact fil.2.2.1 C B cg (fun x xc => (br x).mpr ⟨fil.1 C cg x xc,
        Classical.em (M.mem x A) |>.elim (fun xa => .inr (cx x xc xa)) Or.inl⟩)
        (fun x xb => ((br x).mp xb).1)
    obtain ⟨C,cg,all⟩ := complete γ g γε gg
    obtainₛ X,hX := ⟪x ∈ C | x ∈ A⟫
    refine ⟨X,(read X).mpr ⟨fun x xx => fil.1 C cg x ((hX x).mp xx).1,C,cg,
      fun x xc xa => (hX x).mpr ⟨xc,xa⟩⟩,fun i B iγ ib x xx => ?_⟩
    obtain ⟨T,_,it⟩ := gg.2.2 i iγ
    obtain ⟨Y,iy,tr⟩ := ((gr i T).mp it).2
    obtain rfl := ff.1.2 i B Y ib iy
    exact ((tr x).mp (all i T iγ it x ((hX x).mp xx).1)).2.resolve_left
      (fun na => na ((hX x).mp xx).2)

include z in
private theorem saturated_restricted_wellorder {A S R : M.Domain}
    (awo : M.IsSetCodedWellOrder J R A) (sub : M.MemberSubset S A) :
    M.IsSetCodedWellOrder J R S :=
  ⟨⟨awo.linear.1,⟨fun U US => awo.linear.2.1.1 U (sub U US),
    fun U US T TS X XS => awo.linear.2.1.2 U (sub U US) T (sub T TS) X (sub X XS)⟩,
    fun U US T TS => awo.linear.2.2 U (sub U US) T (sub T TS)⟩,
    fun D DS ne => awo.least D (fun x xD => sub x (DS x xD)) ne⟩

/-- Uniform saturated atom decomposition in the form of Goldberg
3.12. Any sufficiently complete proper ordinal filter with no
k-indexed disjoint positive family (k<λ) has an actual partition
of a large set into fewer than k positive fibres, and each fibre
restriction is itself a fully well-founded ε-complete ultrafilter.
The saturation is the sole added hypothesis; it can be obtained
from an actual derived image seed by the previous module. -/
theorem saturated_filter_atomic_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧ ∀ δ ε k G,
      M.IsOrdinal δ → M.mem ω δ → M.IsOrdinal ε → M.mem b ε → M.mem k lam →
      IsFilter_d (ℳ := M) δ G → Proper_d G → OrdComplete z ε G → Q52Saturated z δ G k →
      ∃ At D τ f, M.mem D G ∧ M.mem τ k ∧ M.IsSetBijectionFromTo J f τ At ∧
        (∀ x, M.mem x D → ∃ A, M.mem A At ∧ M.mem x A) ∧
        (∀ A, M.mem A At → Q52Positive (M := M) δ G A ∧
          ∃ U, Q52FilterSlice (M := M) δ G A U ∧ Maximal_d (ℳ := M) δ U ∧
            OrdComplete z ε U ∧ (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U)) ∧
        (∀ A B x, M.mem A At → M.mem B At → M.mem x A → M.mem x B → A = B) := by
  obtain ⟨q,square,_⟩ := ZF.ordinalMultiplication_existsUnique z J lam rb.1
  have oq := ZF.ordinalMultiplication_isOrdinal z J rb.1 rb.1 square
  obtain ⟨η,H,K,_,_,_,_,_,_,_,collect⟩ := wellordered_collection_of_rankBerkeley z hw rb oq
  obtainₛ PK,pk := ⟪𝒫(K)⟫
  obtainₛ PPK,ppk := ⟪𝒫(PK)⟫
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber z J PPK
  obtain ⟨b₀,ob₀,_,extensions⟩ := wellordered_high_full_extensions_of_rankBerkeley z hw rb
  obtainₛ B,pB := ⟪{h,b₀}⟫
  obtain ⟨b,ob,lb,upper⟩ := ordinal_member_bound z rb.1 B
  have hb := upper h ((pB h).mpr (.inl rfl)) hh.1
  have b₀b := upper b₀ ((pB b₀).mpr (.inr rfl)) ob₀
  refine ⟨b,ob,lb,fun δ ε k G od wd oe be kl fil proper comp sat => ?_⟩
  have ok := rb.1.mem kl
  obtainₛ l',ls := ⟪succₛ(lam)⟫
  have ol' := KP.successor_isOrdinal (ZF.modelsKP z) rb.1 ls
  obtain ⟨V,rv⟩ := ZF.v_exists_l J z ol'
  obtain ⟨_,_,_,ν,ν',_,_,kv,νl,_,_,on,_⟩ := rb.2.2 k kl l' V ls.predecessor_mem rv
  obtain ⟨L,r,τ,ord,oτ,eq,members,ext⟩ := extensions ν νl δ ε od wd oe (oe.transitive b be b₀ b₀b)
  obtainₛ S,sS := ⟪U ∈ L | G ⊆ U⟫
  have smembers (U : M.Domain) (us : M.mem U S) :
      Maximal_d (ℳ := M) δ U ∧ OrdComplete z ν U ∧ M.MemberSubset G U := by
    obtain ⟨ul,sub⟩ := (sS U).mp us
    exact ⟨(members U ul).1,(members U ul).2.1,sub⟩
  have hits (A : M.Domain) (pa : Q52Positive (M := M) δ G A) : ∃ U, M.mem U S ∧ M.mem A U := by
    obtain ⟨F,_,ff,pf,cf,af,sub⟩ := complete_positive_filter_restriction z fil proper comp pa
    obtain ⟨U,ul,fu⟩ := ext F ff pf cf
    exact ⟨U,(sS U).mpr ⟨ul,fun B bg => fu B (sub B bg)⟩,fu A af⟩
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  have parts (X : M.Domain) (idx : M.CardinalLessOrEqual J X lam)
      (subX : M.MemberSubset X S) :
      ∃ R PR At D σ f, M.MemberSubset R P ∧ M.mem D G ∧ M.mem σ k ∧ M.IsSetBijectionFromTo J f σ At ∧
        (∀ A, M.mem A At ↔ M.mem A P ∧ (∃ p, M.mem p PR ∧ PatternFiber (M := M) δ R p A) ∧
          Q52Positive (M := M) δ G A) ∧
        (∀ x, M.mem x D → ∃ A, M.mem A At ∧ M.mem x A) ∧
        (∀ A B x, M.mem A At → M.mem B At → M.mem x A → M.mem x B → A = B) ∧
        (∀ U W, M.mem U X → M.mem W X → U ≠ W →
          ∃ B, M.mem B R ∧ ¬ (M.mem B U ↔ M.mem B W)) := by
    obtain ⟨R,rp,⟨i,ii⟩,sep⟩ := small_separating_pool_from_ordinal_square z rb.1 square idx
      (fun U ux B bu => (pow B).mpr ((smembers U (subX U ux)).1.1.1 B bu))
      ⟨δ,(pow δ).mpr (fun _ h => h)⟩ (fun F f ff pos => by
        obtain ⟨R,inj,hit,_⟩ := collect F f ff pos
        exact ⟨R,inj,hit⟩)
    obtainₛ PR,pr := ⟪𝒫(R)⟫
    obtainₛ PPR,ppr := ⟪𝒫(PR)⟫
    obtain ⟨j,ji⟩ := ZF.power_injection_l J z pr pk ii
    obtain ⟨l,li⟩ := ZF.power_injection_l J z ppr ppk ji
    have small : ¬ M.CardinalLessOrEqual J ε PPR := by
      rintro ⟨m,mi⟩
      obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J (oe.transitive h (oe.transitive b be h hb))
      obtain ⟨j,ji⟩ := ZF.exists_compositionInjection z J gi mi
      exact hh.not_cardinalLessOrEqual (ZF.modelsKP z) (ZF.exists_compositionInjection z J ji li)
    obtain ⟨At,D,σ,f,dg,sk,fb,ar,cover,disj⟩ := saturated_pattern_partition z od oe ok fil proper comp sat
      pow rp pr ppr small
    exact ⟨R,PR,At,D,σ,f,rp,dg,sk,fb,ar,cover,disj,sep⟩
  have no : ¬ M.CardinalLessOrEqual J k S := by
    rintro ⟨e,ei⟩
    obtainₛ X,xX := ⟪ranₛ(e)⟫ via ei.1
    have xs : M.MemberSubset X S := fun U ux => ((xX U).mp ux).elim fun i iu => ei.1.output_mem_of_pairMember iu
    have eb : M.IsSetBijectionFromTo J e k X :=
      ⟨⟨⟨ei.1.1,ei.1.2.1,fun i ik => by
        obtain ⟨U,_,iu⟩ := ei.1.2.2 i ik
        exact ⟨U,(xX U).mpr ⟨i,iu⟩,iu⟩⟩,ei.2⟩,
        fun U ux => ((xX U).mp ux).imp fun i iu => ⟨ei.1.input_mem_of_pairMember iu,iu⟩⟩
    obtain ⟨g,gb,_⟩ := ZF.exists_inverseBijectionWithPairs z J eb
    obtain ⟨t,ti⟩ := ZF.exists_inclusionInjection z J (rb.1.transitive k kl)
    obtain ⟨R,PR,At,D,σ,f,rp,dg,sk,fb,ar,cover,disj,sep⟩ :=
      parts X (ZF.exists_compositionInjection z J gb.1 ti) xs
    obtain ⟨m,mi⟩ := measure_family_injects_into_saturated_pattern_fibers z sk kv on fb dg pow rp ar cover disj
      (fun U ux => smembers U (xs U ux)) sep
    obtain ⟨v,vi⟩ := ZF.exists_compositionInjection z J eb.1 mi
    apply sat v P pow (vi.1.mono_target_l J (fun A aa => ((ar A).mp aa).1))
      (fun i A ia => ((ar A).mp (vi.1.output_mem_of_pairMember ia)).2.2)
    intro i l A B ia lb ne x xa xb
    obtain eq := disj A B x (vi.1.output_mem_of_pairMember ia) (vi.1.output_mem_of_pairMember lb) xa xb
    exact ne (vi.2 i l A ia (eq.symm ▸ lb))
  have so := saturated_restricted_wellorder z ord (fun U us => ((sS U).mp us).1)
  obtain ⟨σ,st,_⟩ := ZF.wellOrderType_existsUnique z J so
  obtain ⟨g,gb⟩ := st.equinumerous z J so
  have sk : M.mem σ k := by
    obtain ⟨f,fb,_⟩ := ZF.exists_inverseBijectionWithPairs z J gb
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (st.isOrdinal z J so) ok with eq | lt | gt
    · exact (no ⟨f,eq ▸ fb.1⟩).elim
    · exact lt
    · obtain ⟨l,li⟩ := ZF.exists_inclusionInjection z J ((st.isOrdinal z J so).transitive k gt)
      exact (no (ZF.exists_compositionInjection z J li fb.1)).elim
  obtain ⟨t,ti⟩ := ZF.exists_inclusionInjection z J (rb.1.transitive σ (rb.1.transitive k kl σ sk))
  obtain ⟨R,PR,At,D,ι,f,rp,dg,ik,fb,ar,cover,disj,sep⟩ :=
    parts S (ZF.exists_compositionInjection z J gb.1 ti) (fun _ h => h)
  refine ⟨At,D,ι,f,dg,ik,fb,cover,fun A aa => ?_,disj⟩
  obtain ⟨_,⟨p,pp,fiber⟩,pos⟩ := (ar A).mp aa
  obtain ⟨U,us,au⟩ := hits A pos
  have u := (smembers U us).1
  obtain ⟨F,read,ff,pf,cf,af,sub⟩ := complete_positive_filter_restriction z fil proper comp pos
  have fu : M.MemberSubset F U := by
    intro X xf
    obtain ⟨xd,B,bg,bx⟩ := (read X).mp xf
    obtain ⟨C,cu,cb,ca⟩ := u.1.2.2.2 B A ((smembers U us).2.2 B bg) au
    exact u.1.2.2.1 C X cu (fun x xc => bx x (cb x xc) (ca x xc)) xd
  have uf : M.MemberSubset U F := by
    intro X xu
    apply Classical.byContradiction
    intro nxf
    obtainₛ T,tT := ⟪x ∈ A | x ∉ X⟫
    have pt : Q52Positive (M := M) δ G T := ⟨fun x xt => pos.1 x ((tT x).mp xt).1,
      fun B bg => by
        apply Classical.byContradiction
        intro nohit
        exact nxf ((read X).mpr ⟨u.1.1 X xu,B,bg,fun x xb xa =>
          Classical.byContradiction (fun nx => nohit ⟨x,(tT x).mpr ⟨xa,nx⟩,xb⟩)⟩)⟩
    obtain ⟨W,ws,tw⟩ := hits T pt
    have w := (smembers W ws).1
    have aw := w.1.2.2.1 T A tw (fun x xt => ((tT x).mp xt).1) pos.1
    have eq : W = U := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨B,br,diff⟩ := sep W U ws us ne
      exact diff (same_pattern_fiber_membership w u fiber aw au br ((pow B).mp (rp B br)))
    subst W
    obtain ⟨Z,zu,zx,zt⟩ := u.1.2.2.2 X T xu tw
    obtain ⟨x,xz⟩ := u.2.1 Z zu
    exact ((tT x).mp (zt x xz)).2 (zx x xz)
  have eqFU := z.1.eq_of_same_members F U (fun X => ⟨fu X,uf X⟩)
  exact ⟨pos,U,eqFU ▸ read,u,eqFU ▸ cf,(members U ((sS U).mp us).1).2.2⟩

#print axioms complete_positive_filter_restriction
#print axioms saturated_filter_atomic_of_rankBerkeley
end Goldberg.Internal
