import Goldberg.MahloNormalMeasure
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! # The small-family step of Goldberg's well-founded extension argument

This module works in an arbitrary internal ZF model. The membership profile
of each ordinal is a set. Its first representative is canonical, and their
ordinal order type is small by the Hartogs bound. No representatives of
arbitrary families of sets are chosen. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate MissingProfile / missingProfile_m (S a p) in M :=
  ⟪∀ B, B ∈ p ↔ B ∈ S ∧ a ∉ B⟫

private set_predicate FirstProfile / firstProfile_m (f a) in M :=
  ⟪∃ p, rd_entry0_sat_l(a,p,f) ∧ ∀ b ∈ a, ¬ rd_entry0_sat_l(b,p,f)⟫

private set_predicate ProfileExclusion / profileExclusion_m (δ f a E) in M :=
  ⟪∃ p, rd_entry0_sat_l(a,p,f) ∧
    ∀ x, x ∈ E ↔ x ∈ δ ∧ ((∀ B ∈ p, ⊥) ∨ ¬ rd_entry0_sat_l(x,p,f))⟫

/-- Goldberg 3.5, in the small-family form used by 3.6. If there is no
injection of ε into the powerset of S, the ε-complete ordinal filter
has a single large set contained in every member of S. -/
theorem ordinal_filter_small_family_intersection
    {δ ε F S P : M.Domain} (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε)
    (fil : IsFilter_d (ℳ := M) δ F) (complete : OrdComplete z ε F)
    (sub : M.MemberSubset S F) (power : M.IsPowerSetOf P S)
    (small : ¬ M.CardinalLessOrEqual J ε P) :
    ∃ A, M.mem A F ∧ ∀ B, M.mem B S → M.MemberSubset A B := by
  let K := ZF.modelsKP z
  have profiles (a : M.Domain) : ∃ p, MissingProfile (M := M) S a p := by
    obtainₛ p,hp := ⟪B ∈ S | a ∉ B⟫
    exact ⟨p,hp⟩
  obtainₛ f,ff,hf := ⟪a ∈ δ ↦ p ∈ P | MissingProfile(S,a,p)⟫ using J
  · intro a _ p q hp hq
    exact z.1.eq_of_same_members p q (fun B => (hp B).trans (hq B).symm)
  · intro a p _ hp
    exact (power p).mpr fun B hB => ((hp B).mp hB).1
  obtainₛ R,hR := ⟪a ∈ δ | FirstProfile(f,a)⟫ using J
  have rδ : M.MemberSubset R δ := fun a ha => ((hR a).mp ha).1
  have firstUnique {a b p : M.Domain} (ha : M.mem a R) (hb : M.mem b R)
      (ap : M.PairMember J a p f) (bp : M.PairMember J b p f) : a = b := by
    have neg {x y : M.Domain} (hx : M.mem x R) (yx : M.mem y x)
        (xp : M.PairMember J x p f) (yp : M.PairMember J y p f) : False := by
      obtain ⟨q,xq,no⟩ := ((hR x).mp hx).2
      exact no y yx ((ff.1.2 x p q xp xq) ▸ yp)
    rcases od.compare_eq_l z.1 (rδ a ha) (rδ b hb) with eq | ab | ba
    · exact eq
    · exact (neg hb ab bp ap).elim
    · exact (neg ha ba ap bp).elim
  obtainₛ F₀,F₀fn,F₀r := ⟪a ∈ R ↦ p ∈ P | rd_entry0_sat_l(a,p,f)⟫ using J
  · intro a ha
    obtain ⟨p,_,ap⟩ := ff.2.2 a (rδ a ha)
    exact ⟨p,ap⟩
  · intro a _ p q ap aq
    exact ff.1.2 a p q ap aq
  · intro _ p _ ap
    exact ff.output_mem_of_pairMember ap
  have rinj : M.IsSetInjectionFromTo J F₀ R P := ⟨F₀fn,fun a b p ap bp =>
    firstUnique ((F₀r a p).mp ap).1 ((F₀r b p).mp bp).1 ((F₀r a p).mp ap).2 ((F₀r b p).mp bp).2⟩
  obtain ⟨γ,r,rank⟩ := or_subset_rank_l J z od rδ
  obtain ⟨l,lb,lr⟩ := ZF.exists_inverseBijectionWithPairs z J rank.2.1
  have γP : M.CardinalLessOrEqual J γ P := ZF.exists_compositionInjection z J lb.1 rinj
  have γε : M.mem γ ε := by
    rcases KP.ordinal_trichotomy_l K rank.1 oe with eq | lt | gt
    · exact (small (eq ▸ γP)).elim
    · exact lt
    · obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J (rank.1.transitive ε gt)
      obtain ⟨g,gi⟩ := γP
      exact (small (ZF.exists_compositionInjection z J hi gi)).elim
  have excludes (a : M.Domain) (ad : M.mem a δ) :
      ∃ E, ProfileExclusion (M := M) δ f a E ∧ M.mem E F := by
    obtain ⟨p,_,ap⟩ := ff.2.2 a ad
    obtainₛ E,hE := ⟪x ∈ δ | (∀ B ∈ p, ⊥) ∨ ¬ rd_entry0_sat_l(x,p,f)⟫ using J
    refine ⟨E,⟨p,ap,hE⟩,?_⟩
    rcases Classical.em (∃ B, M.mem B p) with ⟨B,hB⟩ | np
    · have BS := (((hf a p).mp ap).2 B |>.mp hB).1
      refine fil.2.2.1 B E (sub B BS) (fun x xB => (hE x).mpr
        ⟨fil.1 B (sub B BS) x xB,.inr fun xp => ?_⟩) (fun x xE => ((hE x).mp xE).1)
      exact (((hf x p).mp xp).2 B |>.mp hB).2 xB
    · have eq := z.1.eq_of_same_members E δ (fun x => ⟨fun hx => ((hE x).mp hx).1,
        fun xd => (hE x).mpr ⟨xd,.inl fun B BP => np ⟨B,BP⟩⟩⟩)
      exact eq.symm ▸ fil.2.1
  obtainₛ g,gg,hg := ⟪i ∈ γ ↦ E ∈ F | ∃ a, rd_entry0_sat_l(i,a,l) ∧ ProfileExclusion(δ,f,a,E) ∧ E ∈ F⟫ using J
  · intro i hi
    obtain ⟨a,ar,ia⟩ := lb.1.1.2.2 i hi
    obtain ⟨E,ex,EF⟩ := excludes a (rδ a ar)
    exact ⟨E,a,ia,ex,EF⟩
  · intro i _ E D hE hD
    obtain ⟨a,ia,⟨p,ap,readE⟩,_⟩ := hE
    obtain ⟨b,ib,⟨q,bq,readD⟩,_⟩ := hD
    obtain rfl := lb.1.1.1.2 i a b ia ib
    obtain rfl := ff.1.2 a p q ap bq
    exact z.1.eq_of_same_members E D (fun x => (readE x).trans (readD x).symm)
  · intro i E _ he
    exact he.choose_spec.2.2
  obtain ⟨A,AF,all⟩ := complete γ g γε gg
  refine ⟨A,AF,fun B BS x xA => ?_⟩
  apply Classical.byContradiction
  intro nxB
  have xd := fil.1 A AF x xA
  obtain ⟨p,_,xp⟩ := ff.2.2 x xd
  have Bp := ((hf x p).mp xp).2 B |>.mpr ⟨BS,nxB⟩
  obtainₛ T,hT := ⟪b ∈ δ | rd_entry0_sat_l(b,p,f)⟫ using J
  obtain ⟨a,aT,min⟩ := od.least_eq_l z.1 (fun b hb => ((hT b).mp hb).1)
    ⟨x,(hT x).mpr ⟨xd,xp⟩⟩
  obtain ⟨ad,ap⟩ := (hT a).mp aT
  have ra : M.mem a R := (hR a).mpr ⟨ad,p,ap,fun b ba bp => by
    rcases min b ((hT b).mpr ⟨od.transitive a ad b ba,bp⟩) with eq | lt
    · exact KP.mem_irrefl_d K a (eq ▸ ba)
    · exact KP.mem_irrefl_d K a ((od.mem ad).transitive b ba a lt)⟩
  obtain ⟨i,iγ,ia⟩ := lb.2 a ra
  obtain ⟨E,_,iE⟩ := gg.2.2 i iγ
  obtain ⟨a',ia',ex,_⟩ := ((hg i E).mp iE).2
  obtain rfl := lb.1.1.1.2 i a a' ia ia'
  obtain ⟨q,aq,hE⟩ := ex
  obtain rfl := ff.1.2 a p q ap aq
  exact (((hE x).mp (all i E iγ iE x xA)).2).elim (fun np => np B Bp) (fun no => no xp)



/-- Internal ordinal reduced well-foundedness, with independent domain
and ordinal range. Every internally coded nonempty family has a minimum
modulo the filter. -/
def ReducedWellFoundedOn (D η U : M.Domain) : Prop :=
  ∀ S, (∀ f, M.mem f S → M.IsSetFunctionFromTo J f D η) →
    (∃ f, M.mem f S) → ∃ f, M.mem f S ∧ ∀ g, M.mem g S → ¬ BelowMod U g f

private set_predicate KPrecomposition / kPrecomposition_m (D f g u) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x,y,u) ↔
    x ∈ D ∧ ∃ a, rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(a,y,g)⟫

/-- A Katětov map transfers internal well-foundedness even without
selecting any representatives of quotient classes. The set of composed
graphs is obtained directly by separation in a function space. -/
theorem push_reduced_wellfounded
    {D E η f W U : M.Domain} (ff : M.IsSetFunctionFromTo J f D E)
    (push : Fi_push_d J E f W U) (wf : ReducedWellFoundedOn z D η W) :
    ReducedWellFoundedOn z E η U := by
  intro S sf nonemptyS
  obtain ⟨P,hP⟩ := ZF.exists_functionSpace z J D η
  obtainₛ C,hC := ⟪u ∈ P | ∃ g ∈ S, KPrecomposition(D,f,g,u)⟫ using J
  have existsC (g : M.Domain) (gs : M.mem g S) :
      ∃ u, M.mem u C ∧ KPrecomposition (M := M) D f g u := by
    obtain ⟨u,uf,read⟩ := ZF.exists_compositionFunction z J ff (sf g gs)
    exact ⟨u,(hC u).mpr ⟨(hP u).mpr uf,g,gs,read⟩,read⟩
  obtain ⟨g,gs⟩ := nonemptyS
  obtain ⟨u,uc,_⟩ := existsC g gs
  obtain ⟨v,vc,vmin⟩ := wf C (fun v hv => (hP v).mp ((hC v).mp hv).1) ⟨u,uc⟩
  obtain ⟨_,g',g's,read⟩ := (hC v).mp vc
  refine ⟨g',g's,fun h hs ⟨A,AU,ha⟩ => ?_⟩
  obtain ⟨w,wc,wr⟩ := existsC h hs
  obtain ⟨_,B,BW,hB⟩ := (push A).mp AU
  refine vmin w wc ⟨B,BW,fun x hx => ?_⟩
  obtain ⟨a,aA,xa⟩ := (hB x).mp hx
  obtain ⟨y,t,ay,atg,yt⟩ := ha a aA
  have xd := ff.input_mem_of_pairMember xa
  exact ⟨y,t,(wr x y).mpr ⟨xd,a,xa,ay⟩,(read x t).mpr ⟨xd,a,xa,atg⟩,yt⟩

private set_predicate KPullRow / kPullRow_m (f g W i B) in M :=
  ⟪B ∈ W ∧ ∃ A, rd_entry0_sat_l(i,A,g) ∧ (∀ x, x ∈ B ↔ ∃ y ∈ A, rd_entry0_sat_l(x,y,f))⟫

/-- The preimages of a genuine internal family are assembled by uniqueness,
so a Katětov map also preserves the precise ordinal-indexed completeness. -/
theorem push_ordinal_complete
    {D E ν f W U : M.Domain} (ff : M.IsSetFunctionFromTo J f D E)
    (push : Fi_push_d J E f W U) (big : IsFilter_d (ℳ := M) D W)
    (complete : OrdComplete z ν W) :
    OrdComplete z ν U := by
  intro γ g γν gg
  obtainₛ h,hh,read := ⟪i ∈ γ ↦ B ∈ W | KPullRow(f,g,W,i,B)⟫ using J
  · intro i hi
    obtain ⟨A,AU,iA⟩ := gg.2.2 i hi
    obtain ⟨_,B,BW,pre⟩ := (push A).mp AU
    exact ⟨B,BW,A,iA,pre⟩
  · intro i _ B C hB hC
    obtain ⟨_,A,iA,preB⟩ := hB
    obtain ⟨_,A',iA',preC⟩ := hC
    obtain rfl := gg.1.2 i A A' iA iA'
    exact z.1.eq_of_same_members B C (fun x => (preB x).trans (preC x).symm)
  · intro _ _ _ hB
    exact hB.1
  obtain ⟨L,LW,all⟩ := complete γ h γν hh
  obtainₛ R,hR := ⟪y ∈ E | ∃ x ∈ L, rd_entry0_sat_l(x,y,f)⟫ using J
  have sub : M.MemberSubset R E := fun y yr => ((hR y).mp yr).1
  obtain ⟨B,pre⟩ := fe_pull_exists_l J z ff R
  have BW : M.mem B W := by
    refine big.2.2.1 L B LW (fun x xL => ?_)
      (fun x hx => ((pre x).mp hx).elim fun y hy => ff.input_mem_of_pairMember hy.2)
    obtain ⟨y,ye,xy⟩ := ff.2.2 x (big.1 L LW x xL)
    exact (pre x).mpr ⟨y,(hR y).mpr ⟨ye,x,xL,xy⟩,xy⟩
  refine ⟨R,(push R).mpr ⟨sub,B,BW,pre⟩,fun i A hi iA y yr => ?_⟩
  obtain ⟨_,x,xL,xy⟩ := (hR y).mp yr
  obtain ⟨C,_,iC⟩ := hh.2.2 i hi
  obtain ⟨_,A',iA',preC⟩ := ((read i C).mp iC).2
  obtain rfl := gg.1.2 i A A' iA iA'
  obtain ⟨y',y'A,xy'⟩ := (preC x).mp (all i C hi iC x xL)
  exact (ff.1.2 x y y' xy xy').symm ▸ y'A

set_predicate KHit / kHit_m (F σ a) in M :=
  ⟪∀ B ∈ σ, B ∈ F → a ∈ B⟫

private set_predicate KLeastOrDefault / kLeastOrDefault_m (δ F σ b a) in M :=
  ⟪(KHit(F,σ,a) ∧ ∀ t ∈ a, ¬ KHit(F,σ,t)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ ∀ t ∈ δ, ¬ KHit(F,σ,t))⟫

/-- Kunen's least-point map (Goldberg 3.4). Fineness is used only on
the cones of the filter members, and all choices of points are canonical. -/
theorem ordinal_filter_katetov
    {δ F Space W D₀ : M.Domain} (od : M.IsOrdinal δ)
    (fil : IsFilter_d (ℳ := M) δ F) (proper : Proper_d F)
    (big : IsFilter_d (ℳ := M) Space W) (D₀W : M.mem D₀ W)
    (hit : ∀ σ, M.mem σ D₀ → ∃ a, M.mem a δ ∧ KHit (M := M) F σ a)
    (fine : ∀ B, M.mem B F →
       ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :
    ∃ f, M.IsSetFunctionFromTo J f Space δ ∧
      ∀ B, M.mem B F → ∃ A, M.mem A W ∧ Fe_pull_d J f B A := by
  let K := ZF.modelsKP z
  obtain ⟨b,bδ⟩ := proper δ fil.2.1
  have total (σ : M.Domain) : ∃ a, M.mem a δ ∧ KLeastOrDefault (M := M) δ F σ b a := by
    obtainₛ A,hA := ⟪a ∈ δ | KHit(F,σ,a)⟫
    rcases Classical.em (∃ a, M.mem a A) with ha | no
    · obtain ⟨a,aA,min⟩ := od.least_eq_l z.1 (fun x hx => ((hA x).mp hx).1) ha
      obtain ⟨ad,ah⟩ := (hA a).mp aA
      refine ⟨a,ad,.inl ⟨ah,fun t ta ht => ?_⟩⟩
      rcases min t ((hA t).mpr ⟨od.transitive a ad t ta,ht⟩) with eq | lt
      · exact KP.mem_irrefl_d K a (eq ▸ ta)
      · exact KP.mem_irrefl_d K a ((od.mem ad).transitive t ta a lt)
    · exact ⟨b,bδ,.inr ⟨rfl,fun t td th => no ⟨t,(hA t).mpr ⟨td,th⟩⟩⟩⟩
  obtainₛ f,ff,hf := ⟪σ ∈ Space ↦ a ∈ δ | a ∈ δ ∧ KLeastOrDefault(δ,F,σ,b,a)⟫ using J
  · intro σ _ a b' ⟨aδ,ha⟩ ⟨b'δ,hb⟩
    rcases ha with ⟨ha,hmin⟩ | ⟨rfl,hn⟩ <;> rcases hb with ⟨hb,hmin'⟩ | ⟨rfl,hn'⟩
    · rcases od.compare_eq_l z.1 aδ b'δ with e | lt | gt
      · exact e
      · exact (hmin' a lt ha).elim
      · exact (hmin b' gt hb).elim
    · exact (hn' a aδ ha).elim
    · exact (hn b' b'δ hb).elim
    · rfl
  refine ⟨f,ff,fun B BF => ?_⟩
  obtain ⟨D,DW,cone⟩ := fine B BF
  obtain ⟨Y,YW,yd,yd₀⟩ := big.2.2.2 D D₀ DW D₀W
  obtain ⟨A,pre⟩ := fe_pull_exists_l J z ff B
  refine ⟨A,big.2.2.1 Y A YW (fun σ sy => ?_)
    (fun x hx => ((pre x).mp hx).elim fun y hy => ff.input_mem_of_pairMember hy.2),pre⟩
  obtain ⟨a,_,sa⟩ := ff.2.2 σ (big.1 Y YW σ sy)
  rcases ((hf σ a).mp sa).2.2 with ⟨ah,_⟩ | ⟨_,no⟩
  · exact (pre σ).mpr ⟨a,ah B (cone σ (yd σ sy)) BF,sa⟩
  · obtain ⟨t,td,th⟩ := hit σ (yd₀ σ sy)
    exact (no t td th).elim

/-- The extension part of Goldberg 3.6. The source fine ultrafilter
and its concentration hypothesis are precise inputs; the output is
an actual ultrafilter extending F, with completeness and internal
reduced well-foundedness preserved. No wellordering of the set of
all complete ultrafilters is asserted here. -/
theorem ordinal_filter_wellfounded_extension
    {δ ε ν η F Space W D₀ : M.Domain}
    (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε)
    (fil : IsFilter_d (ℳ := M) δ F) (proper : Proper_d F)
    (complete : OrdComplete z ε F)
    (big : Maximal_d (ℳ := M) Space W) (bigComplete : OrdComplete z ν W)
    (wf : ReducedWellFoundedOn z Space η W) (D₀W : M.mem D₀ W)
    (small : ∀ σ, M.mem σ D₀ → ∃ P, M.IsPowerSetOf P σ ∧
      ¬ M.CardinalLessOrEqual J ε P)
    (fine : ∀ B, M.mem B F →
       ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :
    ∃ U, M.MemberSubset F U ∧ Maximal_d (ℳ := M) δ U ∧
      OrdComplete z ν U ∧ ReducedWellFoundedOn z δ η U := by
  have hit (σ : M.Domain) (hs : M.mem σ D₀) :
      ∃ a, M.mem a δ ∧ KHit (M := M) F σ a := by
    obtain ⟨P,pow,no⟩ := small σ hs
    obtainₛ T,hT := ⟪B ∈ σ | B ∈ F⟫
    obtainₛ Q,hQ := ⟪𝒫(T)⟫
    have qP : M.MemberSubset Q P := fun A AQ =>
      (pow A).mpr fun x hx => ((hT x).mp ((hQ A).mp AQ x hx)).1
    have noQ : ¬ M.CardinalLessOrEqual J ε Q := by
      rintro ⟨g,gi⟩
      obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J qP
      exact no (ZF.exists_compositionInjection z J gi hi)
    obtain ⟨A,AF,sub⟩ := ordinal_filter_small_family_intersection z od oe fil complete
      (fun B BT => ((hT B).mp BT).2) hQ noQ
    obtain ⟨a,aA⟩ := proper A AF
    exact ⟨a,fil.1 A AF a aA,fun B BS BF => sub B ((hT B).mpr ⟨BS,BF⟩) a aA⟩
  obtain ⟨f,ff,pull⟩ := ordinal_filter_katetov z od fil proper big.1 D₀W hit fine
  obtain ⟨U,push,u⟩ := fi_push_ultra_l J z ff big
  refine ⟨U,fun B BF => (push B).mpr ?_,u,
    push_ordinal_complete z ff push big.1 bigComplete,push_reduced_wellfounded z ff push wf⟩
  obtain ⟨A,AW,pre⟩ := pull B BF
  exact ⟨fil.1 B BF,A,AW,pre⟩

/-- Maximality identifies the extension with the given measurable
ultrafilter. Thus a fine well-founded source upgrades this very
ultrafilter to ordinal-reduced well-foundedness and yields a genuine
normal measure, with no new completeness assumption on the pushforward. -/
theorem normal_measure_of_measurable_and_fine_source
    {ω δ ν F Space W D₀ : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal J ω δ) (ultra : Maximal_d (ℳ := M) δ F)
    (complete : OrdComplete z δ F) (free : Nonprincipal δ F)
    (big : Maximal_d (ℳ := M) Space W) (bigComplete : OrdComplete z ν W)
    (wf : ReducedWellFoundedOn z Space δ W) (D₀W : M.mem D₀ W)
    (small : ∀ σ, M.mem σ D₀ → ∃ P, M.IsPowerSetOf P σ ∧
      ¬ M.CardinalLessOrEqual J δ P)
    (fine : ∀ B, M.mem B F →
       ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :
    M.IsRegularCardinal J δ ∧ ∃ U, Maximal_d (ℳ := M) δ U ∧
      OrdNormal z δ U ∧
      (∀ C, YesMetaZFC.SetTheory.Ideal.Oc_club_d δ C → M.mem C U) := by
  obtain ⟨V,sub,vultra,_,vwf⟩ := ordinal_filter_wellfounded_extension z
    inf.1.1 inf.1.1 ultra.1 ultra.2.1 complete big bigComplete wf D₀W small fine
  have eq := z.1.eq_of_same_members V F
    (fun A => ⟨ultra.2.2 V vultra.1 vultra.2.1 sub A,sub A⟩)
  exact wellfounded_measurable_normal_measure z hw inf ultra complete free
    (show OrdReducedWellFounded z δ F from eq ▸ vwf)

end Goldberg.Internal
#print axioms Goldberg.Internal.ordinal_filter_small_family_intersection
#print axioms Goldberg.Internal.push_reduced_wellfounded
#print axioms Goldberg.Internal.push_ordinal_complete
#print axioms Goldberg.Internal.ordinal_filter_katetov
#print axioms Goldberg.Internal.ordinal_filter_wellfounded_extension
#print axioms Goldberg.Internal.normal_measure_of_measurable_and_fine_source
