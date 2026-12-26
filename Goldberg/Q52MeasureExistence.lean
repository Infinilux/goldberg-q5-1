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

end Goldberg.Internal
#print axioms Goldberg.Internal.ordinal_filter_small_family_intersection
