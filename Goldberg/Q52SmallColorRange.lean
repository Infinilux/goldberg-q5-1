import Goldberg.Q52SparseSampleCompleteness
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! Tail-closed actual quotients have Hartogs number below λ, a stronger
bound than below a common rank. At the fully complete sample filter this
bounds all bounded color ranges on an actual ω-club by <λ. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate HartogsOutputPreimage / hartogsOutputPreimage_m (k y f) in M :=
  ⟪∃ i ∈ k, rd_entry0_sat_l(i,y,f)⟫

/-- A set which is full under a rank-Berkeley witness admits no internal
injection from that witness's critical ordinal. The domain and the range
are bounded by the actual chosen limit rank, so this excludes *all* such
injections, not just a graph supplied before choosing the witness. -/
theorem tailClosed_no_injection_from_some_below {ω lam A : M.Domain}
    (hw : M.IsOmega ω) (wlam : M.mem ω lam) (ol : M.IsOrdinal lam)
    (tail : TailClosedRankBerkeley J ω lam A) :
    ∃ k, M.mem k lam ∧ M.IsOrdinal k ∧ ¬ M.CardinalLessOrEqual J k A := by
  obtain ⟨ζ,oz,tail⟩ := tail
  obtain ⟨α,V,hV,lV,aV,_,lV',ζV⟩ :=
    limit_rank_for_parameters z (A := A) (ρ := lam) (lam := lam) (ζ := ζ)
  have ζα := ZF.v_ordinal_height_l z hV oz ζV
  have lα := ZF.v_ordinal_height_l z hV ol lV'
  obtain ⟨c,R,e,A',k,k',src,map,ae,full,_,kl,ke,jump,ok,fixed⟩ := tail ω wlam α V ζα lα lV hV aV
  refine ⟨k,kl,ok,?_⟩
  rintro ⟨f,fi⟩
  have tr := v_transitive_l J hV
  have kV := tr lam lV' k kl
  obtain ⟨B,bV,kB,aB⟩ := v_joint_bound_l J hV kV aV
  have fV : M.mem f V := v_relation_mem_l J hV lV bV (F := f) (fun p hp => by
    obtain ⟨i,y,pr⟩ := fi.1.1.1 p hp
    have iy : M.PairMember J i y f := ⟨p,pr,hp⟩
    exact ⟨i,kB i (fi.1.input_mem_of_pairMember iy),y,aB y (fi.1.output_mem_of_pairMember iy),pr⟩)
  obtain ⟨f',_,fe⟩ := map.1.1.2.2 f fV
  have bd : GraphDelta0 e := graphDelta0_of_smap z hw tr tr src src map
  have t := bd (co_inj0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (co_inj0_delta_l ..) (by decide)
    (triple M k A f) (triple M k' A' f') (Fin.cases ke (Fin.cases ae (Fin.cases fe (fun i => Fin.elim0 i))))
  rw [co_inj0_sat_l z.1,co_inj0_sat_l z.1] at t
  have fj := (co_inj0_iff_l (ZF.modelsKP z)).mp (t.mp ((co_inj0_iff_l (ZF.modelsKP z)).mpr fi))
  obtain ⟨y',y'A',ky'⟩ := fj.1.2.2 k jump
  obtain ⟨y,_,ye⟩ := full y' y'A'
  have pr := bd (hartogsOutputPreimage_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (.existsMem _ (rd_entry0_delta_l ..)) (by decide)
    (triple M k y f) (triple M k' y' f') (Fin.cases ke (Fin.cases ye (Fin.cases fe (fun i => Fin.elim0 i))))
  rw [hartogsOutputPreimage_sat_l z.1,hartogsOutputPreimage_sat_l z.1] at pr
  obtain ⟨i,ik,iy⟩ := pr.mpr ⟨k,jump,ky'⟩
  have iy' := (map.entry_l z hw tr tr src src (fixed i ik) ye fe).mp iy
  exact KP.mem_irrefl_d (ZF.modelsKP z) k ((fj.2 i k y' iy' ky') ▸ ik)

/-- In particular its actual Hartogs number, not just its Scott rank,
is strictly below the original rank-Berkeley cardinal. -/
theorem tailClosed_hartogs_below {ω lam A : M.Domain}
    (hw : M.IsOmega ω) (wlam : M.mem ω lam) (ol : M.IsOrdinal lam)
    (tail : TailClosedRankBerkeley J ω lam A) :
    ∃ h, M.IsHartogsNumber J h A ∧ M.mem h lam := by
  obtain ⟨k,kl,ok,no⟩ := tailClosed_no_injection_from_some_below z hw wlam ol tail
  obtain ⟨h,hart⟩ := ZF.exists_hartogsNumber z J A
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) hart.1 ok with eq | lt | gt
  · exact ⟨h,hart,eq.symm ▸ kl⟩
  · exact ⟨h,hart,ol.transitive k kl h lt⟩
  · exact (no ((hart.2 k ok).mp gt)).elim

/-- The actual sample quotient has Hartogs number below λ at every
regular δ above ω. No eventual-large-cardinal threshold is used. -/
theorem quotient_hartogs_below_rankBerkeley {ω lam δ P F Q : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (quot : ExactQuotient J ω δ P F Q) :
    ∃ h, M.IsHartogsNumber J h Q ∧ M.mem h lam := by
  obtain ⟨ρ,T,typ,_⟩ := scottType_exists J z Q
  exact tailClosed_hartogs_below z hw rb.2.1 rb.1
    (quotientScott_tailClosed z hw rb wd reg quot typ).1

/-- In fact all regular cardinals at or above the original λ have the
stronger ω-club omission property, not merely the eventually-large ones. -/
theorem omegaClubJonsson_above_rankBerkeley {ω lam δ : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ld : M.MemberSubset lam δ) (reg : M.IsRegularCardinal J δ) :
    OmegaClubJonsson z ω δ := by
  intro X S F p f fn
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtain ⟨Q,hq⟩ := filterQuotient_exists z P F
  have wd := ld ω rb.2.1
  obtain ⟨h,hart,hl⟩ := quotient_hartogs_below_rankBerkeley z hw rb wd reg
    ⟨X,S,(presented_iff J).mpr p,pow,hq⟩
  apply omegaClub_avoids_color_of_small_quotient z hw wd reg p pow hq fn
  rintro ⟨g,gi⟩
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection z J (reg.1.1.transitive h (ld h hl))
  exact hart.not_cardinalLessOrEqual (ZF.modelsKP z) (ZF.exists_compositionInjection z J ii gi)

private set_predicate SamplePositiveColor / samplePositiveColor_m (F f i) in M :=
  ⟪∀ K ∈ F, ∃ x ∈ K, rd_entry0_sat_l(x,i,f)⟫
private set_predicate SampleFiberClass / sampleFiberClass_m (X P F f i q) in M :=
  ⟪∃ A ∈ P, (∀ x, x ∈ A ↔ x ∈ X ∧ rd_entry0_sat_l(x,i,f)) ∧ ClassOf(P,F,A,q)⟫

/-- All non-null color fibers give an injective *actual* family of
quotient classes. This works for any color ordinal. -/
theorem positive_sample_colors_inject_into_quotient
    {X F P Q η f : M.Domain} (fil : IsFilter_d (ℳ := M) X F)
    (pow : M.IsPowerSetOf P X) (quot : FilterQuotient (M := M) P F Q)
    (fn : M.IsSetFunctionFromTo J f X η) :
    ∃ T g, (∀ i, M.mem i T ↔ M.mem i η ∧ SamplePositiveColor (M := M) F f i) ∧
      M.IsSetInjectionFromTo J g T Q := by
  obtainₛ T,hT := ⟪i ∈ η | SamplePositiveColor(F,f,i)⟫ using J
  obtainₛ g,gf,hr := ⟪i ∈ T ↦ q ∈ Q | q ∈ Q ∧ SampleFiberClass(X,P,F,f,i,q)⟫ using J
  · intro i _
    obtainₛ A,hA := ⟪x ∈ X | rd_entry0_sat_l(x,i,f)⟫ using J
    have AP := (pow A).mpr (fun x xa => ((hA x).mp xa).1)
    obtainₛ q,hq := ⟪B ∈ P | Equivalent(F,A,B)⟫
    exact ⟨q,(quot q).mpr ⟨A,AP,hq⟩,A,AP,hA,hq⟩
  · intro i _ q r hq hr
    obtain ⟨_,A,_,ha,qa⟩ := hq
    obtain ⟨_,B,_,hb,rb⟩ := hr
    obtain rfl := z.1.eq_of_same_members A B (fun x => (ha x).trans (hb x).symm)
    exact z.1.eq_of_same_members q r (fun x => (qa x).trans (rb x).symm)
  refine ⟨T,g,hT,gf,fun i j q iq jq => ?_⟩
  obtain ⟨_,A,AP,ha,qa⟩ := ((hr i q).mp iq).2
  obtain ⟨_,B,_,hb,qb⟩ := ((hr j q).mp jq).2
  have aq := (qa A).mpr ⟨AP,X,fil.2.1,fun _ _ => Iff.rfl⟩
  obtain ⟨L,LF,agree⟩ := ((qb A).mp aq).2
  obtain ⟨x,xL,xi⟩ := ((hT i).mp (gf.input_mem_of_pairMember iq)).2 L LF
  have xa := (ha x).mpr ⟨fil.1 L LF x xL,xi⟩
  have xb := (agree x xL).mpr xa
  exact fn.1.2 x i j xi ((hb x).mp xb).2

/-- The true increasing order type of the positive color set is below
any Hartogs bound of the quotient. No selection of representatives is
needed in the proof. -/
theorem positive_sample_colors_orderType_below_hartogs
    {X F P Q η f H : M.Domain} (fil : IsFilter_d (ℳ := M) X F)
    (pow : M.IsPowerSetOf P X) (quot : FilterQuotient (M := M) P F Q)
    (oη : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J f X η)
    (hart : M.IsHartogsNumber J H Q) :
    ∃ T τ, M.mem τ H ∧ M.IsOrdinal τ ∧ M.Equinumerous J T τ ∧
      ∀ i, M.mem i T ↔ M.mem i η ∧ SamplePositiveColor (M := M) F f i := by
  obtain ⟨T,g,spec,gi⟩ := positive_sample_colors_inject_into_quotient z fil pow quot fn
  have sub : M.MemberSubset T η := fun x xt => ((spec x).mp xt).1
  obtain ⟨τ,r,rank⟩ := or_subset_rank_l J z oη sub
  have eq : M.Equinumerous J T τ := ⟨r,rank.2.1⟩
  obtain ⟨r',rb⟩ := ZF.exists_inverseBijection z J rank.2.1
  obtain ⟨s,si⟩ := ZF.exists_compositionInjection z J rb.1 gi
  exact ⟨T,τ,(hart.2 τ rank.1).mpr ⟨s,si⟩,rank.1,eq,spec⟩

private set_predicate SafeSampleColor / safeSampleColor_m (X T f i B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ X ∧ (i ∈ T ∨ ¬ rd_entry0_sat_l(x,i,f))⟫

/-- At a fully complete sample filter, all null color fibers of an
actual coloring into a smaller ordinal can be eliminated by one actual
ω-club. The set of remaining colors has a cardinal bound strictly below
λ, and is itself an actual subset of the given color ordinal. -/
theorem small_color_range_of_complete_sample_filter
    {ω lam μ X S F η f : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (wμ : M.mem ω μ)
    (reg : M.IsRegularCardinal J μ) (p : Presentation J ω μ X S F)
    (full : OrdComplete z μ F) (ημ : M.mem η μ)
    (fn : M.IsSetFunctionFromTo J f X η) :
    ∃ τ T C, M.mem τ lam ∧ M.MemberSubset T η ∧ M.Equinumerous J T τ ∧ OmegaClub J ω μ C ∧
      ∀ x i, M.mem x X → M.MemberSubset x C → M.PairMember J x i f → M.mem i T := by
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtain ⟨Q,hq⟩ := filterQuotient_exists z P F
  obtain ⟨H,hart,Hl⟩ := quotient_hartogs_below_rankBerkeley z hw rb wμ reg
    ⟨X,S,(presented_iff J).mpr p,pow,hq⟩
  obtain ⟨T,τ,τH,oτ,eq,spec⟩ := positive_sample_colors_orderType_below_hartogs
    z p.filter pow hq (reg.1.1.mem ημ) fn hart
  have tη : M.MemberSubset T η := fun i hi => ((spec i).mp hi).1
  have safe (i : M.Domain) (iη : M.mem i η) : ∃ B, SafeSampleColor (M := M) X T f i B ∧ M.mem B F := by
    obtainₛ B,hB := ⟪x ∈ X | i ∈ T ∨ ¬ rd_entry0_sat_l(x,i,f)⟫ using J
    refine ⟨B,hB,?_⟩
    have bX : M.MemberSubset B X := fun x hx => ((hB x).mp hx).1
    by_cases it : M.mem i T
    · exact p.filter.2.2.1 X B p.filter.2.1 (fun x xx => (hB x).mpr ⟨xx,.inl it⟩) bX
    · have notpos : ¬ SamplePositiveColor (M := M) F f i := fun q => it ((spec i).mpr ⟨iη,q⟩)
      have failure : ∃ L, M.mem L F ∧ ¬ ∃ x, M.mem x L ∧ M.PairMember J x i f := by
        apply Classical.byContradiction
        intro no
        apply notpos
        intro L LF
        apply Classical.byContradiction
        exact fun bad => no ⟨L,LF,bad⟩
      obtain ⟨L,LF,no⟩ := failure
      exact p.filter.2.2.1 L B LF (fun x xl => (hB x).mpr
        ⟨p.filter.1 L LF x xl,.inr (fun xi => no ⟨x,xl,xi⟩)⟩) bX
  obtainₛ g,gf,gr := ⟪i ∈ η ↦ B ∈ F | B ∈ F ∧ SafeSampleColor(X,T,f,i,B)⟫ using J
  · intro i iη
    obtain ⟨B,hB,BF⟩ := safe i iη
    exact ⟨B,BF,hB⟩
  · intro i _ A B hA hB
    exact z.1.eq_of_same_members A B (fun x => (hA.2 x).trans (hB.2 x).symm)
  obtain ⟨L,LF,all⟩ := full η g ημ gf
  obtain ⟨C,hc,into⟩ := presentation_basis_cofinal z hw wμ reg p LF
  refine ⟨τ,T,C,rb.1.transitive H Hl τ τH,tη,eq,hc,fun x i xX xC xi => ?_⟩
  have iη := fn.output_mem_of_pairMember xi
  obtain ⟨B,_,iB⟩ := gf.2.2 i iη
  have xB := all i B iη iB x (into x xX xC)
  exact ((((gr i B).mp iB).2.2 x).mp xB).2.resolve_right (fun bad => bad xi)

/-- For unboundedly many high regular μ, every actual coloring of its
countably infinite subsets into any ordinal smaller than μ has a range
of cardinality strictly below λ on one actual ω-club. -/
theorem rankBerkeley_unbounded_small_omegaClub_color_ranges
    {ω lam b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) :
    ∃ μ X S F, M.mem b μ ∧ M.mem lam μ ∧ M.IsRegularCardinal J μ ∧ Presentation J ω μ X S F ∧
      ∀ η f, M.mem η μ → M.IsSetFunctionFromTo J f X η →
        ∃ τ T C, M.mem τ lam ∧ M.MemberSubset T η ∧ M.Equinumerous J T τ ∧ OmegaClub J ω μ C ∧
          ∀ x i, M.mem x X → M.MemberSubset x C → M.PairMember J x i f → M.mem i T := by
  obtain ⟨μ,X,S,F,bμ,lμ,wμ,reg,p,_,_,_,full⟩ := rankBerkeley_unbounded_complete_sample_filter z hw rb ob
  exact ⟨μ,X,S,F,bμ,lμ,reg,p,fun η f h hf =>
    small_color_range_of_complete_sample_filter z hw rb wμ reg p full h hf⟩

#print axioms positive_sample_colors_inject_into_quotient
#print axioms positive_sample_colors_orderType_below_hartogs
#print axioms small_color_range_of_complete_sample_filter
#print axioms rankBerkeley_unbounded_small_omegaClub_color_ranges

#print axioms tailClosed_no_injection_from_some_below
#print axioms tailClosed_hartogs_below
#print axioms quotient_hartogs_below_rankBerkeley
#print axioms omegaClubJonsson_above_rankBerkeley

end Goldberg.Internal
