import Goldberg.Q52SparseSampleCompleteness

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

#print axioms tailClosed_no_injection_from_some_below
#print axioms tailClosed_hartogs_below
#print axioms quotient_hartogs_below_rankBerkeley
#print axioms omegaClubJonsson_above_rankBerkeley

end Goldberg.Internal
