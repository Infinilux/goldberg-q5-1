import Goldberg.FixedSamples
import Goldberg.Q52AtomicReflection

/-! Fixed-point basis on a prescribed cofinality stratum. This uses
ordinary closure points of the ordinal graph, not the assumption that
the entire fixed-point set is an ordinary club. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate CofinalRead / cofinalRead_m (θ a f) in M :=
  ⟪∀ b ∈ a, ∃ i ∈ θ, ∃ t ∈ a, rd_entry0_sat_l(i,t,f) ∧ b ∈ t⟫

theorem cofinalRead_bdd {n : Nat} (θ a f : Term n) :
    Formula.IsDelta0 (cofinalRead_m θ a f) :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

set_predicate IncreasingRead / increasingRead_m (θ a f) in M :=
  ⟪∀ i ∈ θ, ∀ k ∈ θ, i ∈ k → ∀ t ∈ a, ∀ y ∈ a,
    rd_entry0_sat_l(i,t,f) → rd_entry0_sat_l(k,y,f) → t ∈ y⟫

theorem increasingRead_bdd {n : Nat} (θ a f : Term n) :
    Formula.IsDelta0 (increasingRead_m θ a f) :=
 .forallMem _ (.forallMem _ (.imp (.mem ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))

/-- If an actual elementary rank graph fixes θ, it is continuous at
any ordinary closure point a of cofinality θ. No surjectivity on θ is
assumed: j″θ is cofinal because j is nondecreasing on ordinals. -/
theorem smap_fixes_closure_point_of_fixed_cofinality
    {ω δ θ a ρ V c R j : M.Domain}
    (hw : M.IsOmega ω)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j)
    (aδ : M.mem a δ) (cf : M.IsCofinality J θ a)
    (closed : ∀ b y, M.mem b a → Rd_entry_d b y j → M.mem y a) :
    Rd_entry_d a a j := by
  let K := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have dV := map.1.1.input_mem_of_pairMember ed
  have aV := tr δ dV a aδ
  have tV := map.1.1.input_mem_of_pairMember et
  obtain ⟨a',_,ea⟩ := map.1.1.2.2 a aV
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  have oa := fc.isLimitOrdinal.1
  have ot := cf.isCardinal.1
  have tl := (cf.isRegularCardinal z J).isLimitOrdinal
  have ff := fc.isSetFunctionFromTo
  obtain ⟨T,TV,aT,tT⟩ := v_joint_bound_l J rk aV tV
  have fV := v_relation_mem_l J rk lim TV (F := f) (fun q hq => by
    obtain ⟨i,t,pair⟩ := ff.1.1 q hq
    have it : M.PairMember J i t f := ⟨q,pair,hq⟩
    exact ⟨i,tT i (ff.input_mem_of_pairMember it),t,aT t (ff.output_mem_of_pairMember it),pair⟩)
  obtain ⟨g,_,eg⟩ := map.1.1.2.2 f fV
  have gg := fn0_function_l K ((map.function_l z hw tr tr src src et ea eg).mp (fn0_of_function_l K ff))
  obtainₛ S,sr := ⟪ranₛ(f)⟫ via ff
  have co : CofinalRead (M := M) θ a f := by
    intro b ba
    obtain ⟨t,ts,bt⟩ := ((fc.range_isCofinalSubset z.1 sr).2.2 b).mp ba
    obtain ⟨i,it⟩ := (sr t).mp ts
    exact ⟨i,ff.input_mem_of_pairMember it,t,ff.output_mem_of_pairMember it,it,bt⟩
  have inc : IncreasingRead (M := M) θ a f :=
    fun i hi k hk ik t _ y _ it ky => fc.isIncreasing.2 i hi k hk ik t y it ky
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have moveC := bd _ (cofinalRead_bdd (.bound 0) (.bound 1) (.bound 2)) (by decide)
    (triple M θ a f) (triple M θ a' g) (Fin.cases et (Fin.cases ea (Fin.cases eg (fun i => Fin.elim0 i))))
  have moveI := bd _ (increasingRead_bdd (.bound 0) (.bound 1) (.bound 2)) (by decide)
    (triple M θ a f) (triple M θ a' g) (Fin.cases et (Fin.cases ea (Fin.cases eg (fun i => Fin.elim0 i))))
  rw [cofinalRead_sat_l z.1,cofinalRead_sat_l z.1] at moveC
  rw [increasingRead_sat_l z.1,increasingRead_sat_l z.1] at moveI
  have gc := moveC.mp co
  have gi := moveI.mp inc
  have o' := map.ordinal_l z hw tr tr src src ea oa
  have eq : a' = a := by
    apply z.1.eq_of_same_members a' a
    intro y
    refine ⟨fun ya' => ?_,fun ya => map.ordinal_le_l z hw tr tr src src ea oa y ya⟩
    obtain ⟨i,it,t,ta',it',yt⟩ := gc y ya'
    obtain ⟨k,kt,ik⟩ := tl.2.2 i it
    obtain ⟨k',_,ek⟩ := map.1.1.2.2 k (tr θ tV k kt)
    have kt' := (map.member_l J z hw src src ek et).mp kt
    have ik' := map.ordinal_le_l z hw tr tr src src ek (ot.mem kt) i ik
    obtain ⟨b,ba,kb⟩ := ff.2.2 k kt
    obtain ⟨b',_,eb⟩ := map.1.1.2.2 b (tr a aV b ba)
    have b'a := closed b b' ba eb
    have kb' := (map.entry_l z hw tr tr src src ek eb eg).mp kb
    have b'a' := gg.output_mem_of_pairMember kb'
    have tb' := gi i it k' kt' ik' t ta' b' b'a' it' kb'
    exact oa.transitive b' b'a y ((o'.mem b'a').transitive t tb' y yt)
  exact eq ▸ ea

/-- The pointwise fixed portion of Eθ contains a *single ordinary club*
trace, for every genuine rank self-map fixing both θ and δ. -/
theorem smap_fixed_stratum_on_ordinary_club
    {ω δ θ ρ V c R j : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j) :
    ∃ C, Oc_club_d δ C ∧ ∀ a, M.mem a C → M.IsCofinality J θ a → Rd_entry_d a a j := by
  let K := ZF.modelsKP z
  let tr := v_transitive_l J rk
  have dV := map.1.1.input_mem_of_pairMember ed
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  obtain ⟨r,_,fr,rd⟩ := graph_restriction_mem_rank z rk lim dV dV (tr δ dV)
    (fn0_of_function_l K map.1.1) (graph_maps_members bd ed)
  obtain ⟨C,cl,cr⟩ := oc_fn_club_l J z hw wδ reg fr
  refine ⟨C,cl,fun a ac cf => ?_⟩
  have aδ := cl.1.1 a ac
  apply smap_fixes_closure_point_of_fixed_cofinality z hw rk lim src map ed et aδ cf
  intro b y ba edge
  exact ((cr a).mp ac).2.2 b y ba ((rd b y).mpr ⟨reg.isCardinal.1.transitive a aδ b ba,edge⟩)


/-- The reusable portion of Q5.1's fixed-point quotient argument. The
event space need not consist of countable subsets: it suffices that one
actual filter member consists of points individually fixed by the graph. -/
theorem quotient_members_fixed_of_filter_large_fixed_points
    {ω X F P Q ρ V c R j K₀ : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J ρ V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (fil : IsFilter_d (ℳ := M) X F)
    (quot : FilterQuotient (M := M) P F Q)
    (pe : Rd_entry_d P P j) (fe : Rd_entry_d F F j) (qe : Rd_entry_d Q Q j)
    (KF : M.mem K₀ F) (fixed : ∀ a, M.mem a K₀ → Rd_entry_d a a j) :
    ∀ q, M.mem q Q → Rd_entry_d q q j := by
  let tr := v_transitive_l J rk
  have bounded : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  intro q hq
  obtain ⟨A,hA,cls⟩ := (quot q).mp hq
  obtain ⟨A',_,ae⟩ := map.1.1.2.2 A (tr P (map.1.1.input_mem_of_pairMember pe) A hA)
  obtain ⟨q',_,qedge⟩ := map.1.1.2.2 q (tr Q (map.1.1.input_mem_of_pairMember qe) q hq)
  have cl := bounded (boundedClass_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (boundedClass_bdd ..) (by decide) (quadruple M P F A q) (quadruple M P F A' q')
    (Fin.cases pe (Fin.cases fe (Fin.cases ae (Fin.cases qedge (fun i => Fin.elim0 i)))))
  rw [boundedClass_sat,boundedClass_sat] at cl
  have cls' := boundedClass_iff.mp (cl.mp (boundedClass_iff.mpr cls))
  have equiv : Same M F A A' := ⟨K₀,KF,fun x hx =>
    map.member_l J z hw src src (fixed x hx) ae⟩
  have eq := z.1.eq_of_same_members q q' (fun B => (cls B).trans ((and_congr_right fun _ =>
    ⟨fun h => compose fil (turn equiv) h,fun h => compose fil equiv h⟩).trans (cls' B).symm))
  exact eq.symm ▸ qedge

/-- Any ordinary-club trace filter on Eθ has pointwise fixed quotient
members when the graph fixes the defining parameters. Parameter fixation
is stated here as an input, not silently inferred from arbitrary rank
Berkeley self-maps. -/
theorem cofinality_slice_quotient_fixed
    {ω δ θ X F P Q ρ V c R j : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j)
    (fil : IsFilter_d (ℳ := M) X F)
    (stratum : ∀ a, M.mem a X ↔ M.mem a δ ∧ M.IsCofinality J θ a)
    (base : ∀ C K, Oc_club_d δ C →
      (∀ a, M.mem a K ↔ M.mem a X ∧ M.mem a C) → M.mem K F)
    (quot : FilterQuotient (M := M) P F Q)
    (pe : Rd_entry_d P P j) (fe : Rd_entry_d F F j) (qe : Rd_entry_d Q Q j) :
    ∀ q, M.mem q Q → Rd_entry_d q q j := by
  obtain ⟨C,cl,fix⟩ := smap_fixed_stratum_on_ordinary_club z hw wδ reg rk lim src map ed et
  obtainₛ K₀,kr := ⟪a ∈ X | a ∈ C⟫
  exact quotient_members_fixed_of_filter_large_fixed_points z hw rk src map fil quot pe fe qe
    (base C K₀ cl kr) (fun a ak => fix a ((kr a).mp ak).2 ((stratum a).mp ((kr a).mp ak).1).2)

#print axioms quotient_members_fixed_of_filter_large_fixed_points
#print axioms cofinality_slice_quotient_fixed

#print axioms smap_fixes_closure_point_of_fixed_cofinality
#print axioms smap_fixed_stratum_on_ordinary_club
end Goldberg.Internal
