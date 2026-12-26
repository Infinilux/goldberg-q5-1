import Goldberg.MahloReduction
import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Ideal.StationaryFilter

/-! Ordinary stationary reflection under ZF.  All clubs, maps, and cofinal
sequences here are sets of the given model.  These lemmas concern the ordinary
club filter on an ordinal, not the Q5.1 filter on its countable subsets.

For a regular θ the full cofinality stratum Eθ reflects at a limit α exactly
when θ < cf(α). Thus the full strata form a *chain*, not an antichain, for
the reflection calculation in Goldberg §4. Atomicity/antichain bounds do not
on their own establish stationarity of the regulars. -/

set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The ZF version of the regular-length cofinal-sequence calculation uses
cofinality invariance for monotone cofinal maps, not an instance of choice. -/
theorem cf_of_regular_increasing_sequence {θ α f : M.Domain}
    (rt : M.IsRegularCardinal J θ) (c : M.IsCofinalOrdinalSequence J f θ α) :
    M.IsCofinality J θ α := by
  have nd : M.IsCofinalNondecreasingOrdinalSequence J f θ α :=
    ⟨c.1, ⟨c.2.1.1, fun a ha b hb ab v w av bw =>
      .inr (c.2.1.2 a ha b hb ab v w av bw)⟩, c.2.2⟩
  obtain ⟨μ, hμ⟩ := ZF.cofinality_exists_l J z c.1
  exact (nd.cofinality_eq_lengthCofinality z J rt hμ).symm ▸ hμ

/-- Every ordinary club in an ordinal of cofinality κ meets Eθ when θ is
regular and θ < κ, even if the ambient ordinal is singular. -/
theorem club_hits_smaller_cofinality {θ κ α C : M.Domain}
    (rt : M.IsRegularCardinal J θ) (cf : M.IsCofinality J κ α)
    (lt : M.mem θ κ) (club : Oc_club_d α C) :
    ∃ b, M.mem b C ∧ M.IsCofinality J θ b := by
  obtain ⟨f,fc,norm,select⟩ := ZF.cf_normal_cofinal_l J z cf club.1.1 club.2
  obtain ⟨b,_,tb⟩ := fc.isSetFunctionFromTo.2.2 θ lt
  obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J fc norm rt.isLimitOrdinal tb
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  have sub := oc_normal_range_subset_l J z fc norm rr club.1 select
  exact ⟨b, sub b ((rr b).mpr ⟨θ,tb⟩), cf_of_regular_increasing_sequence z rt pc⟩

/-- If cf(α)=κ, above any given bound there is one ordinary club all of whose
limit members admit a cofinal sequence of length strictly below κ. Nonlimit
indices in a normal κ-sequence are deliberately sent to successors. -/
theorem club_of_short_cofinalities_above {κ α b : M.Domain}
    (cf : M.IsCofinality J κ α) (bα : M.mem b α) :
    ∃ C, Oc_club_d α C ∧ ∀ y, M.mem y C → M.mem b y ∧
      (M.IsLimitOrdinal y → ∃ i, M.mem i κ ∧ M.HasCofinalOrdinalSequence J i y) := by
  let kp := ZF.modelsKP z
  obtain ⟨g,gc⟩ := cf.hasCofinalSequence
  have lim := gc.isLimitOrdinal
  obtain ⟨D, dc, dr⟩ := oc_tail_club_l kp lim bα
  obtainₛ S,sr := ⟪y ∈ D | ¬ Formula.satisfies_isLimitOrdinal_iff(y)⟫ using J
  have sx y (ys : M.mem y S) := (sr y).mp ys
  have un (x : M.Domain) (xα : M.mem x α) : ∃ y, M.mem y S ∧ M.mem x y := by
    obtain ⟨q,qd,xq⟩ := dc.2 x xα
    have qα := dc.1.1 q qd
    obtainₛ t,st := ⟪succₛ(q)⟫
    obtain ⟨k,kα,qk⟩ := lim.2.2 q qα
    have tα : M.mem t α := ordinal_down_l kp (KP.successor_isOrdinal kp (lim.1.mem qα) st) lim.1
      (fun a at' => ((st a).mp at').elim ((lim.1.mem kα).transitive q qk a)
        (fun e => (z.1.eq_of_same_members a q e).symm ▸ qk)) kα
    have qt := st.predecessor_mem
    have nonlim : ¬ M.IsLimitOrdinal t := by
      intro tl
      obtain ⟨v, vt, qv⟩ := tl.2.2 q qt
      rcases (st v).mp vt with vq | e
      · exact KP.mem_irrefl_d kp q ((lim.1.mem qα).transitive v vq q qv)
      · exact KP.mem_irrefl_d kp v (z.1.eq_of_same_members v q e ▸ qv)
    have bt := (lim.1.mem tα).transitive q qt b ((dr q).mp qd).2
    exact ⟨t,(sr t).mpr ⟨(dr t).mpr ⟨tα,bt⟩,nonlim⟩,(lim.1.mem tα).transitive q qt x xq⟩
  obtain ⟨f,fc,norm,select⟩ := ZF.cf_normal_cofinal_l J z cf (fun y h => dc.1.1 y (sx y h).1) un
  obtainₛ C,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  have rd := oc_normal_range_subset_l J z fc norm rr dc.1
    (fun i y iy hn => (sx y (select i y iy hn)).1)
  refine ⟨C,oc_normal_range_club_l J z fc norm rr, fun y yc => ⟨((dr y).mp (rd y yc)).2,?_⟩⟩
  intro yl
  obtain ⟨i,iy⟩ := (rr y).mp yc
  by_cases il : M.IsLimitOrdinal i
  · obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J fc norm il iy
    exact ⟨i,fc.isSetFunctionFromTo.input_mem_of_pairMember iy,F,pc⟩
  · exact ((sx y (select i y iy il)).2 yl).elim

/-- Exact pointwise trace of the full cofinality stratum on ordinary clubs. -/
theorem cofinality_stratum_reflects_iff {θ κ α : M.Domain}
    (rt : M.IsRegularCardinal J θ) (cf : M.IsCofinality J κ α) :
    (∀ C, Oc_club_d α C → ∃ y, M.mem y C ∧ M.IsCofinality J θ y) ↔ M.mem θ κ := by
  refine ⟨fun hit => ?_, fun lt _ => club_hits_smaller_cofinality z rt cf lt⟩
  obtain ⟨g,gc⟩ := cf.hasCofinalSequence
  obtain ⟨b,bα⟩ := gc.isLimitOrdinal.2.1
  obtain ⟨C,hC,short⟩ := club_of_short_cofinalities_above z cf bα
  obtain ⟨y,yC,cy⟩ := hit C hC
  obtain ⟨h,hc⟩ := cy.hasCofinalSequence
  obtain ⟨i,ik,p⟩ := (short y yC).2 hc.1
  exact (cy.minimal p).elim (fun e => e.symm ▸ ik) (cf.1.1.transitive i ik θ)

/-- Reg is nonstationary at *every singular limit ordinal*. The witness club
avoids all regular cardinals at once, without choosing one club per cardinal. -/
theorem singular_club_avoids_regulars {κ α : M.Domain}
    (cf : M.IsCofinality J κ α) (sing : M.mem κ α) :
    ∃ C, Oc_club_d α C ∧ ∀ y, M.mem y C → ¬ M.IsRegularCardinal J y := by
  obtain ⟨C,c,short⟩ := club_of_short_cofinalities_above z cf sing
  refine ⟨C,c,fun y yc reg => ?_⟩
  obtain ⟨ky, below⟩ := short y yc
  obtain ⟨i,ik,p⟩ := below reg.isLimitOrdinal
  have yi := reg.minimal p
  have yk := yi.elim (fun e => e.symm ▸ ik) (cf.1.1.transitive i ik y)
  exact KP.mem_irrefl_d (ZF.modelsKP z) y (reg.1.1.transitive κ ky y yk)

/-- A single reflection point of Reg above ω suffices, without separately
assuming that this point is a cardinal or regular. -/
theorem weaklyMahlo_iff_regular_reflection {ω α : M.Domain}
    (wα : M.mem ω α) (lim : M.IsLimitOrdinal α) :
    WeaklyMahlo z ω α ↔
      (∀ C, Oc_club_d α C → ∃ y, M.mem y C ∧ M.IsRegularCardinal J y) := by
  refine ⟨fun m => m.2.2,fun hit => ⟨wα, ?_, hit⟩⟩
  obtain ⟨κ, cf⟩ := ZF.cofinality_exists_l J z lim
  rcases cf.minimal (lim.hasCofinalOrdinalSequence_self z J) with e | lt
  · exact e ▸ cf.isRegularCardinal z J
  · obtain ⟨C,hC,no⟩ := singular_club_avoids_regulars z cf lt
    obtain ⟨y,yc,yr⟩ := hit C hC
    exact (no y yc yr).elim


/-- Fixed-index closure of the *generated* ordinary club filter; the index
set need not be an ordinal. Goldberg 3.3 supplies such closure at the
appropriate large cofinalities for small ordinal index sets. -/
def AtomicIndexedClubMeet (α I : M.Domain) : Prop :=
  ∀ F g, Oc_club_filter_d α F → M.IsSetFunctionFromTo J g I F →
    ∃ C, Oc_club_d α C ∧ ∀ i B, M.PairMember J i B g → M.MemberSubset C B

section TraceLanguage
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
set_predicate AtomicRow / atomicRow_m[𝒞] (P i x) in M using K :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i,A,P) ∧ x ∈ A⟫
set_predicate AtomicRowTrace / atomicRowTrace_m[𝒞] (P i α) in M using K :=
  ⟪∀ C, Oc_club_d(α,C) → ∃ y ∈ C, AtomicRow(P,i,y)⟫
end TraceLanguage

/-- If an internally indexed union meets every club and the generated club
filter admits intersections indexed by I, a SINGLE row meets every club.
We form the unique sequence of complements by Separation; we never choose
one avoiding club for each i. -/
theorem stationary_row_of_cover {α I P : M.Domain}
    (complete : AtomicIndexedClubMeet z α I)
    (hits : ∀ C, Oc_club_d α C → ∃ y, M.mem y C ∧
      ∃ i, M.mem i I ∧ AtomicRow J P i y) :
    ∃ i, M.mem i I ∧ AtomicRowTrace J P i α := by
  classical
  apply Classical.byContradiction
  intro none
  obtain ⟨F,fil⟩ := oc_club_filter_exists_l z α
  obtainₛ (point) g,fn,graph := ⟪i ∈ I ↦ B ∈ F |
    ∀ y, y ∈ B ↔ y ∈ α ∧ ¬ AtomicRow(P,i,y)⟫ using J
  case value =>
    intro i hi
    obtainₛ B,read := ⟪y ∈ α | ¬ AtomicRow(P,i,y)⟫ using J
    have ex : ∃ C, Oc_club_d α C ∧ ∀ y, M.mem y C → ¬ AtomicRow J P i y := by
      apply Classical.byContradiction
      intro hn
      apply none
      refine ⟨i,hi,fun C hc => ?_⟩
      apply Classical.byContradiction
      intro hs
      exact hn ⟨C,hc,fun y hy h => hs ⟨y,hy,h⟩⟩
    obtain ⟨C,hc,no⟩ := ex
    exact ⟨B,(fil B).mpr ⟨fun y hy => ((read y).mp hy).1,C,hc,
      fun y hy => (read y).mpr ⟨hc.1.1 y hy,no y hy⟩⟩,read,
      fun B' hr => z.1.eq_of_same_members B B' (fun y => (read y).trans (hr y).symm)⟩
  obtain ⟨C,hc,sub⟩ := complete F g fil fn
  obtain ⟨y,yc,i,hi,riy⟩ := hits C hc
  obtain ⟨B,_,ib⟩ := fn.2.2 i hi
  exact ((((graph i B).mp ib).2 y).mp (sub i B ib y yc)).2 riy

/-- Cross-level atomic linkage. Let rows of P cover the θ-cofinality stratum
at δ (in particular they may be its ≤ λ atoms from Goldberg 4.11). Let T be
a single club-atom of cofinality τ>θ. Whenever the ordinary club filters
at δ and below its members have the requisite I-index closure, one *fixed*
lower row reflects fully in T. Disjointness or atomicity of the lower rows
is not needed. The conclusion is uniform on a club at δ, not just a
separately chosen predecessor at each member of T.

This uses the indicated completeness as an explicit input; it does not
postulate a global well-ordering or reflection-incomparability of the atoms.
It says nothing about the existence of a weakly Mahlo above rank Berkeley. -/
theorem lower_row_reflects_fully_in_atom {δ θ τ I P T : M.Domain}
    (rt : M.IsRegularCardinal J θ) (θτ : M.mem θ τ)
    (dOrd : M.IsOrdinal δ)
    (cover : ∀ y, M.mem y δ → M.IsCofinality J θ y →
      ∃ i, M.mem i I ∧ AtomicRow J P i y)
    (stat : Oc_stationary_d δ T)
    (atm : ∀ A, M.MemberSubset A δ → ¬ Oc_splits_d δ T A)
    (upper : ∀ α, M.mem α T → M.IsCofinality J τ α)
    (cδ : AtomicIndexedClubMeet z δ I)
    (ca : ∀ α, M.mem α T → AtomicIndexedClubMeet z α I) :
    ∃ i, M.mem i I ∧ ∃ C, Oc_club_d δ C ∧
      ∀ α, M.mem α T → M.mem α C → AtomicRowTrace J P i α := by
  classical
  obtainₛ pow,hp := ⟪𝒫(δ)⟫
  obtainₛ (point) Q,qf,qr := ⟪i ∈ I ↦ A ∈ pow |
    ∀ α, α ∈ A ↔ α ∈ T ∧ AtomicRowTrace(P,i,α)⟫ using J
  case value =>
    intro i _
    obtainₛ A,read := ⟪α ∈ T | AtomicRowTrace(P,i,α)⟫ using J
    exact ⟨A,(hp A).mpr (fun α h => stat.1 α ((read α).mp h).1),read,
      fun B hb => z.1.eq_of_same_members A B (fun α => (read α).trans (hb α).symm)⟩
  have fields {i α} (h : AtomicRow J Q i α) : M.mem α T ∧ AtomicRowTrace J P i α := by
    obtain ⟨A,iA,hiA⟩ := h
    exact ((((qr i A).mp iA).2 α).mp hiA)
  obtain ⟨i,iI,lift⟩ := stationary_row_of_cover z cδ (P := Q) (by
    intro D d
    obtain ⟨α,hα,hD⟩ := stat.2 D d
    obtain ⟨i,iI,ri⟩ := stationary_row_of_cover z (ca α hα) (P := P) (by
      intro C c
      obtain ⟨y,yC,cy⟩ := club_hits_smaller_cofinality z rt (upper α hα) θτ c
      exact ⟨y,yC,cover y (dOrd.transitive α (stat.1 α hα) y (c.1.1 y yC)) cy⟩)
    obtain ⟨A,_,iA⟩ := qf.2.2 i iI
    exact ⟨α,hD,i,iI,A,iA,(((qr i A).mp iA).2 α).mpr ⟨hα,ri⟩⟩)
  refine ⟨i,iI,?_⟩
  obtain ⟨A,hA,iA⟩ := qf.2.2 i iI
  have edge := ((qr i A).mp iA).2
  apply Classical.byContradiction
  intro none
  apply atm A ((hp A).mp hA)
  refine ⟨(hp A).mp hA,fun D d => ⟨?_,?_⟩⟩
  · obtain ⟨α,hd,hrow⟩ := lift D d
    exact ⟨α,(fields hrow).1,hd,(edge α).mpr (fields hrow)⟩
  · apply Classical.byContradiction
    intro nh
    apply none
    exact ⟨D,d,fun α ht hd => (edge α).mp (Classical.byContradiction
      (fun h => nh ⟨α,ht,hd,h⟩)) |>.2⟩


/-- The U-positive ordinary reflection levels, written without choosing sets
or cofinal sequences. -/
def StratumTracePositive (U θ : M.Domain) : Prop :=
  ∀ X, M.mem X U → ∃ a, M.mem a X ∧
    ∀ C, Oc_club_d a C → ∃ y, M.mem y C ∧ M.IsCofinality J θ y

/-- Under a bad club, the FULL positive trace spectrum of each proper
Fodor-normal filter extending the clubs is a single, bounded initial segment
of the regular cardinals. The cutoff is the actual cofinality on a large set.
There is no Łoś argument and no choice of any singular cofinal sequence. -/
theorem normal_filter_trace_cutoff_of_bad_club {ω δ U C : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : FilterZF.IsFilter_d (ℳ := M) δ U) (proper : FilterZF.Proper_d U)
    (normal : OrdNormal z δ U) (contains : ∀ L, Oc_club_d δ L → M.mem L U)
    (c : Oc_club_d δ C) (bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a) :
    ∃ γ, M.mem γ δ ∧ M.IsRegularCardinal J γ ∧
      ∀ θ, M.IsRegularCardinal J θ → (StratumTracePositive z U θ ↔ M.mem θ γ) := by
  obtain ⟨γ,S,γδ,SU,_,cf⟩ := constant_cofinality_on_bad_club z hw wδ reg normal contains c bad
  obtain ⟨b,bs⟩ := proper S SU
  refine ⟨γ,γδ,((cf b bs).2.isRegularCardinal z J),fun θ rt => ⟨?_,?_⟩⟩
  · intro pos
    obtain ⟨a,aS,reflect⟩ := pos S SU
    exact (cofinality_stratum_reflects_iff z rt (cf a aS).2).mp reflect
  · intro lt X xU
    obtain ⟨Y,yU,subX,subS⟩ := fil.2.2.2 X S xU SU
    obtain ⟨a,ay⟩ := proper Y yU
    exact ⟨a,subX a ay,(cofinality_stratum_reflects_iff z rt (cf a (subS a ay)).2).mpr lt⟩

/-- A single Fodor-normal club extension seeing the trace of EVERY regular
stratum below δ is sufficient. A narrow partial order of atoms does not
supply such a common upper witness. -/
theorem weaklyMahlo_of_all_regular_traces_positive {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : FilterZF.IsFilter_d (ℳ := M) δ U) (proper : FilterZF.Proper_d U)
    (normal : OrdNormal z δ U) (contains : ∀ L, Oc_club_d δ L → M.mem L U)
    (allTraces : ∀ θ, M.mem θ δ → M.IsRegularCardinal J θ → StratumTracePositive z U θ) :
    WeaklyMahlo z ω δ := by
  refine ⟨wδ,reg,fun C hc => Classical.byContradiction fun no => ?_⟩
  obtain ⟨γ,γδ,rg,cut⟩ := normal_filter_trace_cutoff_of_bad_club z hw wδ reg fil proper
    normal contains hc (fun a ac ra => no ⟨a,ac,ra⟩)
  exact KP.mem_irrefl_d (ZF.modelsKP z) γ ((cut γ rg).mp (allTraces γ γδ rg))

#print axioms normal_filter_trace_cutoff_of_bad_club
#print axioms weaklyMahlo_of_all_regular_traces_positive

#print axioms stationary_row_of_cover
#print axioms lower_row_reflects_fully_in_atom

#print axioms cf_of_regular_increasing_sequence
#print axioms club_hits_smaller_cofinality
#print axioms club_of_short_cofinalities_above
#print axioms cofinality_stratum_reflects_iff
#print axioms singular_club_avoids_regulars
#print axioms weaklyMahlo_iff_regular_reflection
end Goldberg.Internal
