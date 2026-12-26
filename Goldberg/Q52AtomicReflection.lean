import Goldberg.MahloReduction
import YesMetaZFC.SetTheory.Ideal.ClubNormal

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

#print axioms cf_of_regular_increasing_sequence
#print axioms club_hits_smaller_cofinality
#print axioms club_of_short_cofinalities_above
#print axioms cofinality_stratum_reflects_iff
#print axioms singular_club_avoids_regulars
#print axioms weaklyMahlo_iff_regular_reflection
end Goldberg.Internal
