import Goldberg.Q52HighFineSource
import Goldberg.Q52KetonenEmbeddingOrder

/-! The seed version of Goldberg 3.8/3.12 saturation. The derived
fine measure need not be constructed as a separate object: its
defining condition is the exact image seed in the image filter.
A disjoint family indexed by the actual critical point yields
an impossible row at the moved index. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate Q52Positive / q52Positive_m (δ G A) in M :=
  ⟪A ⊆ δ ∧ ∀ B ∈ G, ∃ x ∈ A, x ∈ B⟫
theorem q52Positive_delta {n : Nat} (δ G A : Term n) :
    Formula.IsDelta0 (q52Positive_m δ G A) :=
  .conj (.atom ..) (.forallMem _ (.existsMem _ (.mem ..)))

private set_predicate KPositiveRows / kPositiveRows_m (δ G k P f) in M satisfies kPositiveRows_sat :=
  ⟪∀ i ∈ k, ∀ A ∈ P, rd_entry0_sat_l(i,A,f) → Q52Positive(δ,G,A)⟫
private theorem kPositiveRows_delta {n : Nat} (δ G k P f : Term n) :
    Formula.IsDelta0 (kPositiveRows_m δ G k P f) :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (q52Positive_delta ..)))

private set_predicate KDisjointRows / kDisjointRows_m (k P f) in M satisfies kDisjointRows_sat :=
  ⟪∀ i ∈ k, ∀ l ∈ k, ∀ A ∈ P, ∀ B ∈ P,
    i ≠ l ∧ rd_entry0_sat_l(i,A,f) ∧ rd_entry0_sat_l(l,B,f) →
      ∀ x ∈ A, x ∉ B⟫
private theorem kDisjointRows_delta {n : Nat} (k P f : Term n) :
    Formula.IsDelta0 (kDisjointRows_m k P f) :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (.conj (.neg (.atom ..)) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      (.forallMem _ (.neg (.mem ..)))))))

private set_predicate KSomeRowContains / kSomeRowContains_m (k P f x) in M satisfies kSomeRowContains_sat :=
  ⟪∃ i ∈ k, ∃ A ∈ P, rd_entry0_sat_l(i,A,f) ∧ x ∈ A⟫
private theorem kSomeRowContains_delta {n : Nat} (k P f x : Term n) :
    Formula.IsDelta0 (kSomeRowContains_m k P f x) :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))

/-- The actual derived seed condition implies that no internally
coded critical-point-length disjoint positive family exists.
The proof uses the positive row at the critical index in the
image family, not a choice of points from all original rows. -/
theorem derived_image_filter_saturation
    {ω α β V W c d R T j δ δ' G G' I k k' : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (hw' : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W j)
    (de : Rd_entry_d δ δ' j) (ge : Rd_entry_d G G' j)
    (crit : Rd_entry_d k k' j) (moved : M.mem k k')
    (fixed : ∀ i, M.mem i k → Rd_entry_d i i j)
    (image : ∀ x, M.mem x I → ∃ y, M.mem y δ ∧ Rd_entry_d y x j)
    (IG : M.mem I G') :
    ∀ f P, M.IsPowerSetOf P δ → M.IsSetFunctionFromTo J f k P →
      (∀ i A, M.PairMember J i A f → Q52Positive (M := M) δ G A) →
      (∀ i l A B, M.PairMember J i A f → M.PairMember J l B f → i ≠ l →
        ∀ x, M.mem x A → ¬ M.mem x B) → False := by
  let kp := ZF.modelsKP z
  have tv := v_transitive_l J hv
  have tw := v_transitive_l J hw'
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tv tw src dst map
  intro f P pP ff positive disjoint
  have dv := map.1.1.input_mem_of_pairMember de
  have pv := v_power_mem_l J hv lv dv pP
  obtain ⟨P',_,pe⟩ := map.1.1.2.2 P pv
  obtain ⟨B,bv,kb,pb⟩ := v_joint_bound_l J hv (map.1.1.input_mem_of_pairMember crit) pv
  have fv := v_relation_mem_l J hv lv bv (F := f) (fun p pp => by
    obtain ⟨i,A,pair⟩ := ff.1.1 p pp
    have e : M.PairMember J i A f := ⟨p,pair,pp⟩
    exact ⟨i,kb i (ff.input_mem_of_pairMember e),A,pb A (ff.output_mem_of_pairMember e),pair⟩)
  obtain ⟨f',_,fe⟩ := map.1.1.2.2 f fv
  have ff' := fn0_function_l kp ((map.function_l z hw tv tw src dst crit pe fe).mp
    (fn0_of_function_l kp ff))
  let env (D H a Q g : M.Domain) : Env M 5 :=
    ⟨Fin.cases D (Fin.cases H (Fin.cases a (Fin.cases Q (fun _ => g)))),fun _ => D⟩
  have ptrans := bd (kPositiveRows_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (kPositiveRows_delta ..) (by decide) (env δ G k P f) (env δ' G' k' P' f')
    (Fin.cases de (Fin.cases ge (Fin.cases crit (Fin.cases pe (Fin.cases fe (fun i => Fin.elim0 i))))))
  rw [kPositiveRows_sat z.1,kPositiveRows_sat z.1] at ptrans
  have p0 : KPositiveRows (M := M) δ G k P f := fun i _ A _ ia => positive i A ia
  obtain ⟨A',aP',ka⟩ := ff'.2.2 k moved
  obtain ⟨x,xa,xi⟩ := (ptrans.mp p0 k moved A' aP' ka).2 I IG
  obtain ⟨y,yd,ye⟩ := image x xi
  have hittrans := bd (kSomeRowContains_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (kSomeRowContains_delta ..) (by decide) (quadruple M k P f y)
    (quadruple M k' P' f' x) (Fin.cases crit (Fin.cases pe (Fin.cases fe (Fin.cases ye (fun i => Fin.elim0 i)))))
  rw [kSomeRowContains_sat z.1,kSomeRowContains_sat z.1] at hittrans
  obtain ⟨i,ik,A,aP,ia,ya⟩ := hittrans.mpr ⟨k,moved,A',aP',ka,xa⟩
  obtain ⟨C',cW,ce⟩ := map.1.1.2.2 A (tv P pv A aP)
  have ic := (map.entry_l z hw tv tw src dst (fixed i ik) ce fe).mp ia
  have xc := (map.member_l J z hw src dst ye ce).mp ya
  have dtrans := bd (kDisjointRows_m (.bound 0) (.bound 1) (.bound 2)) (kDisjointRows_delta ..)
    (by decide) (triple M k P f) (triple M k' P' f') (Fin.cases crit (Fin.cases pe (Fin.cases fe (fun i => Fin.elim0 i))))
  rw [kDisjointRows_sat z.1,kDisjointRows_sat z.1] at dtrans
  have d0 : KDisjointRows (M := M) k P f := fun i _ l _ A _ B _ h =>
    disjoint i l A B h.2.1 h.2.2 (fun eq => h.1 (eq ▸ fun x => Iff.rfl))
  exact dtrans.mp d0 i (ff'.input_mem_of_pairMember ic) k moved C'
    (ff'.output_mem_of_pairMember ic) A' aP' ⟨fun eq => KP.mem_irrefl_d kp k ((z.1.eq_of_same_members i k eq) ▸ ik),ic,ka⟩ x xc xa

#print axioms derived_image_filter_saturation
end Goldberg.Internal
