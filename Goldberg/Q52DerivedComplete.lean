import Goldberg.Q52MeasureExistence

/-! Derived completeness for pointwise-fixed internal ordinal
families and its absolute transfer through limit-rank embeddings. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate KExactFamilyMeet / kExactFamilyMeet_m (D γ U f A) in M satisfies kExactFamilyMeet_sat :=
  ⟪∀ x ∈ D, x ∈ A ↔ ∀ i ∈ γ, ∀ B ∈ U, rd_entry0_sat_l(i,B,f) → x ∈ B⟫
private theorem kExactFamilyMeet_delta {n : Nat} (D γ U f A : Term n) :
    Formula.IsDelta0 (kExactFamilyMeet_m D γ U f A) :=
  .forallMem _ (.iff (.mem ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))))

/-- If every index below ν is fixed, every actual short sequence
of sets from the derived filter has a large intersection. -/
theorem derived_filter_complete_of_pointwise_fixed
    {ω α β V W c d R T j D D' a U U' ν : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (hw' : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W j)
    (de : Rd_entry_d D D' j) (seed : M.mem a D') (ue : Rd_entry_d U U' j)
    (on : M.IsOrdinal ν) (ne : Rd_entry_d ν ν j) (fixed : ∀ i, M.mem i ν → Rd_entry_d i i j)
    (trace : Ed_filter_d J j a D U) :
    OrdComplete z ν U := by
  let K := ZF.modelsKP z
  have tv := v_transitive_l J hv
  have tw := v_transitive_l J hw'
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tv tw src dst map
  intro γ f γν ff
  have γv := tv ν (map.1.1.input_mem_of_pairMember ne) γ γν
  have uv := map.1.1.input_mem_of_pairMember ue
  have dv := map.1.1.input_mem_of_pairMember de
  obtain ⟨B,bv,γb,ub⟩ := v_joint_bound_l J hv γv uv
  have fv := v_relation_mem_l J hv lv bv (F := f) (fun p pp => by
    obtain ⟨i,A,pair⟩ := ff.1.1 p pp
    have e : M.PairMember J i A f := ⟨p,pair,pp⟩
    exact ⟨i,γb i (ff.input_mem_of_pairMember e),A,ub A (ff.output_mem_of_pairMember e),pair⟩)
  obtain ⟨f',_,fe⟩ := map.1.1.2.2 f fv
  have ff' := fn0_function_l K ((map.function_l z hw tv tw src dst (fixed γ γν) ue fe).mp
    (fn0_of_function_l K ff))
  obtainₛ A,hA := ⟪x ∈ D | ∀ i ∈ γ, ∀ B ∈ U, rd_entry0_sat_l(i,B,f) → x ∈ B⟫ using J
  have ad : M.MemberSubset A D := fun x xa => ((hA x).mp xa).1
  obtain ⟨A',_,ae⟩ := map.1.1.2.2 A (v_subset_mem_l J hv dv ad)
  let env (X y W g C : M.Domain) : Env M 5 :=
    ⟨Fin.cases X (Fin.cases y (Fin.cases W (Fin.cases g (fun _ => C)))),fun _ => X⟩
  have move := bd (kExactFamilyMeet_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (kExactFamilyMeet_delta ..) (by decide)
    (env D γ U f A) (env D' γ U' f' A')
    (Fin.cases de (Fin.cases (fixed γ γν) (Fin.cases ue (Fin.cases fe (fun _ => ae)))))
  rw [kExactFamilyMeet_sat z.1,kExactFamilyMeet_sat z.1] at move
  have meet : KExactFamilyMeet (M := M) D γ U f A := fun x xd =>
    (hA x).trans ⟨And.right,fun h => ⟨xd,h⟩⟩
  have aA : M.mem a A' := ((move.mp meet) a seed).mpr (fun i iγ X xU ix => by
    obtain ⟨Y,yU,iy⟩ := ff.2.2 i iγ
    obtain ⟨_,Y',ye,ay⟩ := (trace Y).mp yU
    have iY' := (map.entry_l z hw tv tw src dst (fixed i (on.transitive γ γν i iγ)) ye fe).mp iy
    exact ff'.1.2 i Y' X iY' ix ▸ ay)
  exact ⟨A,(trace A).mpr ⟨ad,A',ae,aA⟩,fun i B iγ ib x xa =>
    ((hA x).mp xa).2 i iγ B (ff.output_mem_of_pairMember ib) ib⟩


private set_predicate KMeetGraph / kMeetGraph_m (γ U f) in M satisfies kMeetGraph_sat :=
  ⟪fn0_sat_l(γ,U,f) → ∃ A ∈ U, ∀ i ∈ γ, ∀ B ∈ U,
    rd_entry0_sat_l(i,B,f) → A ⊆ B⟫
private theorem kMeetGraph_delta {n : Nat} (γ U f : Term n) :
    Formula.IsDelta0 (kMeetGraph_m γ U f) :=
  .imp (fn0_delta_l ..) (.existsMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.atom ..)))))
private noncomputable def kComplete_m {n : Nat} (ν U : Term n) : Formula 1 n :=
  Formula.forallMem ν (.forallE (kMeetGraph_m (.bound 1) U.weaken.weaken .newest))

/-- Ordinal completeness of an internal filter is absolute between
the ambient ZF model and a limit rank containing the filter and its
index bound. Every actual family graph is in the rank. -/
private theorem kComplete_iff {α V : M.Domain} (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V}) {n : Nat}
    (ρ : Env (rt_model_l V ne) n) (ν U : Term n) :
    Formula.satisfies ρ (kComplete_m ν U) ↔
      OrdComplete z (ν.eval ρ).val (U.eval ρ).val := by
  let K := ZF.modelsKP z
  have tv := v_transitive_l J hv
  let d := (ν.eval ρ).val
  let u := (U.eval ρ).val
  have read (γ f : (rt_model_l V ne).Domain) :
      Formula.satisfies ((ρ.push γ).push f)
        (kMeetGraph_m (.bound 1) U.weaken.weaken .newest) ↔ KMeetGraph (M := M) γ.val u f.val := by
    have h := rt_model_delta_l tv ne (kMeetGraph_delta (.bound 1) U.weaken.weaken .newest)
      ((ρ.push γ).push f)
    rw [kMeetGraph_sat z.1] at h
    cases U <;> exact h
  simp only [kComplete_m,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,read]
  constructor
  · intro h γ f γd ff
    have γv := tv d (ν.eval ρ).property γ γd
    obtain ⟨B,bv,γb,ub⟩ := v_joint_bound_l J hv γv (U.eval ρ).property
    have fv := v_relation_mem_l J hv lv bv (F := f) (fun p pp => by
      obtain ⟨i,A,pair⟩ := ff.1.1 p pp
      have e : M.PairMember J i A f := ⟨p,pair,pp⟩
      exact ⟨i,γb i (ff.input_mem_of_pairMember e),A,ub A (ff.output_mem_of_pairMember e),pair⟩)
    obtain ⟨A,au,all⟩ := h ⟨γ,γv⟩ γd ⟨f,fv⟩ (fn0_of_function_l K ff)
    exact ⟨A,au,fun i B ig ib => all i ig B (ff.output_mem_of_pairMember ib) ib⟩
  · intro h γ γd f ff
    obtain ⟨A,au,all⟩ := h γ.val f.val γd (fn0_function_l K ff)
    exact ⟨A,au,fun i ig B _ ib => all i B ig ib⟩

/-- The image of a seed-derived ultrafilter is ν-complete whenever
the source map fixes ν and every index below ν. Completeness here
ranges over all actual target-model ordinal sequences. -/
theorem derived_filter_image_complete_of_pointwise_fixed
    {ω α β V W c d R T j D D' a U U' ν : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (hw' : V_d J β W) (lw : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W j)
    (de : Rd_entry_d D D' j) (seed : M.mem a D') (ue : Rd_entry_d U U' j)
    (on : M.IsOrdinal ν) (ne : Rd_entry_d ν ν j) (fixed : ∀ i, M.mem i ν → Rd_entry_d i i j)
    (trace : Ed_filter_d J j a D U) :
    OrdComplete z ν U' := by
  let nv : Nonempty {x // M.mem x V} := ⟨⟨ν,map.1.1.input_mem_of_pairMember ne⟩⟩
  let nw : Nonempty {x // M.mem x W} := ⟨⟨ν,map.1.1.output_mem_of_pairMember ne⟩⟩
  let ρ : Env (rt_model_l V nv) 2 :=
    ⟨Fin.cases ⟨ν,map.1.1.input_mem_of_pairMember ne⟩ (fun _ => ⟨U,map.1.1.input_mem_of_pairMember ue⟩),
      fun _ => ⟨ν,map.1.1.input_mem_of_pairMember ne⟩⟩
  let τ : Env (rt_model_l W nw) 2 :=
    ⟨Fin.cases ⟨ν,map.1.1.output_mem_of_pairMember ne⟩ (fun _ => ⟨U',map.1.1.output_mem_of_pairMember ue⟩),
      fun _ => ⟨ν,map.1.1.output_mem_of_pairMember ne⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ nv nw
    (kComplete_m (.bound 0) (.bound 1)) (by decide) ρ τ
    (Fin.cases ne (Fin.cases ue (fun i => Fin.elim0 i)))
  exact (kComplete_iff z hw' lw nw τ (.bound 0) (.bound 1)).mp
    (transfer.mp ((kComplete_iff z hv lv nv ρ (.bound 0) (.bound 1)).mpr
      (derived_filter_complete_of_pointwise_fixed z hw hv lv hw' src dst map de seed ue on ne fixed trace)))

#print axioms derived_filter_complete_of_pointwise_fixed
#print axioms derived_filter_image_complete_of_pointwise_fixed
end Goldberg.Internal
