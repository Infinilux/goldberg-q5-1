import Goldberg.Q52ClosureJump

/-! The ordinary image-supremum seed has a sharp, intrinsic obstruction
whenever lower cofinalities are capped and every index below that cap
still maps below the source carrier. This is not restricted to a first
moved regular or to an arbitrarily chosen fixed marker. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate CappedSeedTailRow / cappedSeedTailRow_m (μ f i X) in M :=
  ⟪∃ t, rd_entry0_sat_l(i,t,f) ∧ ∀ x, x ∈ X ↔ x ∈ μ ∧ JumpCofTail(t,x)⟫

/-- At any moved regular source μ, if cofinalities below μ are all
strictly below a and all values of the elementary map on a stay below μ,
then its weakly normal image-supremum seed fails every completeness
degree strictly above cf(a). This removes the first-movement, fixed
marker, and singular-limit hypotheses from the older tail diagnostic.
There is a genuine internal cf(a)-indexed family with empty intersection. -/
theorem capped_regular_image_seed_fails_above_cf
    {ω μ ν a k α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (rν : M.IsRegularCardinal J ν)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν)
    (aμ : M.mem a μ) (cf : M.IsCofinality J k a)
    (cap : ∀ x j, M.mem x μ → M.IsCofinality J j x → M.mem j a)
    (cut : ∀ i u, M.mem i a → Rd_entry_d i u g → M.mem u μ) :
    ∃ θ U h, M.mem θ ν ∧ M.IsCofinality J μ θ ∧
      (∀ X, M.mem X U ↔ M.MemberSubset X μ ∧ ∃ Y, Rd_entry_d X Y g ∧ M.mem θ Y) ∧
      Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧ SeedWeakNormal z μ U ∧
      M.IsSetFunctionFromTo J h k U ∧
      (∀ x, M.mem x μ → ∃ i X, M.mem i k ∧ M.PairMember J i X h ∧ ¬ M.mem x X) ∧
      (∀ ε, M.mem k ε → ¬ OrdComplete z ε U) := by
  obtain ⟨θ,U,θν,cfθ,memU,ul,cl,wn⟩ := regular_image_weakly_normal_seed z hw hV lV hW
    src dst map rμ rν eμ jump
  obtain ⟨f,hf⟩ := cf.hasCofinalSequence
  have fn := hf.isSetFunctionFromTo
  obtain ⟨B,ran,un⟩ := hf.isLimit.2.2
  have tv := v_transitive_l J hV
  have μV := map.1.1.input_mem_of_pairMember eμ
  have aV := tv μ μV a aμ
  have oa := rμ.1.1.mem aμ
  obtainₛ (point) h,hh,hr := ⟪i ∈ k ↦ X ∈ U | CappedSeedTailRow(μ,f,i,X)⟫ using J
  case value =>
    intro i ik
    obtain ⟨t,ta,it⟩ := fn.2.2 i ik
    obtain ⟨t',_,et⟩ := map.1.1.2.2 t (tv a aV t ta)
    obtain ⟨X,XU,xr⟩ := seed_contains_trace_tail_of_image_below z hw hV lV hW lW
      src dst map eμ et θν cfθ (cut t t' ta et) memU
    exact ⟨X,XU,⟨t,it,xr⟩,fun Y ⟨s,is,yr⟩ => by
      obtain rfl := fn.1.2 i t s it is
      exact z.1.eq_of_same_members X Y (fun x => (xr x).trans (yr x).symm)⟩
  have nonempty : ∃ i, M.mem i k := (cf.isRegularCardinal z J).isLimitOrdinal.2.1
  have miss (x) (xm : M.mem x μ) : ∃ i X, M.mem i k ∧ M.PairMember J i X h ∧ ¬ M.mem x X := by
    by_cases lx : M.IsLimitOrdinal x
    · obtain ⟨j,cx⟩ := ZF.cofinality_exists_l J z lx
      have ja := cap x j xm cx
      obtain ⟨t,tB,jt⟩ := (un j).mp ja
      obtain ⟨i,it⟩ := (ran t).mp tB
      have ik := fn.input_mem_of_pairMember it
      obtain ⟨X,_,iX⟩ := hh.2.2 i ik
      obtain ⟨s,is,xr⟩ := ((hr i X).mp iX).2
      obtain rfl := fn.1.2 i t s it is
      refine ⟨i,X,ik,iX,fun xX => ?_⟩
      obtain ⟨l,tl,cf'⟩ := (jumpCofTail_iff z (oa.mem (fn.output_mem_of_pairMember it))).mp ((xr x).mp xX).2
      exact KP.mem_irrefl_d (ZF.modelsKP z) j
        (cx.1.1.transitive t ((cx.eq cf').symm ▸ tl) j jt)
    · obtain ⟨i,ik⟩ := nonempty
      obtain ⟨X,_,iX⟩ := hh.2.2 i ik
      obtain ⟨_,_,xr⟩ := ((hr i X).mp iX).2
      exact ⟨i,X,ik,iX,fun xX => lx (((xr x).mp xX).2.2.1)⟩
  refine ⟨θ,U,h,θν,cfθ,memU,ul,cl,wn,hh,miss,fun ε ke complete => ?_⟩
  obtain ⟨X,XU,lb⟩ := complete k h ke hh
  obtain ⟨x,xx⟩ := ul.2.1 X XU
  obtain ⟨i,Y,ik,iY,missY⟩ := miss x (((memU X).mp XU).1 x xx)
  exact missY (lb i Y ik iY x xx)

#print axioms capped_regular_image_seed_fails_above_cf
end Goldberg.Internal
