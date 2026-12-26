import Goldberg.Q52SingularASCAtomPartition
import Goldberg.Q52AtomCoverCapture

/-! On high singular ASC successors, complete club ultrafilters and
ordinary atom slices are exactly the same actual set. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Every actual ultrafilter containing the ordinary club filter and
complete past η is captured by one of the genuine NS atoms, and hence
is complete up to μ. In particular this enumerates every ordinary
normal μ-complete measure by the same short wellordered set. -/
theorem eventual_singular_asc_successor_all_high_complete_club_ultras
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ η μ, M.mem bound η → M.IsSingularCardinal J η →
        AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
        M.IsRegularCardinal J μ ∧
        ∃ L r, M.IsSetCodedWellOrder J r L ∧
          M.CardinalLessOrEqual J L η ∧
          (∀ U, M.mem U L ↔
            Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U ∧
              ∀ C, Oc_club_d μ C → M.mem C U) ∧
          (∀ ε U, M.mem η ε → OrdComplete z ε U →
            Maximal_d (ℳ := M) μ U →
            (∀ C, Oc_club_d μ C → M.mem C U) → M.mem U L) := by
  obtain ⟨b,ob,lb,part⟩ := eventual_singular_asc_successor_atom_partition z hw rb
  refine ⟨b,ob,lb,fun η μ bη sing asc succ => ?_⟩
  obtain ⟨reg,L,r,P,f,h,C,ord,_,small,mem,pow,ff,onto,hf,reps,_,cc,cover⟩ :=
    part η μ bη sing asc succ
  have capture ε U (e : M.mem η ε) (comp : OrdComplete z ε U)
      (ult : Maximal_d (ℳ := M) μ U) (clubs : ∀ C, Oc_club_d μ C → M.mem C U) :
      M.mem U L :=
    complete_club_ultra_captured_by_short_atom_cover z e pow ff onto hf
      (fun V A va => ⟨(reps V A va).1.2.2,(reps V A va).2⟩) cc cover ult comp clubs
  exact ⟨reg,L,r,ord,small,fun U => ⟨mem U,fun ⟨ult,comp,clubs⟩ =>
    capture μ U succ.2.1 comp ult clubs⟩,capture⟩

#print axioms eventual_singular_asc_successor_all_high_complete_club_ultras
end Goldberg.Internal
