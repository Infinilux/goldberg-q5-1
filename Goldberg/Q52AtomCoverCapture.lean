import Goldberg.Q52NonstationaryCompleteness

/-! A genuine short atom cover captures every sufficiently complete
club ultrafilter, not merely ones previously selected by the atom
construction. This is not a claim of normality of those ultrafilters. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate CoverRowComplement / coverRowComplement_m (δ f g i T) in M :=
  ⟪∃ V A, rd_entry0_sat_l(i,V,f) ∧ rd_entry0_sat_l(V,A,g) ∧
    ∀ x, x ∈ T ↔ x ∈ δ ∧ x ∉ A⟫

/-- A true small atom cover catches every ultrafilter whose completeness
exceeds its index length. The degree need not be the whole carrier.
This is important for U-limits of local filters, and proves only that
the given filter is an atom, not that it is normal. -/
theorem complete_club_ultra_captured_by_short_atom_cover
    {δ ε b L P f g C U : M.Domain}
    (be : M.mem b ε)
    (pow : M.IsPowerSetOf P δ)
    (ff : M.IsSetFunctionFromTo J f b L)
    (onto : M.IsSetSurjectiveOnto J f b L)
    (gf : M.IsSetFunctionFromTo J g L P)
    (atoms : ∀ V A, M.PairMember J V A g → (∀ B, M.MemberSubset B δ →
      ¬ Oc_splits_d δ A B) ∧ Oc_slice_d δ A V)
    (cc : Oc_club_d δ C)
    (cover : ∀ x, M.mem x C → ∃ V A, M.mem V L ∧
      M.PairMember J V A g ∧ M.mem x A)
    (ult : Maximal_d (ℳ := M) δ U)
    (complete : OrdComplete z ε U)
    (clubs : ∀ D, Oc_club_d δ D → M.mem D U) :
    M.mem U L := by
  let kp := ZF.modelsKP z
  apply Classical.byContradiction
  intro notL
  have comp (i : M.Domain) (ib : M.mem i b) :
      ∃ T, M.mem T U ∧ CoverRowComplement (M := M) δ f g i T := by
    obtain ⟨V,VL,iV⟩ := ff.2.2 i ib
    obtain ⟨A,AP,vA⟩ := gf.2.2 V VL
    obtain ⟨atm,sl⟩ := atoms V A vA
    have no : ¬ M.mem A U := by
      intro AU
      have sl' := ordinary_club_extension_equals_atom ult.1 ult.2.1 clubs AU atm
      have eq := z.1.eq_of_same_members V U (fun T => (sl T).trans (sl' T).symm)
      exact notL (eq ▸ VL)
    obtainₛ T,tr := ⟪x ∈ δ | x ∉ A⟫
    have TU := (maximal_decides_d kp pow ult ((pow A).mp AP) tr).resolve_left no
    exact ⟨T,TU,V,A,iV,vA,tr⟩
  have unique {i S T : M.Domain}
      (s : CoverRowComplement (M := M) δ f g i S)
      (t : CoverRowComplement (M := M) δ f g i T) : S = T := by
    obtain ⟨V,A,iV,vA,sr⟩ := s
    obtain ⟨W,B,iW,wB,tr⟩ := t
    obtain rfl := ff.1.2 i V W iV iW
    obtain rfl := gf.1.2 V A B vA wB
    exact z.1.eq_of_same_members S T (fun x => (sr x).trans (tr x).symm)
  obtainₛ (point) h,hf,hr := ⟪i ∈ b ↦ T ∈ U | CoverRowComplement(δ,f,g,i,T)⟫ using J
  case bound =>
    intro i T ib tr
    obtain ⟨S,SU,sr⟩ := comp i ib
    exact (unique tr sr).symm ▸ SU
  obtain ⟨X,XU,under⟩ := complete b h be hf
  obtain ⟨D,DU,dC,dX⟩ := ult.1.2.2.2 C X (clubs C cc) XU
  obtain ⟨x,xD⟩ := ult.2.1 D DU
  obtain ⟨V,A,VL,vA,xA⟩ := cover x (dC x xD)
  obtain ⟨i,ib,iV⟩ := onto V VL
  obtain ⟨T,_,iT⟩ := hf.2.2 i ib
  obtain ⟨W,B,iW,wB,tr⟩ := ((hr i T).mp iT).2
  obtain rfl := ff.1.2 i V W iV iW
  obtain rfl := gf.1.2 V A B vA wB
  exact ((tr x).mp (under i T ib iT x (dX x xD))).2 xA

#print axioms complete_club_ultra_captured_by_short_atom_cover
end Goldberg.Internal
