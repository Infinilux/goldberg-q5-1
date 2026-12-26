import Goldberg.Q52SharpSpectrum
import Goldberg.Q52SparseSuccessor
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)


/-- In its actual inherited order (not merely up to equinumerosity), the
regular-cardinal spectrum below an ASC has order type exactly η. -/
theorem asc_regular_spectrum_ordertype {ω lam η : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (oe : M.IsOrdinal η) (we : M.mem ω η) (asc : AlmostSupercompactLimit z ω η) :
    ∃ R r, (∀ x, M.mem x R ↔ M.mem x η ∧ M.IsRegularCardinal J x) ∧
      (∀ x y, M.PairMember J x y r ↔ M.mem x R ∧ M.mem y R ∧ M.mem x y) ∧
      M.IsSetCodedWellOrder J r R ∧ M.IsWellOrderType J r R η := by
  obtainₛ R,rr := ⟪x ∈ η | Formula.satisfies_isRegularCardinal_iff(x)⟫ using J
  have sub : M.MemberSubset R η := fun x xr => ((rr x).mp xr).1
  obtain ⟨r,ν,rel,ord,typ⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal z J oe sub
  have oν := typ.isOrdinal z J ord
  have hco : M.IsCofinalSubset R η := ⟨asc_threshold_is_limit z oe we asc,sub,?_⟩
  case refine_1 =>
    intro i
    exact ⟨fun ie => by obtain ⟨x,ix,xe,rx⟩ := regulars_unbounded_below_asc_marker z hw rb oe asc i ie
                        exact ⟨x,(rr x).mpr ⟨xe,rx⟩,ix⟩,
      fun ⟨x,xR,ix⟩ => oe.transitive x (sub x xR) i ix⟩
  obtain ⟨f,inc⟩ := hco.orderType_hasCofinalSequence z J rel ord typ
  have ff := inc.isSetFunctionFromTo
  have equal : ν = η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oν oe with eq|νe|eν
    · exact eq
    · obtain ⟨κ,νk,ke,rk⟩ := regulars_unbounded_below_asc_marker z hw rb oe asc ν νe
      obtain ⟨t,ti⟩ := asc_many_regulars z hw rb oe asc ke rr
      obtain ⟨v,vi⟩ := typ.equinumerous z J ord
      exact (ZF.cardinal_not_le_member_l J z rk.1 νk (ZF.exists_compositionInjection z J ti vi.1)).elim
    · obtainₛ I,ir := ⟪i ∈ ν | ∃ v ∈ i, rd_entry0_sat_l(i,v,f)⟫
      obtain ⟨v,ve,ev⟩ := ff.2.2 η eν
      obtain ⟨j,ji,min⟩ := oν.least_eq_l z.1 (fun i ii => ((ir i).mp ii).1)
        ⟨η,(ir η).mpr ⟨eν,v,ve,ev⟩⟩
      obtain ⟨jν,w,wj,jw⟩ := (ir j).mp ji
      have wν := oν.transitive j jν w wj
      obtain ⟨p,_,wp⟩ := ff.2.2 w wν
      have pw := inc.isIncreasing.2 w wν j jν wj p w wp jw
      rcases min w ((ir w).mpr ⟨wν,p,pw,wp⟩) with eq|jw'
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) w (eq ▸ wj)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) w ((oν.mem wν).transitive j jw' w wj)).elim
  exact ⟨R,r,rr,rel,ord,equal ▸ typ⟩

/-- Failure of a proposed inference inside the actual rank-Berkeley
universe: for every prescribed regular cofinality and every lower bound,
a *singular* fixed point of the regular enumeration realizes the whole
sharp atom spectrum at its regular successor. This does not exclude
other, regular, fixed points or answer Q5.2 negatively. -/
theorem singular_spectrum_fixed_points_at_every_regular_cofinality
    {ω lam κ b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (rk : M.IsRegularCardinal J κ) (ob : M.IsOrdinal b) :
    ∃ η μ R r L, M.mem b η ∧ M.mem κ η ∧ M.IsCofinality J κ η ∧
      M.IsSingularCardinal J η ∧ AlmostSupercompactLimit z ω η ∧
      (∀ x, M.mem x R ↔ M.mem x η ∧ M.IsRegularCardinal J x) ∧
      (∀ x y, M.PairMember J x y r ↔ M.mem x R ∧ M.mem y R ∧ M.mem x y) ∧
      M.IsSetCodedWellOrder J r R ∧ M.IsWellOrderType J r R η ∧
      M.IsCardinalSuccessor J μ η ∧ M.IsRegularCardinal J μ ∧
      (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A U) ∧ M.Equinumerous J η L := by
  obtain ⟨c,oc,lc,sharp⟩ := eventual_singular_asc_successor_exact_atom_number z hw rb
  obtainₛ P,pr := ⟪{κ,c}⟫
  obtain ⟨d,od,bd,upper⟩ := ordinal_member_bound z ob P
  have kd := upper κ ((pr κ).mpr (.inl rfl)) rk.1.1
  have cd := upper c ((pr c).mpr (.inr rfl)) oc
  obtain ⟨η,de,cf,common⟩ := common_scott_theta z hw rb.1 rb.2.1 od (show M.IsCofinality J κ κ from rk)
  have oe := cf.hasCofinalSequence.choose_spec.isLimitOrdinal.1
  have we := oe.transitive d de ω (od.transitive c cd ω (oc.transitive lam lc ω rb.2.1))
  have asc : AlmostSupercompactLimit z ω η := by
    intro i α V A ie eα rv lim av
    have wv := ZF.v_ordinal_mem_l J z rv (lim.1.transitive η eα ω we)
    exact (common ω (omega_tailClosed_of_ordinary z hw rb) i ie α V eα lim rv wv).2 A av
  have ke := oe.transitive d de κ kd
  have sing : M.IsSingularCardinal J η := ⟨(asc_marker_is_limit_cardinal_of_rankBerkeley z hw rb oe asc).1,κ,ke,cf⟩
  obtain ⟨R,r,rr,rel,ord,typ⟩ := asc_regular_spectrum_ordertype z hw rb oe we asc
  obtain ⟨μ,sc,_⟩ := ZF.cardinalSuccessor_existsUnique z J oe
  obtain ⟨reg,L,_,e,_,_,ll,eb,_⟩ := sharp η μ (oe.transitive d de c cd) sing asc sc
  exact ⟨η,μ,R,r,L,oe.transitive d de b bd,ke,cf,sing,asc,rr,rel,ord,typ,sc,reg,ll,e,eb⟩

#print axioms asc_regular_spectrum_ordertype
#print axioms singular_spectrum_fixed_points_at_every_regular_cofinality

end Goldberg.Internal
