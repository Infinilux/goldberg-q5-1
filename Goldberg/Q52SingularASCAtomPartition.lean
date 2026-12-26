import Goldberg.Q52ThinAtomicity
import Goldberg.Q52SingularASCCollection
import Goldberg.Q52RankFamilyIntersection

/-! At every sufficiently high singular ASC successor, all ordinary
club atoms admit one actual disjoint stationary partition on a club.
No choice of one representative for each atom is assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate AtomEnumerationPad / atomEnumerationPad_m (L e U₀ i U) in M :=
  ⟪rd_entry0_sat_l(U,i,e) ∨
    (Formula.satisfies_extensionalEq_iff_eq(U,U₀) ∧ ∀ V ∈ L, ¬ rd_entry0_sat_l(V,i,e))⟫

theorem atom_enumeration_from_injection
    {η L U₀ e : M.Domain} (U₀L : M.mem U₀ L)
    (ei : M.IsSetInjectionFromTo J e L η) :
    ∃ f, M.IsSetFunctionFromTo J f η L ∧ M.IsSetSurjectiveOnto J f η L := by
  obtainₛ f,ff,fr := ⟪i ∈ η ↦ U ∈ L | AtomEnumerationPad(L,e,U₀,i,U)⟫ using J
  case total =>
    intro i ie
    by_cases ex : ∃ U, M.mem U L ∧ M.PairMember J U i e
    · exact ex.imp fun _ h => .inl h.2
    · exact ⟨U₀,.inr ⟨rfl,fun U UL Ui => ex ⟨U,UL,Ui⟩⟩⟩
  case unique =>
    intro i _ U V cu cv
    rcases cu with ui | ⟨eq,no⟩ <;> rcases cv with vi | ⟨eq',no'⟩
    · exact ei.2 U V i ui vi
    · exact (no' U (ei.1.input_mem_of_pairMember ui) ui).elim
    · exact (no V (ei.1.input_mem_of_pairMember vi) vi).elim
    · exact eq.trans eq'.symm
  case bound =>
    intro i U _ h
    exact h.elim (fun ui => ei.1.input_mem_of_pairMember ui) (fun eq => eq.1.symm ▸ U₀L)
  exact ⟨f,ff,fun U UL => by
    obtain ⟨i,iη,ui⟩ := ei.1.2.2 U UL
    exact ⟨i,iη,(fr i U).mpr ⟨iη,.inl ui⟩⟩⟩

/-- For every sufficiently high singular almost supercompact limit η,
its cardinal successor μ has an actual enumeration of all ordinary atom
slices by η and an actual pairwise disjoint table of their supports
whose union contains an ordinary club. This includes all atoms, not just
the subset selected by some normal ultrafilter. -/
theorem eventual_singular_asc_successor_atom_partition
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ η μ, M.mem bound η → M.IsSingularCardinal J η →
        AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
        M.IsRegularCardinal J μ ∧
        ∃ L r P f h C, M.IsSetCodedWellOrder J r L ∧
          (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A U) ∧
          M.CardinalLessOrEqual J L η ∧
          (∀ U, M.mem U L → Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U ∧
            ∀ C, Oc_club_d μ C → M.mem C U) ∧
          M.IsPowerSetOf P μ ∧ M.IsSetFunctionFromTo J f η L ∧ M.IsSetSurjectiveOnto J f η L ∧
          M.IsSetFunctionFromTo J h L P ∧
          (∀ U A, M.PairMember J U A h → LimitStationaryAtom μ A ∧ Oc_slice_d μ A U) ∧
          (∀ U V A B x, M.PairMember J U A h → M.PairMember J V B h →
            M.mem x A → M.mem x B → U = V) ∧
          Oc_club_d μ C ∧ ∀ x, M.mem x C →
            ∃ U A, M.mem U L ∧ M.PairMember J U A h ∧ M.mem x A := by
  let K := ZF.modelsKP z
  obtain ⟨c,oc,lc,slices⟩ := ordinary_atom_slices_wellordered_of_rankBerkeley z hw rb
  obtain ⟨d,od,_,atoms⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtain ⟨e,oe,_,full⟩ := eventual_singular_asc_successor_nonstationary_complete z hw rb
  obtainₛ S,s := ⟪{d,e}⟫
  obtain ⟨b,ob,cb,up⟩ := ordinal_member_bound z oc S
  have db := up d ((s d).mpr (.inl rfl)) od
  have eb := up e ((s e).mpr (.inr rfl)) oe
  have lb := ob.transitive c cb lam lc
  refine ⟨b,ob,lb,fun η μ bη sing asc succ => ?_⟩
  have oη := sing.1.1
  have dη := oη.transitive b bη d db
  have eη := oη.transitive b bη e eb
  have cη := oη.transitive b bη c cb
  have lη := oη.transitive b bη lam lb
  have wη := oη.transitive lam lη ω rb.2.1
  have ημ := succ.2.1
  obtain ⟨reg,_,fullF,_⟩ := full η μ eη sing asc succ
  have om := reg.1.1
  have wm := om.transitive η ημ ω wη
  have cμ := om.transitive η ημ c cη
  have dμ := om.transitive η ημ d dη
  have ie : M.IsInfiniteCardinal J ω η := ⟨sing.1,ZF.exists_inclusionInjection z J (oη.transitive ω wη)⟩
  have noReg : ¬ M.IsRegularCardinal J η := by
    intro h
    obtain ⟨k,kη,co⟩ := sing.2
    rcases h.2.2 k co.2.1 with eq | ηk
    · exact KP.mem_irrefl_d K η (eq ▸ kη)
    · exact KP.mem_irrefl_d K η (oη.transitive k kη η ηk)
  have gap t (tm : M.mem t μ) (et : M.MemberSubset η t) : ¬ M.IsRegularCardinal J t := by
    intro tr
    rcases KP.ordinal_trichotomy_l K tr.1.1 oη with eq | lt | gt
    · exact noReg (eq ▸ tr)
    · exact KP.mem_irrefl_d K t (et t lt)
    · rcases succ.2.2 t tr.1 gt with eq | mt
      · exact KP.mem_irrefl_d K μ (eq.symm ▸ tm)
      · exact KP.mem_irrefl_d K μ (om.transitive t tm μ mt)
  obtain ⟨L,r,ord,lr,members⟩ := slices μ reg cμ
  obtain ⟨F,read⟩ := oc_club_filter_exists_l z μ
  have fil := (exact_ordinary_club_filter_proper z hw wm reg read).1
  have comp := fullF F read
  have ul U (UL : M.mem U L) := (members U UL).2.1
  have clubs U (UL : M.mem U L) := (members U UL).2.2
  have cp U (UL : M.mem U L) : OrdComplete z μ U := by
    obtain ⟨A,_,sl⟩ := (lr U).mp UL
    exact atom_extension_complete z (B := A) fil comp (fun T => (sl T).trans
      ⟨fun ⟨tm,C,cc,inc⟩ => ⟨tm,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ p => p⟩,
        fun x xc xa => inc x xa xc⟩,
       fun ⟨tm,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (read G).mp gF
                               exact ⟨tm,C,cc,fun x xa xc => inc x (cg x xc) xa⟩⟩)
  have small := ordinary_atom_slices_cardinality_at_gap z hw rb ie lη ημ reg gap ord
    (fun U UL => (lr U).mp UL) ul cp clubs
  have hit T (st : Oc_stationary_d μ T) : ∃ U, M.mem U L ∧ M.mem T U := by
    obtain ⟨A,at',ast,atm⟩ := atoms μ reg dμ T st
    obtain ⟨B,bb,E,EF,agree⟩ := limit_atom_representative z hw wm reg read ast atm
    obtain ⟨U,sl⟩ := oc_slice_exists_l z μ B
    obtain ⟨_,C,cc,ce⟩ := (read E).mp EF
    exact ⟨U,(lr U).mpr ⟨B,bb,sl⟩,(sl T).mpr
      ⟨st.1,C,cc,fun x xb xc => at' x ((agree x (ce x xc)).mpr xb)⟩⟩
  have stμ : Oc_stationary_d μ μ := ⟨fun _ h => h,fun D dc => by
    obtain ⟨x,xd,_⟩ := dc.2 ω wm
    exact ⟨x,dc.1.1 x xd,xd⟩⟩
  obtain ⟨U₀,U₀L,_⟩ := hit μ stμ
  have small0 := small
  obtain ⟨j,ji⟩ := small0
  obtain ⟨f,ff,onto⟩ := atom_enumeration_from_injection z U₀L ji
  obtainₛ P,pow := ⟪𝒫(μ)⟫
  obtainₛ PP,pp := ⟪𝒫(P)⟫
  have row i : ∃ T, AtomRepresentatives μ i f P T := by
    obtainₛ T,tr := ⟪A ∈ P | ∃ U, rd_entry0_sat_l(i,U,f) ∧ LimitStationaryAtom(μ,A) ∧ Oc_slice_d(μ,A,U)⟫
    exact ⟨T,tr⟩
  obtainₛ (point) u,uf,ur := ⟪i ∈ η ↦ T ∈ PP | AtomRepresentatives(μ,i,f,P,T)⟫ using J
  case unique =>
    intro i _ T W tr wr
    exact z.1.eq_of_same_members T W (fun x => (tr x).trans (wr x).symm)
  case bound =>
    intro i T _ tr
    exact (pp T).mpr (fun x xt => ((tr x).mp xt).1)
  have positive i T (iT : M.PairMember J i T u) : ∃ A, M.mem A T := by
    obtain ⟨U,UL,iU⟩ := ff.2.2 i (uf.input_mem_of_pairMember iT)
    obtain ⟨A,aa,sl⟩ := (lr U).mp UL
    exact ⟨A,(((ur i T).mp iT).2 A).mpr ⟨(pow A).mpr aa.1.1,U,iU,aa,sl⟩⟩
  obtain ⟨V,rankV⟩ := ZF.v_exists_l J z oη
  obtainₛ PV,pv := ⟪𝒫(V)⟫
  obtain ⟨R,_,covers,yes⟩ := singular_asc_successor_wellordered_collection z hw wη sing asc succ ημ
    rankV pv PP u uf positive
  have hitPool U (UL : M.mem U L) : ∃ A, M.mem A R ∧ LimitStationaryAtom μ A ∧ Oc_slice_d μ A U := by
    obtain ⟨i,iη,iu⟩ := onto U UL
    obtain ⟨T,_,iT⟩ := uf.2.2 i iη
    obtain ⟨A,AR,AT⟩ := covers i T iT
    obtain ⟨_,U',iu',aa,sl⟩ := (((ur i T).mp iT).2 A).mp AT
    obtain rfl := ff.1.2 i U U' iu iu'
    exact ⟨A,AR,aa,sl⟩
  have ontoR : ModelOnto z V R := yes.resolve_left (fun empty => by
    obtain ⟨A,AR,_,_⟩ := hitPool U₀ U₀L
    exact empty A AR)
  have intersect W H g (sub : M.MemberSubset W R) (ne : ∃ A, M.mem A W)
      (gf : M.IsSetFunctionFromTo J g W H) (ontoH : M.IsSetSurjectiveOnto J g W H)
      (hF : M.MemberSubset H F) : ∃ C, M.mem C F ∧ ∀ E, M.mem E H → M.MemberSubset C E := by
    have ontoW := modelOnto_nonempty_subset z ontoR sub ne
    exact ordinal_filter_intersection_of_asc_rank_onto z hw oη wη asc om ημ rankV fil comp hF
      (modelOnto_comp z ontoW ⟨g,gf,ontoH⟩)
  obtain ⟨Q,g,qpow,gf,gr⟩ := atom_representatives_from_image_closed_pool z hw wm reg fil read hitPool intersect
  obtain ⟨h,hf,hr,disj⟩ := all_atom_representatives_disjointify z hw wm reg ημ comp read qpow ff onto gf gr ul clubs
  obtain ⟨C,cc,covers⟩ := all_atom_representatives_cover_club z qpow hf
    (fun U A ua => (hr U A ua).2) hit ul reg
  exact ⟨reg,L,r,Q,f,h,C,ord,lr,small,fun U UL => ⟨ul U UL,cp U UL,clubs U UL⟩,
    qpow,ff,onto,hf,hr,disj,cc,covers⟩

#print axioms eventual_singular_asc_successor_atom_partition
end Goldberg.Internal
