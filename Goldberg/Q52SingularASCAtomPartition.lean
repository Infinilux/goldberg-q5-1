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

/-- Restrict an ordinary atom support to any member of its slice.
This preserves the actual slice and gives a normalized representative. -/
theorem limit_atom_restrict_to_slice_member
    {ω δ A U F X : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F)
    (aa : LimitStationaryAtom δ A) (sl : Oc_slice_d δ A U) (XU : M.mem X U) :
    ∃ B, M.MemberSubset B X ∧ LimitStationaryAtom δ B ∧
      Oc_slice_d δ B U ∧ Same M F A B := by
  obtain ⟨_,C,cc,sub⟩ := (sl X).mp XU
  obtainₛ B,br := ⟪x ∈ A | x ∈ X⟫
  have ba : M.MemberSubset B A := fun x xb => ((br x).mp xb).1
  have bx : M.MemberSubset B X := fun x xb => ((br x).mp xb).2
  have bb : LimitStationaryAtom δ B := by
    refine ⟨⟨fun x xb => aa.1.1 x (ba x xb),fun D dc => ?_⟩,
      fun x xb => aa.2.1 x (ba x xb),fun T td split => ?_⟩
    · obtain ⟨E,ec,er⟩ := oc_inter_club_l J z hw wd reg cc dc
      obtain ⟨x,xa,xe⟩ := aa.1.2 E ec
      exact ⟨x,(br x).mpr ⟨xa,sub x xa ((er x).mp xe).1⟩,((er x).mp xe).2⟩
    · apply aa.2.2 T td
      exact ⟨td,fun D dc => by
        obtain ⟨⟨x,xb,xd,xt⟩,y,yb,yd,yt⟩ := split.2 D dc
        exact ⟨⟨x,ba x xb,xd,xt⟩,y,ba y yb,yd,yt⟩⟩
  have same : Same M F A B := ⟨C,(read C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩,
    fun x xc => ⟨fun xa => (br x).mpr ⟨xa,sub x xa xc⟩,ba x⟩⟩
  obtain ⟨V,slB⟩ := oc_slice_exists_l z δ B
  have eq := atom_slice_eq_of_same z hw wd reg read same sl slB
  exact ⟨B,bx,bb,eq.symm ▸ slB,same⟩

/-- Strict full reflection of atom slices in fixed cofinality strata
strictly increases cofinality. This is independent of normality and
does not compare arbitrary ultrafilter projection orders. -/
theorem atom_slice_reflection_raises_cofinality
    {ω δ θ τ U V X Y : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (sx : SliceStratumName J δ θ X)
    (sy : SliceStratumName J δ τ Y) (XU : M.mem X U) (YV : M.mem Y V)
    (rr : OrdinarySliceReflects δ U V) :
    M.mem θ τ := by
  obtain ⟨A,B,aa,bb,slA,slB,ref⟩ := rr
  obtain ⟨F,read⟩ := oc_club_filter_exists_l z δ
  obtain ⟨A',ax,aa',sa',sameA⟩ := limit_atom_restrict_to_slice_member z hw wd reg read aa slA XU
  obtain ⟨B',by',bb',sb',sameB⟩ := limit_atom_restrict_to_slice_member z hw wd reg read bb slB YV
  obtain ⟨C,cc,reflect⟩ := (club_fully_reflects_same_limit_atoms z hw wd reg read aa.2.1 aa'.2.1 sameA sameB).mp ref
  obtain ⟨a,ab,ac⟩ := bb'.1.2 C cc
  have cof := ((sy a).mp (by' a ab)).2
  obtain ⟨y,ya⟩ := aa'.1.2 δ
    ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  have rt := (((sx y).mp (ax y ya.1)).2).isRegularCardinal z J
  exact (cofinality_stratum_reflects_iff z rt cof).mp (fun D dc => by
    obtain ⟨x,xd,xa⟩ := reflect a ab ac D dc
    exact ⟨x,xd,((sx x).mp (ax x xa)).2⟩)

section AtomRankLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SliceCofinality / sliceCofinality_m[𝒞] (δ U θ) in M using I :=
  ⟪∃ X ∈ U, SliceStratumName(δ,θ,X)⟫
end AtomRankLanguage

/-- An actual rank graph on all ordinary atom slices is bounded by the
actual cofinality graph if all slices concentrate on a single stratum.
The proof is internal relation induction, not external ordinal recursion. -/
theorem atom_reflection_rank_le_cofinality
    {ω δ L R η c h : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ)
    (read : ∀ U V, Rd_entry_d U V R ↔ M.mem U L ∧ M.mem V L ∧ OrdinarySliceReflects δ U V)
    (wf : Wf_rel_d L R) (wr : Wr_d J L R h)
    (oη : M.IsOrdinal η) (cf : M.IsSetFunctionFromTo J c L η)
    (labels : ∀ U θ, M.PairMember J U θ c → SliceCofinality J δ U θ) :
    ∀ U θ α, M.PairMember J U θ c → M.PairMember J U α h →
      (α = θ ∨ M.mem α θ) := by
  let K := ZF.modelsKP z
  have raise U V θ τ (uv : Rd_entry_d U V R)
      (uc : M.PairMember J U θ c) (vc : M.PairMember J V τ c) : M.mem θ τ := by
    obtain ⟨X,XU,xr⟩ := labels U θ uc
    obtain ⟨Y,YV,yr⟩ := labels V τ vc
    exact atom_slice_reflection_raises_cofinality z hw wd reg xr yr XU YV ((read U V).mp uv).2.2
  obtainₛ B,br := ⟪U ∈ L | ∃ θ α, rd_entry0_sat_l(U,θ,c) ∧ rd_entry0_sat_l(U,α,h) ∧ θ ∈ α⟫ using J
  have empty : ∀ U, ¬ M.mem U B := by
    intro U UB
    obtain ⟨V,VB,min⟩ := wf B (fun W WB => ((br W).mp WB).1) ⟨U,UB⟩
    obtain ⟨VL,θ,α,vc,vh,θα⟩ := (br V).mp VB
    obtain ⟨W,β,WL,wv,wh,le⟩ := ((wr.2.2 V α vh).2 θ).mp θα
    obtain ⟨τ,_,wc⟩ := cf.2.2 W WL
    have τθ := raise W V τ θ wv wc vc
    have τβ : M.mem τ β := le.elim (fun eq => eq ▸ τθ) (fun θβ =>
      ((wr.2.2 W β wh).1).transitive θ θβ τ τθ)
    exact min W ((br W).mpr ⟨WL,τ,β,wc,wh,τβ⟩) wv
  intro U θ α uc uh
  have UL := cf.input_mem_of_pairMember uc
  have no : ¬ M.mem θ α := fun θα => empty U ((br U).mpr ⟨UL,θ,α,uc,uh,θα⟩)
  rcases KP.ordinal_trichotomy_l K (wr.2.2 U α uh).1 (oη.mem (cf.output_mem_of_pairMember uc)) with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (no gt).elim

#print axioms atom_reflection_rank_le_cofinality

/-- The unique cofinality labels at a complete gap form one actual
internal function with range η. -/
theorem all_atom_cofinality_graph_at_gap
    {ω η δ L : M.Domain} (oe : M.IsOrdinal η) (we : M.mem ω η) (ed : M.mem η δ)
    (reg : M.IsRegularCardinal J δ)
    (gap : ∀ t, M.mem t δ → M.MemberSubset η t → ¬ M.IsRegularCardinal J t)
    (reps : ∀ U, M.mem U L → ∃ A, LimitStationaryAtom δ A ∧ Oc_slice_d δ A U)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (cp : ∀ U, M.mem U L → OrdComplete z δ U) :
    ∃ f, M.IsSetFunctionFromTo J f L η ∧
      ∀ U θ, M.PairMember J U θ f → SliceCofinality J δ U θ := by
  have label U (UL : M.mem U L) : ∃ θ, M.mem θ η ∧ SliceCofinality J δ U θ := by
    obtain ⟨A,aa,sl⟩ := reps U UL
    obtain ⟨θ,X,te,XU,xr,_⟩ := complete_limit_atom_selects_small_stratum z oe we ed reg gap aa sl (ul U UL) (cp U UL)
    exact ⟨θ,te,X,XU,xr⟩
  have unique U (UL : M.mem U L) θ τ (cθ : SliceCofinality J δ U θ)
      (cτ : SliceCofinality J δ U τ) : θ = τ := by
    obtain ⟨X,XU,xr⟩ := cθ
    obtain ⟨Y,YU,yr⟩ := cτ
    obtain ⟨B,BU,bX,bY⟩ := (ul U UL).1.2.2.2 X Y XU YU
    obtain ⟨x,xb⟩ := (ul U UL).2.1 B BU
    exact ((xr x).mp (bX x xb)).2.eq ((yr x).mp (bY x xb)).2
  obtainₛ (point) f,ff,fr := ⟪U ∈ L ↦ θ ∈ η | SliceCofinality(δ,U,θ)⟫ using J
  case bound =>
    intro U θ UL lab
    obtain ⟨τ,te,la⟩ := label U UL
    exact (unique U UL θ τ lab la).symm ▸ te
  exact ⟨f,ff,fun U θ uc => ((fr U θ).mp uc).2⟩

set_predicate AtomMembershipTrace / atomMembershipTrace_m (L A T) in M :=
  ⟪∀ U, U ∈ T ↔ U ∈ L ∧ A ∈ U⟫

set_predicate AtomQuotientTrace / atomQuotientTrace_m (L q T) in M :=
  ⟪∃ A ∈ q, AtomMembershipTrace(L,A,T)⟫

set_predicate AtomUnionLift / atomUnionLift_m (δ g T A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ δ ∧ ∃ U ∈ T, ∃ B, rd_entry0_sat_l(U,B,g) ∧ x ∈ B⟫

include z in
/-- Equality modulo ordinary club is exactly equality of the complete
atom membership trace. The reverse implication uses stationarity of
the symmetric difference and the actual stationary-hitting family. -/
theorem same_mod_club_iff_atom_trace
    {δ F L P A B : M.Domain}
    (read : Oc_club_filter_d δ F) (pow : M.IsPowerSetOf P δ)
    (ad : M.MemberSubset A δ) (bd : M.MemberSubset B δ)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (clubs : ∀ U, M.mem U L → ∀ C, Oc_club_d δ C → M.mem C U)
    (hit : ∀ S, Oc_stationary_d δ S → ∃ U, M.mem U L ∧ M.mem S U) :
    Same M F A B ↔ ∀ U, M.mem U L → (M.mem A U ↔ M.mem B U) := by
  constructor
  · rintro ⟨C,CF,agree⟩ U UL
    obtain ⟨_,D,dc,dcC⟩ := (read C).mp CF
    have DU := clubs U UL D dc
    constructor
    · intro AU
      obtain ⟨E,EU,eA,eD⟩ := (ul U UL).1.2.2.2 A D AU DU
      exact (ul U UL).1.2.2.1 E B EU
        (fun x xe => (agree x (dcC x (eD x xe))).mp (eA x xe)) bd
    · intro BU
      obtain ⟨E,EU,eB,eD⟩ := (ul U UL).1.2.2.2 B D BU DU
      exact (ul U UL).1.2.2.1 E A EU
        (fun x xe => (agree x (dcC x (eD x xe))).mpr (eB x xe)) ad
  · intro coincide
    apply Classical.byContradiction
    intro no
    obtainₛ T,tr := ⟪x ∈ δ | ¬ (x ∈ A ↔ x ∈ B)⟫
    have st : Oc_stationary_d δ T := by
      refine ⟨fun x xt => ((tr x).mp xt).1,fun D dc => ?_⟩
      apply Classical.byContradiction
      intro absent
      apply no
      exact ⟨D,(read D).mpr ⟨dc.1.1,D,dc,fun _ h => h⟩,fun x xd => by
        apply Classical.byContradiction
        intro neq
        exact absent ⟨x,(tr x).mpr ⟨dc.1.1 x xd,neq⟩,xd⟩⟩
    obtain ⟨U,UL,TU⟩ := hit T st
    have u := ul U UL
    have both {C D : M.Domain} (CU : M.mem C U) (DU : M.mem D U) :
        ∃ x, M.mem x T ∧ M.mem x C ∧ M.mem x D := by
      obtain ⟨E,EU,eT,eC⟩ := u.1.2.2.2 T C TU CU
      obtain ⟨H,HU,hE,hD⟩ := u.1.2.2.2 E D EU DU
      obtain ⟨x,xh⟩ := u.2.1 H HU
      exact ⟨x,eT x (hE x xh),eC x (hE x xh),hD x xh⟩
    by_cases AU : M.mem A U
    · obtain ⟨x,xt,xa,xb⟩ := both AU ((coincide U UL).mp AU)
      exact ((tr x).mp xt).2 ⟨fun _ => xb,fun _ => xa⟩
    · have notB : ¬ M.mem B U := fun BU => AU ((coincide U UL).mpr BU)
      obtainₛ E,er := ⟪x ∈ δ | x ∉ A⟫
      obtainₛ H,hr := ⟪x ∈ δ | x ∉ B⟫
      have EU := (maximal_decides_d (ZF.modelsKP z) pow u ad er).resolve_left AU
      have HU := (maximal_decides_d (ZF.modelsKP z) pow u bd hr).resolve_left notB
      obtain ⟨x,xt,xe,xh⟩ := both EU HU
      exact ((tr x).mp xt).2 ⟨fun xa => (((er x).mp xe).2 xa).elim,
        fun xb => (((hr x).mp xh).2 xb).elim⟩

/-- Every subset of the atom space has a canonical actual realization
by taking the union of its pairwise disjoint supports. -/
theorem atom_union_lift_realizes_trace
    {δ L P g T : M.Domain} (reg : M.IsRegularCardinal J δ) (pow : M.IsPowerSetOf P δ)
    (gf : M.IsSetFunctionFromTo J g L P)
    (reps : ∀ U A, M.PairMember J U A g → Oc_slice_d δ A U)
    (disj : ∀ U V A B x, M.PairMember J U A g → M.PairMember J V B g →
      M.mem x A → M.mem x B → U = V)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (sub : M.MemberSubset T L) :
    ∃ A, M.mem A P ∧ AtomUnionLift δ g T A ∧ AtomMembershipTrace L A T := by
  obtainₛ A,ar := ⟪x ∈ δ | ∃ U ∈ T, ∃ B, rd_entry0_sat_l(U,B,g) ∧ x ∈ B⟫ using J
  have ad : M.MemberSubset A δ := fun x xa => ((ar x).mp xa).1
  have dc : Oc_club_d δ δ := ⟨⟨fun _ h => h,fun _ h _ => h⟩,reg.isLimitOrdinal.2.2⟩
  refine ⟨A,(pow A).mpr ad,ar,fun U => ⟨fun UT => ?_,fun ⟨UL,AU⟩ => ?_⟩⟩
  · have UL := sub U UT
    obtain ⟨B,BP,ub⟩ := gf.2.2 U UL
    have BU := (reps U B ub B).mpr ⟨(pow B).mp BP,δ,dc,fun _ h _ => h⟩
    exact ⟨UL,(ul U UL).1.2.2.1 B A BU
      (fun x xb => (ar x).mpr ⟨(pow B).mp BP x xb,U,UT,B,ub,xb⟩) ad⟩
  · obtain ⟨B,BP,ub⟩ := gf.2.2 U UL
    have BU := (reps U B ub B).mpr ⟨(pow B).mp BP,δ,dc,fun _ h _ => h⟩
    obtain ⟨C,CU,ca,cb⟩ := (ul U UL).1.2.2.2 A B AU BU
    obtain ⟨x,xc⟩ := (ul U UL).2.1 C CU
    obtain ⟨_,V,VT,D,vd,xd⟩ := (ar x).mp (ca x xc)
    exact (disj U V B D x ub vd (cb x xc) xd).symm ▸ VT

/-- The ordinary club quotient is canonically the full powerset of
the actual atom space. The inverse is represented by the union-lifting
graph. Exact membership trace implements the Boolean isomorphism;
it does not assert an arbitrary chosen representative commutes with
long union. -/
theorem ordinary_atom_partition_quotient_structure
    {ω δ F L P g : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal J δ) (read : Oc_club_filter_d δ F)
    (pow : M.IsPowerSetOf P δ)
    (gf : M.IsSetFunctionFromTo J g L P)
    (reps : ∀ U A, M.PairMember J U A g → Oc_slice_d δ A U)
    (disj : ∀ U V A B x, M.PairMember J U A g → M.PairMember J V B g →
      M.mem x A → M.mem x B → U = V)
    (ul : ∀ U, M.mem U L → Maximal_d (ℳ := M) δ U)
    (clubs : ∀ U, M.mem U L → ∀ C, Oc_club_d δ C → M.mem C U)
    (hit : ∀ T, Oc_stationary_d δ T → ∃ U, M.mem U L ∧ M.mem T U) :
    ∃ Q PL k lift, FilterQuotient (M := M) P F Q ∧ M.IsPowerSetOf PL L ∧
      M.IsSetBijectionFromTo J k Q PL ∧ M.IsSetFunctionFromTo J lift PL P ∧
      (∀ q T, M.PairMember J q T k ↔ M.mem q Q ∧ AtomQuotientTrace L q T) ∧
      (∀ T A, M.PairMember J T A lift → AtomUnionLift δ g T A ∧ AtomMembershipTrace L A T) := by
  have fil := (exact_ordinary_club_filter_proper z hw wd reg read).1
  obtain ⟨Q,hQ⟩ := filterQuotient_exists z P F
  obtainₛ PL,pl := ⟪𝒫(L)⟫
  have trace A : ∃ T, AtomMembershipTrace L A T := by
    obtainₛ T,tr := ⟪U ∈ L | A ∈ U⟫
    exact ⟨T,tr⟩
  have qt q (qQ : M.mem q Q) : ∃ T, AtomQuotientTrace L q T := by
    obtain ⟨A,AP,ar⟩ := (hQ q).mp qQ
    obtain ⟨T,tr⟩ := trace A
    exact ⟨T,A,(ar A).mpr ⟨AP,δ,fil.2.1,fun _ _ => Iff.rfl⟩,tr⟩
  obtainₛ (point) k,kf,kr := ⟪q ∈ Q ↦ T ∈ PL | AtomQuotientTrace(L,q,T)⟫ using J
  case unique =>
    intro q qQ T S qt qs
    obtain ⟨A,aq,at'⟩ := qt
    obtain ⟨B,bq,bs'⟩ := qs
    obtain ⟨D,_,dr⟩ := (hQ q).mp qQ
    have same := filter_class_members_same fil hQ qQ aq bq
    have eq := (same_mod_club_iff_atom_trace z read pow (pow A |>.mp ((dr A).mp aq).1)
      (pow B |>.mp ((dr B).mp bq).1) ul clubs hit).mp same
    exact z.1.eq_of_same_members T S (fun U => (at' U).trans ⟨fun h => (bs' U).mpr
      ⟨h.1,(eq U h.1).mp h.2⟩,fun h => by
        obtain ⟨UL,BU⟩ := (bs' U).mp h
        exact ⟨UL,(eq U UL).mpr BU⟩⟩)
  case bound =>
    intro q T qQ qt
    obtain ⟨A,aq,at'⟩ := qt
    exact (pl T).mpr (fun U UT => ((at' U).mp UT).1)
  have inj : M.IsSetInjectionFromTo J k Q PL := ⟨kf,fun q r T qt rt => by
    obtain ⟨qQ,A,aq,at'⟩ := (kr q T).mp qt
    obtain ⟨rQ,B,br,bt'⟩ := (kr r T).mp rt
    obtain ⟨D,_,dr⟩ := (hQ q).mp qQ
    obtain ⟨E,_,er⟩ := (hQ r).mp rQ
    have same := (same_mod_club_iff_atom_trace z read pow (pow A |>.mp ((dr A).mp aq).1)
      (pow B |>.mp ((er B).mp br).1) ul clubs hit).mpr (fun U UL =>
      ⟨fun AU => ((bt' U).mp ((at' U).mpr ⟨UL,AU⟩)).2,
       fun BU => ((at' U).mp ((bt' U).mpr ⟨UL,BU⟩)).2⟩)
    exact filter_class_eq_of_members_same z fil hQ qQ rQ aq br same⟩
  have liftRow T (TL : M.mem T PL) : ∃ A, M.mem A P ∧ AtomUnionLift δ g T A ∧ AtomMembershipTrace L A T :=
    atom_union_lift_realizes_trace z reg pow gf reps disj ul ((pl T).mp TL)
  have onto : M.IsSetSurjectiveOnto J k Q PL := by
    intro T TL
    obtain ⟨A,AP,_,atr⟩ := liftRow T TL
    obtain ⟨q,qQ,aq⟩ := class_exists_and_mem z hQ AP ⟨δ,fil.2.1,fun _ _ => Iff.rfl⟩
    exact ⟨q,qQ,(kr q T).mpr ⟨qQ,A,aq,atr⟩⟩
  obtainₛ (point) lift,lf,lread := ⟪T ∈ PL ↦ A ∈ P | AtomUnionLift(δ,g,T,A)⟫ using J
  case unique =>
    intro T _ A B ar br
    exact z.1.eq_of_same_members A B (fun x => (ar x).trans (br x).symm)
  case bound =>
    intro T A TL ar
    obtain ⟨B,BP,br,_⟩ := liftRow T TL
    exact (z.1.eq_of_same_members A B (fun x => (ar x).trans (br x).symm)).symm ▸ BP
  refine ⟨Q,PL,k,lift,hQ,pl,⟨inj,onto⟩,lf,kr,fun T A ta => ?_⟩
  obtain ⟨B,_,br,btr⟩ := liftRow T (lf.input_mem_of_pairMember ta)
  have ar := ((lread T A).mp ta).2
  have eq := z.1.eq_of_same_members A B (fun x => (ar x).trans (br x).symm)
  exact ⟨ar,eq.symm ▸ btr⟩

#print axioms ordinary_atom_partition_quotient_structure

/-- The exact ordinary stationary quotient and reflection-rank structure
at a sufficiently high singular ASC successor. The quotient is the full
powerset of its at most η many atom slices; the reflection rank is
pointwise bounded by the cofinality label, hence every rank is below η.
The carrier nevertheless is not weakly Mahlo, which explicitly marks
the limitation of atom saturation/rank arguments alone. -/
theorem eventual_singular_asc_successor_atom_structure
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ η μ, M.mem bound η → M.IsSingularCardinal J η →
        AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
        M.IsRegularCardinal J μ ∧ ¬ WeaklyMahlo z ω μ ∧
        ∃ L r P g F Q PL k lift R ν h c,
          M.IsSetCodedWellOrder J r L ∧ M.CardinalLessOrEqual J L η ∧
          (∀ U, M.mem U L ↔ ∃ A, LimitStationaryAtom μ A ∧ Oc_slice_d μ A U) ∧
          M.IsPowerSetOf P μ ∧ M.IsSetFunctionFromTo J g L P ∧
          (∀ U A, M.PairMember J U A g → LimitStationaryAtom μ A ∧ Oc_slice_d μ A U) ∧
          (∀ U V A B x, M.PairMember J U A g → M.PairMember J V B g →
            M.mem x A → M.mem x B → U = V) ∧
          Oc_club_filter_d μ F ∧ FilterQuotient (M := M) P F Q ∧ M.IsPowerSetOf PL L ∧
          M.IsSetBijectionFromTo J k Q PL ∧ M.IsSetFunctionFromTo J lift PL P ∧
          (∀ q T, M.PairMember J q T k ↔ M.mem q Q ∧ AtomQuotientTrace L q T) ∧
          (∀ T A, M.PairMember J T A lift → AtomUnionLift μ g T A ∧ AtomMembershipTrace L A T) ∧
          (∀ U V, Rd_entry_d U V R ↔ M.mem U L ∧ M.mem V L ∧ OrdinarySliceReflects μ U V) ∧
          Wf_rel_d L R ∧ M.IsOrdinal ν ∧ M.MemberSubset ν η ∧ M.IsSetFunctionFromTo J h L ν ∧
          M.IsSetSurjectiveOnto J h L ν ∧ Wr_d J L R h ∧ M.IsSetFunctionFromTo J c L η ∧
          (∀ U θ, M.PairMember J U θ c → SliceCofinality J μ U θ) ∧
          ∀ U θ α, M.PairMember J U θ c → M.PairMember J U α h → (α = θ ∨ M.mem α θ) := by
  let K := ZF.modelsKP z
  obtain ⟨a,oa,la,part⟩ := eventual_singular_asc_successor_atom_partition z hw rb
  obtain ⟨b,ob,_,ranks⟩ := ordinary_atom_reflection_rank_of_rankBerkeley z hw rb
  obtain ⟨d,od,_,atom⟩ := ordinary_stationary_atomic_of_rankBerkeley z hw rb
  obtainₛ S,s := ⟪{b,d}⟫
  obtain ⟨e,oe,ae,up⟩ := ordinal_member_bound z oa S
  have be := up b ((s b).mpr (.inl rfl)) ob
  have de := up d ((s d).mpr (.inr rfl)) od
  have le := oe.transitive a ae lam la
  refine ⟨e,oe,le,fun η μ eη sing asc succ => ?_⟩
  have oη := sing.1.1
  have aη := oη.transitive e eη a ae
  have bη := oη.transitive e eη b be
  have dη := oη.transitive e eη d de
  have wη := oη.transitive e eη ω (oe.transitive lam le ω rb.2.1)
  have ημ := succ.2.1
  obtain ⟨reg,L,r,P,_,g,_,ord,lr,small,members,pow,_,_,gf,gr,disj,_,_⟩ :=
    part η μ aη sing asc succ
  have om := reg.1.1
  have wm := om.transitive η ημ ω wη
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
  have noMahlo : ¬ WeaklyMahlo z ω μ := by
    intro yes
    obtain ⟨D,dc,dr⟩ := oc_tail_club_l K reg.isLimitOrdinal ημ
    obtain ⟨t,td,tr⟩ := yes.2.2 D dc
    exact gap t (dc.1.1 t td) (tr.1.1.transitive η ((dr t).mp td).2) tr
  obtain ⟨F,read⟩ := oc_club_filter_exists_l z μ
  have ul U (UL : M.mem U L) := (members U UL).1
  have cp U (UL : M.mem U L) := (members U UL).2.1
  have clubs U (UL : M.mem U L) := (members U UL).2.2
  have hit T (st : Oc_stationary_d μ T) : ∃ U, M.mem U L ∧ M.mem T U := by
    obtain ⟨A,at',ast,atm⟩ := atom μ reg (om.transitive η ημ d dη) T st
    obtain ⟨B,bb,E,EF,agree⟩ := limit_atom_representative z hw wm reg read ast atm
    obtain ⟨U,sl⟩ := oc_slice_exists_l z μ B
    obtain ⟨_,C,cc,ce⟩ := (read E).mp EF
    exact ⟨U,(lr U).mpr ⟨B,bb,sl⟩,(sl T).mpr
      ⟨st.1,C,cc,fun x xb xc => at' x ((agree x (ce x xc)).mpr xb)⟩⟩
  obtain ⟨Q,PL,k,lift,hQ,pl,bj,lf,kr,lread⟩ :=
    ordinary_atom_partition_quotient_structure z hw wm reg read pow gf
      (fun U A ua => (gr U A ua).2) disj ul clubs hit
  obtain ⟨L',r',R,ν,h,_,lr',rr,wf,on,hf,honto,wr⟩ := ranks μ reg (om.transitive η ημ b bη)
  obtain rfl := z.1.eq_of_same_members L L' (fun U => (lr U).trans (lr' U).symm)
  obtain ⟨c,cf,labels⟩ := all_atom_cofinality_graph_at_gap z oη wη ημ reg gap
    (fun U UL => (lr U).mp UL) ul cp
  have bounded := atom_reflection_rank_le_cofinality z hw wm reg rr wf wr oη cf labels
  have νe : M.MemberSubset ν η := fun α αν => by
    obtain ⟨U,UL,uh⟩ := honto α αν
    obtain ⟨θ,te,uc⟩ := cf.2.2 U UL
    exact (bounded U θ α uc uh).elim (fun eq => eq.symm ▸ te) (oη.transitive θ te α)
  exact ⟨reg,noMahlo,L,r,P,g,F,Q,PL,k,lift,R,ν,h,c,ord,small,lr,pow,gf,gr,disj,read,hQ,pl,bj,lf,
    kr,lread,rr,wf,on,νe,hf,honto,wr,cf,labels,bounded⟩

#print axioms eventual_singular_asc_successor_atom_structure
end Goldberg.Internal
