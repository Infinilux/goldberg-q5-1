import Goldberg.Q52RankFamilyIntersection
import Goldberg.Q52SingularASCCollection
import Goldberg.Q52SingularSpectrumBarrier

/-! At a regular successor above an ASC rank, full ordinal completeness
forces every function into the powerset of that rank to be constant
modulo the given ultrafilter. This is an actual membership-agreement
intersection and does not assume the Axiom of Choice or Łoś. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate PowerValueMembership / powerValueMembership_m (μ f x R) in M :=
  ⟪∀ a, a ∈ R ↔ a ∈ μ ∧ ∃ B, rd_entry0_sat_l(a,B,f) ∧ x ∈ B⟫

set_predicate PowerValueAgreement / powerValueAgreement_m (μ f U x D) in M :=
  ⟪∃ R, PowerValueMembership(μ,f,x,R) ∧
    ((R ∈ U ∧ Formula.satisfies_extensionalEq_iff_eq(D,R)) ∨
      (R ∉ U ∧ ∀ a, a ∈ D ↔ a ∈ μ ∧ a ∉ R))⟫

/-- Rank-image completeness makes every actual μ-indexed
P(Vη)-valued function constant modulo a full μ-complete ultrafilter.
The membership signs are chosen by the ultrafilter itself, and
their exact agreement sets form a genuine Vη-indexed family. -/
theorem powerset_of_asc_rank_functions_constant
    {ω η μ A P U f : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (om : M.IsOrdinal μ) (em : M.mem η μ)
    (rankA : V_d J η A) (pow : M.IsPowerSetOf P A)
    (ult : Maximal_d (ℳ := M) μ U) (complete : OrdComplete z μ U)
    (ff : M.IsSetFunctionFromTo J f μ P) :
    ∃ B L, M.mem B P ∧ M.mem L U ∧
      ∀ a, M.mem a L → M.PairMember J a B f := by
  let kp := ZF.modelsKP z
  obtainₛ PP,pPP := ⟪𝒫(μ)⟫
  have agreement (x : M.Domain) :
      ∃ D, M.mem D U ∧ PowerValueAgreement (M := M) μ f U x D := by
    obtainₛ R,rr := ⟪a ∈ μ | ∃ B, rd_entry0_sat_l(a,B,f) ∧ x ∈ B⟫
    obtainₛ D,dr := ⟪a ∈ μ | a ∉ R⟫
    by_cases RU : M.mem R U
    · exact ⟨R,RU,R,rr,.inl ⟨RU,rfl⟩⟩
    · exact ⟨D,(maximal_decides_d kp pPP ult (fun a aR => ((rr a).mp aR).1) dr).resolve_left RU,
        R,rr,.inr ⟨RU,dr⟩⟩
  have unique {x D E : M.Domain}
      (d : PowerValueAgreement (M := M) μ f U x D)
      (e : PowerValueAgreement (M := M) μ f U x E) : D = E := by
    obtain ⟨R,rr,rd⟩ := d
    obtain ⟨S,sr,se⟩ := e
    obtain rfl := z.1.eq_of_same_members R S (fun a => (rr a).trans (sr a).symm)
    rcases rd with ⟨RU,rfl⟩ | ⟨nR,dr⟩ <;> rcases se with ⟨RU',rfl⟩ | ⟨nR',er⟩
    · rfl
    · exact (nR' RU).elim
    · exact (nR RU').elim
    · exact z.1.eq_of_same_members D E (fun a => (dr a).trans (er a).symm)
  obtainₛ (point) g,gf,gr := ⟪x ∈ A ↦ D ∈ U | PowerValueAgreement(μ,f,U,x,D)⟫ using J
  case bound =>
    intro x D _ hd
    obtain ⟨E,EU,he⟩ := agreement x
    exact (unique hd he).symm ▸ EU
  obtainₛ H,hr := ⟪ranₛ(g)⟫ using J
  have hU : M.MemberSubset H U := fun D DH => by
    obtain ⟨x,xd⟩ := (hr D).mp DH
    exact gf.output_mem_of_pairMember xd
  have gH : M.IsSetFunctionFromTo J g A H := ⟨gf.1,gf.2.1,fun x xA => by
    obtain ⟨D,_,xd⟩ := gf.2.2 x xA
    exact ⟨D,(hr D).mpr ⟨x,xd⟩,xd⟩⟩
  have go : M.IsSetSurjectiveOnto J g A H := by
    intro D DH
    obtain ⟨x,xd⟩ := (hr D).mp DH
    exact ⟨x,gf.input_mem_of_pairMember xd,xd⟩
  obtain ⟨L,LU,under⟩ := ordinal_filter_intersection_of_asc_rank_onto z hw oe wη asc
    om em rankA ult.1 complete hU ⟨g,gH,go⟩
  obtain ⟨a₀,aL⟩ := ult.2.1 L LU
  obtain ⟨B,BP,aB⟩ := ff.2.2 a₀ (ult.1.1 L LU a₀ aL)
  refine ⟨B,L,BP,LU,fun a aL' => ?_⟩
  obtain ⟨T,TP,aT⟩ := ff.2.2 a (ult.1.1 L LU a aL')
  have eq : T = B := by
    apply z.1.eq_of_same_members T B
    intro x
    have move (xA : M.mem x A) : M.mem x T ↔ M.mem x B := by
      obtain ⟨D,_,xd⟩ := gf.2.2 x xA
      obtain ⟨R,rr,rd⟩ := ((gr x D).mp xd).2
      have aD := under D ((hr D).mpr ⟨x,xd⟩) a aL'
      have a₀D := under D ((hr D).mpr ⟨x,xd⟩) a₀ aL
      have hs (p Q : M.Domain) (pq : M.PairMember J p Q f) :
          M.mem p R ↔ M.mem x Q := by
        refine ⟨fun h => ?_,fun h => (rr p).mpr ⟨ff.input_mem_of_pairMember pq,Q,pq,h⟩⟩
        obtain ⟨_,W,pW,xW⟩ := (rr p).mp h
        exact (ff.1.2 p Q W pq pW).symm ▸ xW
      rcases rd with ⟨_,rfl⟩ | ⟨_,dr⟩
      · exact ⟨fun _ => (hs a₀ B aB).mp a₀D,fun _ => (hs a T aT).mp aD⟩
      · exact ⟨fun xt => (((dr a).mp aD).2 ((hs a T aT).mpr xt)).elim,
          fun xb => (((dr a₀).mp a₀D).2 ((hs a₀ B aB).mpr xb)).elim⟩
    exact ⟨fun xt => (move ((pow T).mp TP x xt)).mp xt,
      fun xb => (move ((pow B).mp BP x xb)).mpr xb⟩
  exact eq ▸ aT


set_predicate OrdinalCodeEdge / ordinalCodeEdge_m (η a f p) in M :=
  ⟪∃ i ∈ a, ∃ j ∈ a, ∃ x ∈ η, ∃ y ∈ η,
    rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,y,f) ∧
    (Formula.satisfies_extensionalEq_iff_eq(i,j) ∨ i ∈ j) ∧ KPair_d(p,x,y)⟫

set_predicate RankOrdinalCode / rankOrdinalCode_m (η a T) in M :=
  ⟪∃ f, fn0_sat_l(a,η,f) ∧
    (∀ i ∈ a, ∀ j ∈ a, ∀ x ∈ η,
      rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,x,f) →
      Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧
    ∀ p, p ∈ T ↔ OrdinalCodeEdge(η,a,f,p)⟫

/-- Each ordinal below η⁺ has an actual reflexive-order code in
P(Vη). Diagonal edges identify the domain (including a singleton);
the strict order is recovered from the off-diagonal edges. -/
theorem ordinal_below_successor_has_low_rank_order_code
    {η μ a A P : M.Domain} (lim : M.IsLimitOrdinal η)
    (succ : M.IsCardinalSuccessor J μ η) (am : M.mem a μ)
    (rankA : V_d J η A) (pow : M.IsPowerSetOf P A) :
    ∃ T, M.mem T P ∧ RankOrdinalCode (M := M) η a T := by
  let kp := ZF.modelsKP z
  obtain ⟨f,fi⟩ := below_cardinal_successor_injects_predecessor z lim.1 succ am
  obtainₛ T,tr := ⟪p ∈ A | OrdinalCodeEdge(η,a,f,p)⟫
  refine ⟨T,(pow T).mpr (fun p pt => ((tr p).mp pt).1),
    f,fn0_of_function_l kp fi.1,fun i _ j _ x _ ix jx => fi.2 i j x ix jx,?_⟩
  intro p
  refine ⟨fun pt => ((tr p).mp pt).2,fun edge => ?_⟩
  obtain ⟨i,ia,j,ja,x,xη,y,yη,ix,jy,ij,pr⟩ := edge
  exact (tr p).mpr ⟨ZF.v_kpair_mem_l z lim rankA
    (ZF.v_ordinal_mem_l J z rankA xη) (ZF.v_ordinal_mem_l J z rankA yη) pr,
    i,ia,j,ja,x,xη,y,yη,ix,jy,ij,pr⟩

/-- Given one such code, its diagonal recognizes the range of every
enumeration presenting it. Its off-diagonal edges recognize the
strict order of that enumeration. -/
theorem ordinal_code_matches
    {η a T f i x : M.Domain}
    (ff : M.IsSetFunctionFromTo J f a η)
    (read : ∀ p, M.mem p T ↔ OrdinalCodeEdge (M := M) η a f p)
    (pair : M.PairMember J i x f) :
    ∃ p, M.mem p T ∧ KPair_d M p x x := by
  obtain ⟨p,pr⟩ := (J).total x x
  exact ⟨p,(read p).mpr ⟨i,ff.input_mem_of_pairMember pair,i,ff.input_mem_of_pairMember pair,
    x,ff.output_mem_of_pairMember pair,x,ff.output_mem_of_pairMember pair,pair,pair,.inl rfl,pr⟩,pr⟩

include z in
theorem ordinal_code_match_back
    {η a T f p x : M.Domain}
    (read : ∀ p, M.mem p T ↔ OrdinalCodeEdge (M := M) η a f p)
    (pT : M.mem p T) (pr : KPair_d M p x x) :
    ∃ i, M.PairMember J i x f := by
  obtain ⟨i,_,j,_,u,_,v,_,iu,jv,_,pq⟩ := (read p).mp pT
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pq
  exact ⟨i,iu⟩

include z in
/-- No code represents two different ordinal order types. The proof
uses least internal bad matched indices; it does not require choosing
wellorders at different ordinal types simultaneously. -/
theorem low_rank_order_code_ordinal_unique
    {η a b T : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (ac : RankOrdinalCode (M := M) η a T)
    (bc : RankOrdinalCode (M := M) η b T) : a = b := by
  let kp := ZF.modelsKP z
  obtain ⟨f,fFn,fi,fr⟩ := ac
  obtain ⟨g,gFn,gi,gr⟩ := bc
  have ff := fn0_function_l kp fFn
  have gf := fn0_function_l kp gFn
  have injF {i j x : M.Domain} (ix : M.PairMember J i x f)
      (jx : M.PairMember J j x f) : i = j :=
    fi i (ff.input_mem_of_pairMember ix) j (ff.input_mem_of_pairMember jx)
      x (ff.output_mem_of_pairMember ix) ix jx
  have injG {i j x : M.Domain} (ix : M.PairMember J i x g)
      (jx : M.PairMember J j x g) : i = j :=
    gi i (gf.input_mem_of_pairMember ix) j (gf.input_mem_of_pairMember jx)
      x (gf.output_mem_of_pairMember ix) ix jx
  have matchF {i x : M.Domain} (ix : M.PairMember J i x f) :
      ∃ j, M.PairMember J j x g := by
    obtain ⟨p,pT,pr⟩ := ordinal_code_matches z ff fr ix
    exact ordinal_code_match_back z gr pT pr
  have matchG {j x : M.Domain} (jx : M.PairMember J j x g) :
      ∃ i, M.PairMember J i x f := by
    obtain ⟨p,pT,pr⟩ := ordinal_code_matches z gf gr jx
    exact ordinal_code_match_back z fr pT pr
  have strict (i i' j j' x y : M.Domain)
      (ix : M.PairMember J i x f) (iy : M.PairMember J i' y f)
      (jx : M.PairMember J j x g) (jy : M.PairMember J j' y g) :
        M.mem i i' ↔ M.mem j j' := by
    obtain ⟨p,pr⟩ := (J).total x y
    constructor
    · intro lt
      have pT := (fr p).mpr ⟨i,ff.input_mem_of_pairMember ix,i',ff.input_mem_of_pairMember iy,
        x,ff.output_mem_of_pairMember ix,y,ff.output_mem_of_pairMember iy,ix,iy,.inr lt,pr⟩
      obtain ⟨u,_,v,_,s,_,t,_,us,vt,uv,pq⟩ := (gr p).mp pT
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pq
      obtain rfl := injG jx us
      obtain rfl := injG jy vt
      rcases uv with rfl | h
      · obtain rfl := gf.1.2 j x y jx jy
        exact (KP.mem_irrefl_d kp i ((injF ix iy).symm ▸ lt)).elim
      · exact h
    · intro lt
      have pT := (gr p).mpr ⟨j,gf.input_mem_of_pairMember jx,j',gf.input_mem_of_pairMember jy,
        x,gf.output_mem_of_pairMember jx,y,gf.output_mem_of_pairMember jy,jx,jy,.inr lt,pr⟩
      obtain ⟨u,_,v,_,s,_,t,_,us,vt,uv,pq⟩ := (fr p).mp pT
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pq
      obtain rfl := injF ix us
      obtain rfl := injF iy vt
      rcases uv with rfl | h
      · obtain rfl := ff.1.2 i x y ix iy
        exact (KP.mem_irrefl_d kp j ((injG jx jy).symm ▸ lt)).elim
      · exact h
  have matched_eq (i j x : M.Domain) (ix : M.PairMember J i x f)
      (jx : M.PairMember J j x g) : i = j := by
    apply Classical.byContradiction
    intro ne
    obtainₛ Bad,br := ⟪u ∈ a | ∃ v ∈ b, ∃ t ∈ η,
      rd_entry0_sat_l(u,t,f) ∧ rd_entry0_sat_l(v,t,g) ∧
      u ≠ v⟫ using J
    obtain ⟨k,kB,least⟩ := oa.least_eq_l z.1 (fun u uB => ((br u).mp uB).1)
      ⟨i,(br i).mpr ⟨ff.input_mem_of_pairMember ix,j,gf.input_mem_of_pairMember jx,
        x,ff.output_mem_of_pairMember ix,ix,jx,ne⟩⟩
    obtain ⟨ka,v,vb,t,tη,kt,vt,nkv⟩ := (br k).mp kB
    have small (u w s : M.Domain) (uk : M.mem u k)
        (us : M.PairMember J u s f) (ws : M.PairMember J w s g) : u = w := by
      apply Classical.byContradiction
      intro nuw
      have uB := (br u).mpr ⟨ff.input_mem_of_pairMember us,w,gf.input_mem_of_pairMember ws,
        s,ff.output_mem_of_pairMember us,us,ws,nuw⟩
      rcases least u uB with eq | ku
      · exact KP.mem_irrefl_d kp k (eq.symm ▸ uk)
      · exact KP.mem_irrefl_d kp k ((oa.mem ka).transitive u uk k ku)
    apply nkv
    apply z.1.eq_of_same_members k v
    intro u
    constructor
    · intro uk
      obtain ⟨s,_,us⟩ := ff.2.2 u (oa.transitive k ka u uk)
      obtain ⟨w,ws⟩ := matchF us
      have wv := (strict u k w v s t us kt ws vt).mp uk
      exact (small u w s uk us ws).symm ▸ wv
    · intro uv
      obtain ⟨s,_,us⟩ := gf.2.2 u (ob.transitive v vb u uv)
      obtain ⟨w,ws⟩ := matchG us
      have wk := (strict w k u v s t ws kt us vt).mpr uv
      exact (small w u s wk ws us) ▸ wk
  apply z.1.eq_of_same_members a b
  intro i
  constructor
  · intro ia
    obtain ⟨x,_,ix⟩ := ff.2.2 i ia
    obtain ⟨j,jx⟩ := matchF ix
    exact (matched_eq i j x ix jx).symm ▸ gf.input_mem_of_pairMember jx
  · intro ib
    obtain ⟨x,_,ix⟩ := gf.2.2 i ib
    obtain ⟨j,jx⟩ := matchG ix
    exact matched_eq j i x jx ix ▸ ff.input_mem_of_pairMember jx


set_predicate OrderCodeFamily / orderCodeFamily_m (η P a B) in M :=
  ⟪∀ T, T ∈ B ↔ T ∈ P ∧ RankOrdinalCode(η,a,T)⟫

/-- The actual nonempty family of low-rank ordinal order codes for
each a<η⁺. These are collected canonically by Separation, not by
choosing one code per ordinal. -/
theorem ordinal_code_family_table
    {η μ A P W : M.Domain} (lim : M.IsLimitOrdinal η)
    (succ : M.IsCardinalSuccessor J μ η)
    (rankA : V_d J η A) (pow : M.IsPowerSetOf P A)
    (pW : M.IsPowerSetOf W P) :
    ∃ g, M.IsSetFunctionFromTo J g μ W ∧
      (∀ a B, M.PairMember J a B g → OrderCodeFamily (M := M) η P a B) ∧
      (∀ a B, M.PairMember J a B g → ∃ T, M.mem T B) := by
  have row (a : M.Domain) : ∃ B, OrderCodeFamily (M := M) η P a B := by
    obtainₛ B,br := ⟪T ∈ P | RankOrdinalCode(η,a,T)⟫
    exact ⟨B,br⟩
  obtainₛ (point) g,gf,gr := ⟪a ∈ μ ↦ B ∈ W | OrderCodeFamily(η,P,a,B)⟫ using J
  case unique =>
    intro a _ B C br cr
    exact z.1.eq_of_same_members B C (fun x => (br x).trans (cr x).symm)
  case bound =>
    intro a B _ br
    exact (pW B).mpr (fun x xb => ((br x).mp xb).1)
  refine ⟨g,gf,fun a B aB => ((gr a B).mp aB).2,fun a B aB => ?_⟩
  obtain ⟨T,TP,tc⟩ := ordinal_below_successor_has_low_rank_order_code z lim succ
    (gf.input_mem_of_pairMember aB) rankA pow
  exact ⟨T,(((gr a B).mp aB).2 T).mpr ⟨TP,tc⟩⟩

/-- Equality in the actual reduced power: there is one internally
large agreement set. -/
def RankReducedEqual (U f g : M.Domain) : Prop :=
  ∃ L, M.mem L U ∧ ∀ a, M.mem a L → ∃ v,
    M.PairMember J a v f ∧ M.PairMember J a v g

/-- Membership in the actual reduced power: one internally large set
on which the two actual values stand in membership. -/
def RankReducedMember (U f g : M.Domain) : Prop :=
  ∃ L, M.mem L U ∧ ∀ a, M.mem a L → ∃ v w,
    M.PairMember J a v f ∧ M.PairMember J a w g ∧ M.mem v w

/-- Structural, unconditional failure of extensionality for the actual
rank-(η+2) reduced power at a high-complete ultrafilter on η⁺:
the code-family function and the constant-empty function represent
distinct classes, and neither has *any* member representative. This
uses only the actual rank hierarchy and the ordinal completeness of
the single given filter. It does not contradict ordinal reduced
well-foundedness. -/
theorem singular_asc_successor_rank_reduced_nonextensional
    {ω η μ A U : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (wη : M.mem ω η)
    (asc : AlmostSupercompactLimit z ω η)
    (succ : M.IsCardinalSuccessor J μ η)
    (rankA : V_d J η A)
    (ult : Maximal_d (ℳ := M) μ U)
    (complete : OrdComplete z μ U) (free : Nonprincipal μ U) :
    ∃ η₁ η₂ P W f e,
      M.SuccessorOf η₁ η ∧ M.SuccessorOf η₂ η₁ ∧
      V_d J η₁ P ∧ V_d J η₂ W ∧
      M.IsSetFunctionFromTo J f μ W ∧ M.IsSetFunctionFromTo J e μ W ∧
      ¬ RankReducedEqual z U f e ∧
      (∀ X h, M.IsSetFunctionFromTo J h μ X →
        ¬ RankReducedMember z U h f ∧ ¬ RankReducedMember z U h e) := by
  let kp := ZF.modelsKP z
  have lim := asc_threshold_is_limit z oe wη asc
  have om := succ.1.1
  have em := succ.2.1
  obtainₛ η₁,ss := ⟪succₛ(η)⟫
  have o₁ := KP.successor_isOrdinal kp oe ss
  obtainₛ η₂,tt := ⟪succₛ(η₁)⟫
  have o₂ := KP.successor_isOrdinal kp o₁ tt
  obtain ⟨P,rankP⟩ := ZF.v_exists_l J z o₁
  obtain ⟨W,rankW⟩ := ZF.v_exists_l J z o₂
  have pow := ZF.v_successor_l J z rankA rankP ss
  have pW := ZF.v_successor_l J z rankP rankW tt
  obtain ⟨f,ff,fr,ne⟩ := ordinal_code_family_table z lim succ rankA pow pW
  obtain ⟨d,de,_⟩ := hw.1.1
  have dP := (pow d).mpr (fun x xd => (de x xd).elim)
  have dW := (pW d).mpr (fun x xd => (de x xd).elim)
  obtainₛ e,ef,er := ⟪a ∈ μ ↦ B ∈ W | B = d⟫ using J
  refine ⟨η₁,η₂,P,W,f,e,ss,tt,rankP,rankW,ff,ef,?_,fun X h hf => ⟨?_,?_⟩⟩
  · rintro ⟨L,LU,read⟩
    obtain ⟨a,aL⟩ := ult.2.1 L LU
    obtain ⟨B,aB,ae⟩ := read a aL
    obtain ⟨T,TB⟩ := ne a B aB
    exact de T (((er a B).mp ae).2 ▸ TB)
  · rintro ⟨L,LU,read⟩
    obtainₛ h',h'f,h'r := ⟪a ∈ μ ↦ B ∈ P | SurjectionRestrictedRow(h,P,d,a,B)⟫ using J
    · intro a _
      by_cases ex : ∃ B, M.mem B P ∧ M.PairMember J a B h
      · exact ex.imp fun _ h => .inl h
      · exact ⟨d,.inr ⟨fun _ => Iff.rfl,ex⟩⟩
    · intro a _ B T hb ht
      rcases hb with ⟨BP,aB⟩ | ⟨be,no⟩ <;> rcases ht with ⟨TP,aT⟩ | ⟨te,no'⟩
      · exact hf.1.2 a B T aB aT
      · exact (no' ⟨B,BP,aB⟩).elim
      · exact (no ⟨T,TP,aT⟩).elim
      · exact z.1.eq_of_same_members B T (fun x => (be x).trans (te x).symm)
    · intro a B _ h
      exact h.elim And.left (fun q => (z.1.eq_of_same_members B d q.1).symm ▸ dP)
    obtain ⟨T,K,TP,KU,constant⟩ := powerset_of_asc_rank_functions_constant z hw oe wη asc
      om em rankA pow ult complete h'f
    obtain ⟨N,NU,nL,nK⟩ := ult.1.2.2.2 L K LU KU
    have cert (a : M.Domain) (aN : M.mem a N) : RankOrdinalCode (M := M) η a T := by
      obtain ⟨v,B,av,aB,vB⟩ := read a (nL a aN)
      have row := fr a B aB v |>.mp vB
      have av' := (h'r a v).mpr ⟨hf.input_mem_of_pairMember av,.inl ⟨row.1,av⟩⟩
      have eq := h'f.1.2 a v T av' (constant a (nK a aN))
      exact eq ▸ row.2
    obtain ⟨a,aN⟩ := ult.2.1 N NU
    have aμ := ult.1.1 N NU a aN
    exact free N a NU aμ (fun b bN => low_rank_order_code_ordinal_unique z
      (om.mem (ult.1.1 N NU b bN)) (om.mem aμ) (cert b bN) (cert a aN))
  · rintro ⟨L,LU,read⟩
    obtain ⟨a,aL⟩ := ult.2.1 L LU
    obtain ⟨v,B,_,aB,vB⟩ := read a aL
    exact de v (((er a B).mp aB).2 ▸ vB)


/-- The bad extensionality behavior occurs under the original rank
Berkeley hypotheses, at *every* sufficiently high singular ASC
successor. This is not an extra model assumption or a failure of
wellfoundedness of the ordinal reduced power. -/
theorem rankBerkeley_eventual_singular_asc_rank_reduced_nonextensional
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ η μ, M.mem bound η → M.IsSingularCardinal J η →
        AlmostSupercompactLimit z ω η → M.IsCardinalSuccessor J μ η →
        ∃ U η₁ η₂ P W f e, M.IsRegularCardinal J μ ∧
          Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U ∧
          (∀ C, Oc_club_d μ C → M.mem C U) ∧
          M.SuccessorOf η₁ η ∧ M.SuccessorOf η₂ η₁ ∧
          V_d J η₁ P ∧ V_d J η₂ W ∧
          M.IsSetFunctionFromTo J f μ W ∧ M.IsSetFunctionFromTo J e μ W ∧
          ¬ RankReducedEqual z U f e ∧
          (∀ X h, M.IsSetFunctionFromTo J h μ X →
            ¬ RankReducedMember z U h f ∧ ¬ RankReducedMember z U h e) := by
  obtain ⟨b,ob,lb,atoms⟩ := eventual_singular_asc_successor_full_atoms z hw rb
  refine ⟨b,ob,lb,fun η μ bη sing asc succ => ?_⟩
  have oe := sing.1.1
  have we := oe.transitive b bη ω (ob.transitive lam lb ω rb.2.1)
  have wμ := succ.1.1.transitive η succ.2.1 ω we
  obtain ⟨reg,get⟩ := atoms η μ bη sing asc succ
  have st : Oc_stationary_d μ μ := ⟨fun _ h => h,fun C cc => by
    obtain ⟨x,xc⟩ := cc.2 ω wμ
    exact ⟨x,cc.1.1 x xc.1,xc.1⟩⟩
  obtain ⟨B,U,_,_,sl,ult,cp⟩ := get μ st
  obtain ⟨A,rankA⟩ := ZF.v_exists_l J z oe
  obtain ⟨η₁,η₂,P,W,f,e,ss,tt,rP,rW,ff,ef,ne,no⟩ :=
    singular_asc_successor_rank_reduced_nonextensional z hw oe we asc succ rankA ult cp
      (high_complete_club_atom_nonprincipal z reg ult sl)
  exact ⟨U,η₁,η₂,P,W,f,e,reg,ult,cp,
    fun C cc => (sl C).mpr ⟨cc.1.1,C,cc,fun _ _ h => h⟩,
    ss,tt,rP,rW,ff,ef,ne,no⟩


/-- Rank Berkeley forces unboundedly many genuine NORMAL ultrafilters
whose actual rank reduced powers fail extensionality. The singular ASC
predecessor may have any prescribed regular cofinality. -/
theorem rankBerkeley_unbounded_normal_rank_reduced_nonextensional
    {ω lam κ b : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (rk : M.IsRegularCardinal J κ)
    (ob : M.IsOrdinal b) :
    ∃ η μ U η₁ η₂ P W f e, M.mem b η ∧ M.IsCofinality J κ η ∧
      M.IsSingularCardinal J η ∧ AlmostSupercompactLimit z ω η ∧
      M.IsCardinalSuccessor J μ η ∧ M.IsRegularCardinal J μ ∧
      StratumNormalMeasure J μ U ∧ OrdComplete z μ U ∧
      M.SuccessorOf η₁ η ∧ M.SuccessorOf η₂ η₁ ∧ V_d J η₁ P ∧ V_d J η₂ W ∧
      M.IsSetFunctionFromTo J f μ W ∧ M.IsSetFunctionFromTo J e μ W ∧
      ¬ RankReducedEqual z U f e ∧
      (∀ X h, M.IsSetFunctionFromTo J h μ X →
        ¬ RankReducedMember z U h f ∧ ¬ RankReducedMember z U h e) := by
  obtain ⟨c,oc,lc,full⟩ := eventual_singular_asc_successor_nonstationary_complete z hw rb
  obtainₛ S,s := ⟪{c,c}⟫
  obtain ⟨d,od,bd,up⟩ := ordinal_member_bound z ob S
  have cd := up c ((s c).mpr (.inl rfl)) oc
  obtain ⟨η,μ,_,_,_,de,_,cf,sing,asc,_,_,_,_,succ,reg,_,_⟩ :=
    singular_spectrum_fixed_points_at_every_regular_cofinality z hw rb rk od
  have oe := sing.1.1
  have ce := oe.transitive d de c cd
  have we := oe.transitive c ce ω (oc.transitive lam lc ω rb.2.1)
  obtain ⟨_,⟨U,nm⟩,_,_⟩ := full η μ ce sing asc succ
  have ult : Maximal_d (ℳ := M) μ U := ⟨nm.1,nm.2.1,nm.2.2.1⟩
  have cp := normal_ultra_complete z reg ult nm.2.2.2.1 nm.2.2.2.2
  have free : Nonprincipal μ U := fun B a BU am one => by
    obtain ⟨x,xB,ax⟩ := uniform_of_contains_clubs z reg ult.1 ult.2.1 nm.2.2.2.2 B a BU am
    exact KP.mem_irrefl_d (ZF.modelsKP z) a (one x xB ▸ ax)
  obtain ⟨A,rankA⟩ := ZF.v_exists_l J z oe
  obtain ⟨η₁,η₂,P,W,f,e,ss,tt,rP,rW,ff,ef,ne,no⟩ :=
    singular_asc_successor_rank_reduced_nonextensional z hw oe we asc succ rankA ult cp free
  exact ⟨η,μ,U,η₁,η₂,P,W,f,e,oe.transitive d de b bd,cf,sing,asc,succ,reg,nm,cp,
    ss,tt,rP,rW,ff,ef,ne,no⟩

#print axioms powerset_of_asc_rank_functions_constant
#print axioms ordinal_below_successor_has_low_rank_order_code
#print axioms low_rank_order_code_ordinal_unique
#print axioms ordinal_code_family_table
#print axioms singular_asc_successor_rank_reduced_nonextensional
#print axioms rankBerkeley_eventual_singular_asc_rank_reduced_nonextensional
#print axioms rankBerkeley_unbounded_normal_rank_reduced_nonextensional
end Goldberg.Internal
