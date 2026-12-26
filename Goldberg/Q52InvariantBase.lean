import Goldberg.Q52InvariantTrace
import Goldberg.Q52CompatibleExtension

/-! Actual image-intersection base of a fixed family of embeddings.
Using partial surjections from one limit rank avoids any regularity
assumption on the rank height and simplifies the weak-collection
closure argument. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate Q52PartialOnto / q52PartialOnto_m (Z S D f) in M :=
  ⟪D ⊆ Z ∧ fn0_sat_l(D,S,f) ∧ ∀ y ∈ S, ∃ x ∈ D, rd_entry0_sat_l(x,y,f)⟫
set_predicate Q52ImageSmallFamily / q52ImageSmallFamily_m (Z E S) in M :=
  ⟪S ⊆ E ∧ ∃ D f, Q52PartialOnto(Z,S,D,f)⟫
set_predicate Q52CommonImageBelow / q52CommonImageBelow_m (δ S X) in M :=
  ⟪X ⊆ δ ∧ ∀ i ∈ δ, (∀ j ∈ S, ∃ t ∈ δ, rd_entry0_sat_l(t,i,j)) → i ∈ X⟫
set_predicate Q52ImageFilter / q52ImageFilter_m (δ Z E G) in M :=
  ⟪∀ X, X ∈ G ↔ X ⊆ δ ∧ ∃ S, Q52ImageSmallFamily(Z,E,S) ∧ Q52CommonImageBelow(δ,S,X)⟫
set_predicate Q52ImageWitness / q52ImageWitness_m (Z E w S D f) in M :=
  ⟪∃ p, kpair0_sat_l(w,S,p) ∧ kpair0_sat_l(p,D,f) ∧ S ⊆ E ∧ Q52PartialOnto(Z,S,D,f)⟫
private set_predicate UnionWitnessDomain / unionWitnessDomain_m (Z E H h p) in M :=
  ⟪∃ w ∈ H, ∃ v x S D f, rd_entry0_sat_l(w,v,h) ∧ x ∈ D ∧
    kpair0_sat_l(p,v,x) ∧ Q52ImageWitness(Z,E,w,S,D,f)⟫
private set_predicate UnionWitnessValue / unionWitnessValue_m (Z E H h p y) in M :=
  ⟪∃ w ∈ H, ∃ v x S D f, rd_entry0_sat_l(w,v,h) ∧ x ∈ D ∧
    kpair0_sat_l(p,v,x) ∧ Q52ImageWitness(Z,E,w,S,D,f) ∧ rd_entry0_sat_l(x,y,f)⟫

/-- Union of an actual family of encoded partial-surjection witnesses.
The collection pool itself injects into the rank Z; ordered pairs of
its labels and individual preimages remain in Z, so the union still
has a partial surjection from Z. -/
theorem union_partial_onto_witnesses
    {θ Z E H h : M.Domain}
    (rank : V_d J θ Z) (lim : M.IsLimitOrdinal θ)
    (hi : M.IsSetInjectionFromTo J h H Z)
    (_valid : ∀ w, M.mem w H → ∃ S D f, Q52ImageWitness (M := M) Z E w S D f) :
    ∃ U, Q52ImageSmallFamily (M := M) Z E U ∧
      ∀ y, M.mem y U ↔ ∃ w, M.mem w H ∧ ∃ S D f,
        Q52ImageWitness (M := M) Z E w S D f ∧ M.mem y S := by
  let kp := ZF.modelsKP z
  have unique {w S D f S' D' f' : M.Domain}
      (a : Q52ImageWitness (M := M) Z E w S D f)
      (b : Q52ImageWitness (M := M) Z E w S' D' f') : S=S' ∧ D=D' ∧ f=f' := by
    obtain ⟨p,wp,pdf,_⟩ := a
    obtain ⟨q,wq,qdf,_⟩ := b
    obtain ⟨es,rfl⟩ := kpair_injective_l M wp wq
    exact ⟨es,kpair_injective_l M pdf qdf⟩
  obtainₛ U,uU := ⟪y ∈ E | ∃ w ∈ H, ∃ S D f, Q52ImageWitness(Z,E,w,S,D,f) ∧ y ∈ S⟫
  have read y : M.mem y U ↔ ∃ w, M.mem w H ∧ ∃ S D f,
      Q52ImageWitness (M := M) Z E w S D f ∧ M.mem y S :=
    (uU y).trans ⟨And.right,fun q => by
      obtain ⟨w,wh,S,D,f,ww,ys⟩ := q
      exact ⟨ww.choose_spec.2.2.1 y ys,w,wh,S,D,f,ww,ys⟩⟩
  obtainₛ Q,qQ := ⟪p ∈ Z | UnionWitnessDomain(Z,E,H,h,p)⟫ using J
  obtainₛ g,gg,gr := ⟪p ∈ Q ↦ y ∈ U | UnionWitnessValue(Z,E,H,h,p,y)⟫ using J
  case total =>
    intro p pq
    obtain ⟨w,wh,v,x,S,D,f,wv,xd,pvx,ww⟩ := ((qQ p).mp pq).2
    obtain ⟨y,_,xy⟩ := (fn0_function_l kp ww.choose_spec.2.2.2.2.1).2.2 x xd
    exact ⟨y,w,wh,v,x,S,D,f,wv,xd,pvx,ww,xy⟩
  case unique =>
    intro p _ y y' ay ay'
    obtain ⟨w,wh,v,x,S,D,f,wv,xd,pvx,ww,xy⟩ := ay
    obtain ⟨w',wh',v',x',S',D',f',wv',xd',pvx',ww',xy'⟩ := ay'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pvx pvx'
    have ew := hi.2 w w' v wv wv'
    subst w'
    obtain ⟨rfl,rfl,rfl⟩ := unique ww ww'
    exact (fn0_function_l kp ww.choose_spec.2.2.2.2.1).1.2 x y y' xy xy'
  case bound =>
    intro p y _ yy
    obtain ⟨w,wh,v,x,S,D,f,wv,xd,pvx,ww,xy⟩ := yy
    exact (read y).mpr ⟨w,wh,S,D,f,ww,
      (fn0_function_l kp ww.choose_spec.2.2.2.2.1).output_mem_of_pairMember xy⟩
  refine ⟨U,⟨fun y yu => ((uU y).mp yu).1,?_⟩,read⟩
  refine ⟨Q,g,fun p pq => ((qQ p).mp pq).1,fn0_of_function_l kp gg,fun y yu => ?_⟩
  obtain ⟨w,wh,S,D,f,ww,ys⟩ := (read y).mp yu
  obtain ⟨v,vz,wv⟩ := hi.1.2.2 w wh
  obtain ⟨x,xd,xy⟩ := ww.choose_spec.2.2.2.2.2 y ys
  have xz := ww.choose_spec.2.2.2.1 x xd
  obtain ⟨p,pvx⟩ := (J).total v x
  have pz := ZF.v_kpair_mem_l z lim rank vz xz pvx
  have pq := (qQ p).mpr ⟨pz,w,wh,v,x,S,D,f,wv,xd,pvx,ww⟩
  exact ⟨p,pq,(gr p y).mpr ⟨pq,w,wh,v,x,S,D,f,wv,xd,pvx,ww,xy⟩⟩

#print axioms union_partial_onto_witnesses

private set_predicate ImageWitnessAt / imageWitnessAt_m (δ Z E f i w) in M :=
  ⟪∃ S D g, Q52ImageWitness(Z,E,w,S,D,g) ∧
    ∀ X, rd_entry0_sat_l(i,X,f) → Q52CommonImageBelow(δ,S,X)⟫
private set_predicate ImageWitnessPool / imageWitnessPool_m (δ Z E W f i T) in M :=
  ⟪∀ w, w ∈ T ↔ w ∈ W ∧ ImageWitnessAt(δ,Z,E,f,i,w)⟫

include z in
/-- The empty family is small, so the image base always contains
the whole ordinal. -/
theorem empty_image_small_family {Z E : M.Domain} :
    ∃ S, Q52ImageSmallFamily (M := M) Z E S ∧ ∀ x, ¬ M.mem x S := by
  obtainₛ e,he := ⟪∅[M]⟫
  obtainₛ f,ff,fr := ⟪x ∈ e ↦ y ∈ e | y = x⟫ using J
  exact ⟨e,⟨fun x xe => (he x xe).elim,e,f,
    (fun x xe => (he x xe).elim),fn0_of_function_l (ZF.modelsKP z) ff,
    (fun y ye => (he y ye).elim)⟩,he⟩

include z in
/-- The exact image filter is an actual subset of the powerset. -/
theorem actual_image_filter_exists (δ Z E : M.Domain) :
    ∃ G, Q52ImageFilter (M := M) δ Z E G := by
  obtainₛ P,pP := ⟪𝒫(δ)⟫
  obtainₛ G,gG := ⟪X ∈ P | ∃ S, Q52ImageSmallFamily(Z,E,S) ∧ Q52CommonImageBelow(δ,S,X)⟫
  exact ⟨G,fun X => (gG X).trans ⟨fun ⟨xp,h⟩ => ⟨(pP X).mp xp,h⟩,
    fun ⟨xd,h⟩ => ⟨(pP X).mpr xd,h⟩⟩⟩

/-- Closure of the image base under every actual family whose index
embeds as an initial subset of the collection index. The witnesses
are bounded by a single actual set of triples, and the collection
pool injects into Z, so the union is still a partial image of Z. -/
theorem image_filter_meet_of_collection
    {δ θ Z E G ε K γ f : M.Domain}
    (rank : V_d J θ Z) (lim : M.IsLimitOrdinal θ)
    (kz : M.MemberSubset K Z) (γε : M.MemberSubset γ ε)
    (read : Q52ImageFilter (M := M) δ Z E G)
    (ff : M.IsSetFunctionFromTo J f γ G)
    (collect : ∀ H g, M.IsSetFunctionFromTo J g ε H →
      (∀ i T, M.PairMember J i T g → ∃ y, M.mem y T) →
      ∃ H', M.CardinalLessOrEqual J H' K ∧
        (∀ i T, M.PairMember J i T g → ∃ y, M.mem y H' ∧ M.mem y T)) :
    ∃ X, M.mem X G ∧ ∀ i B, M.mem i γ → M.PairMember J i B f → M.MemberSubset X B := by
  let kp := ZF.modelsKP z
  obtainₛ PE,pE := ⟪𝒫(E)⟫
  obtainₛ PZ,pZ := ⟪𝒫(Z)⟫
  obtainₛ Q,qQ := ⟪Z × E⟫ using J
  obtainₛ PQ,pQ := ⟪𝒫(Q)⟫
  obtainₛ W₀,w₀ := ⟪PZ × PQ⟫ using J
  obtainₛ W,wW := ⟪PE × W₀⟫ using J
  have pack (S D g : M.Domain) (se : M.MemberSubset S E)
      (onto : Q52PartialOnto (M := M) Z S D g) :
      ∃ w, M.mem w W ∧ Q52ImageWitness (M := M) Z E w S D g := by
    obtain ⟨p,pt⟩ := (J).total D g
    obtain ⟨w,wt⟩ := (J).total S p
    have gPQ : M.mem g PQ := (pQ g).mpr (fun t tg => by
      have fn := fn0_function_l kp onto.2.1
      obtain ⟨x,y,pair⟩ := fn.1.1 t tg
      have edge : M.PairMember J x y g := ⟨t,pair,tg⟩
      exact (qQ t).mpr ⟨x,onto.1 x (fn.input_mem_of_pairMember edge),
        y,se y (fn.output_mem_of_pairMember edge),pair⟩)
    exact ⟨w,(wW w).mpr ⟨S,(pE S).mpr se,p,
      (w₀ p).mpr ⟨D,(pZ D).mpr onto.1,g,gPQ,pt⟩,wt⟩,p,wt,pt,se,onto⟩
  have choices (i : M.Domain) : ∃ T, ImageWitnessPool (M := M) δ Z E W f i T ∧ ∃ w, M.mem w T := by
    obtainₛ T,tT := ⟪w ∈ W | ImageWitnessAt(δ,Z,E,f,i,w)⟫
    refine ⟨T,tT,?_⟩
    by_cases ig : M.mem i γ
    · obtain ⟨X,xg,ix⟩ := ff.2.2 i ig
      obtain ⟨_,S,small,base⟩ := (read X).mp xg
      obtain ⟨se,D,g,onto⟩ := small
      obtain ⟨w,ww,valid⟩ := pack S D g se onto
      exact ⟨w,(tT w).mpr ⟨ww,S,D,g,valid,fun Y iy => (ff.1.2 i X Y ix iy) ▸ base⟩⟩
    · obtain ⟨S,⟨se,D,g,onto⟩,_⟩ := empty_image_small_family z (Z := Z) (E := E)
      obtain ⟨w,ww,valid⟩ := pack S D g se onto
      exact ⟨w,(tT w).mpr ⟨ww,S,D,g,valid,fun Y iy => (ig (ff.input_mem_of_pairMember iy)).elim⟩⟩
  obtainₛ PW,pW := ⟪𝒫(W)⟫
  obtainₛ (point) m,mf,mr := ⟪i ∈ ε ↦ T ∈ PW | ImageWitnessPool(δ,Z,E,W,f,i,T)⟫
  case unique =>
    intro i _ T U t u
    exact z.1.eq_of_same_members T U (fun w => (t w).trans (u w).symm)
  case bound =>
    intro i T _ t
    exact (pW T).mpr (fun w wt => ((t w).mp wt).1)
  obtain ⟨H,⟨h,hi⟩,hit⟩ := collect PW m mf (fun i T it => by
    obtain ⟨V,vt,ne⟩ := choices i
    have eq := z.1.eq_of_same_members V T (fun w => (vt w).trans (((mr i T).mp it).2 w).symm)
    exact eq ▸ ne)
  obtainₛ H',hH := ⟪w ∈ H | ∃ S D g, Q52ImageWitness(Z,E,w,S,D,g)⟫
  obtain ⟨e,ei⟩ := ZF.exists_inclusionInjection z J (fun w wh => ((hH w).mp wh).1)
  obtain ⟨v,vi⟩ := ZF.exists_compositionInjection z J ei hi
  obtain ⟨t,ti⟩ := ZF.exists_inclusionInjection z J kz
  obtain ⟨h',h'i⟩ := ZF.exists_compositionInjection z J vi ti
  obtain ⟨U,smallU,uU⟩ := union_partial_onto_witnesses z rank lim h'i
    (fun w wh => ((hH w).mp wh).2)
  obtainₛ X,xX := ⟪i ∈ δ | ∀ j ∈ U, ∃ t ∈ δ, rd_entry0_sat_l(t,i,j)⟫ using J
  refine ⟨X,(read X).mpr ⟨(fun i ix => ((xX i).mp ix).1),U,smallU,
    (fun i ix => ((xX i).mp ix).1),fun i id h => (xX i).mpr ⟨id,h⟩⟩,fun i B ig ib y yx => ?_⟩
  obtain ⟨T,_,it⟩ := mf.2.2 i (γε i ig)
  obtain ⟨w,wh,wt⟩ := hit i T it
  obtain ⟨_,S,D,g,valid,base⟩ := (((mr i T).mp it).2 w).mp wt
  exact (base B ib).2 y ((xX y).mp yx).1 (fun j js => ((xX y).mp yx).2 j
    ((uU j).mpr ⟨w,(hH w).mpr ⟨wh,S,D,g,valid⟩,S,D,g,valid,js⟩))

/-- Actual properness and completeness of the base under the same
collection hypothesis, once every basis refinement is positive for
a fixed proper filter. -/
theorem image_filter_complete_and_compatible
    {ω δ θ Z E G F ε K : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal ε) (we : M.mem ω ε)
    (rank : V_d J θ Z) (lim : M.IsLimitOrdinal θ) (kz : M.MemberSubset K Z)
    (read : Q52ImageFilter (M := M) δ Z E G)
    (ff : IsFilter_d (ℳ := M) δ F)
    (positive : ∀ X S, Q52ImageSmallFamily (M := M) Z E S →
      Q52CommonImageBelow (M := M) δ S X → Q52Positive (M := M) δ F X)
    (collect : ∀ H g, M.IsSetFunctionFromTo J g ε H →
      (∀ i T, M.PairMember J i T g → ∃ y, M.mem y T) →
      ∃ H', M.CardinalLessOrEqual J H' K ∧
        (∀ i T, M.PairMember J i T g → ∃ y, M.mem y H' ∧ M.mem y T)) :
    IsFilter_d (ℳ := M) δ G ∧ Proper_d G ∧ OrdComplete z ε G ∧
      ∀ X, M.mem X G → Q52Positive (M := M) δ F X := by
  obtain ⟨S,small,empty⟩ := empty_image_small_family z (Z := Z) (E := E)
  have top : M.mem δ G := (read δ).mpr ⟨fun _ h => h,S,small,(fun _ h => h),fun i id _ => id⟩
  have compat (X : M.Domain) (xg : M.mem X G) : Q52Positive (M := M) δ F X := by
    obtain ⟨_,S,small,base⟩ := (read X).mp xg
    exact positive X S small base
  refine ⟨⟨fun X xg => ((read X).mp xg).1,top,?_,?_⟩,
    fun X xg => ((compat X xg).2 δ ff.2.1).imp (fun x h => h.1),?_,compat⟩
  · intro B C bg bc cd
    obtain ⟨_,S,small,base⟩ := (read B).mp bg
    exact (read C).mpr ⟨cd,S,small,cd,fun i id h => bc i (base.2 i id h)⟩
  · intro B C bg cg
    obtain ⟨e,he,ew⟩ := hw.1.1
    obtain ⟨s,es,sw⟩ := hw.1.2 e ew
    have ee := oe.transitive ω we e ew
    have se := oe.transitive ω we s sw
    have ne : s ≠ e := fun eq => he e (eq ▸ es.predecessor_mem)
    obtainₛ f,fg,fr := ⟪i ∈ ε ↦ X ∈ G | (i = e ∧ X = B) ∨ (i ≠ e ∧ X = C)⟫ using J
    case total =>
      intro i ie
      by_cases eq : i = e
      · exact ⟨B,.inl ⟨eq,rfl⟩⟩
      · exact ⟨C,.inr ⟨eq,rfl⟩⟩
    case unique =>
      intro i _ X Y x y
      rcases x with x | x <;> rcases y with y | y
      · exact x.2.trans y.2.symm
      · exact (y.1 x.1).elim
      · exact (x.1 y.1).elim
      · exact x.2.trans y.2.symm
    case bound =>
      intro i X _ x
      exact x.elim (fun h => h.2.symm ▸ bg)
        (fun h => h.2.symm ▸ cg)
    obtain ⟨X,xg,all⟩ := image_filter_meet_of_collection z rank lim kz (fun _ h => h) read fg collect
    exact ⟨X,xg,all e B ee ((fr e B).mpr ⟨ee,.inl ⟨rfl,rfl⟩⟩),
      all s C se ((fr s C).mpr ⟨se,.inr ⟨ne,rfl⟩⟩)⟩
  · intro γ f γε fG
    exact image_filter_meet_of_collection z rank lim kz (oe.transitive γ γε) read fG collect

#print axioms image_filter_meet_of_collection
#print axioms image_filter_complete_and_compatible

/-- The image base is compatible with an invariant highly complete
well-founded filter. The partial surjection of any small embedding
family gives the required powerset injection into P(Z); the
Ketonen no-self-descent theorem then yields common fixed points. -/
theorem invariant_image_basis_positive
    {ω α V δ ξ μ F E Z PZ : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (od : M.IsOrdinal δ) (om : M.IsOrdinal μ)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (fwf : KetWfFilter (M := M) δ F) (complete : OrdComplete z μ F)
    (pZ : M.IsPowerSetOf PZ Z) (small : ¬ M.CardinalLessOrEqual J μ PZ)
    (maps : ∀ j, M.mem j E → ∃ c R, Smem_d J c V R ∧
      Smap_d J ω c c V V j ∧ Rd_entry_d δ δ j ∧ Rd_entry_d F F j) :
    ∀ X S, Q52ImageSmallFamily (M := M) Z E S →
      Q52CommonImageBelow (M := M) δ S X → Q52Positive (M := M) δ F X := by
  intro X S sm base
  obtain ⟨se,D,f,dz,ff,onto⟩ := sm
  have fn := fn0_function_l (ZF.modelsKP z) ff
  obtainₛ PS,pS := ⟪𝒫(S)⟫
  obtainₛ PD,pD := ⟪𝒫(D)⟫
  have surj : M.IsSetSurjectiveOnto J f D S := fun y ys => onto y ys
  obtain ⟨g,gi⟩ := power_preimage_injection_of_onto z fn surj pS pD
  have pdz : M.MemberSubset PD PZ := fun B bp => (pZ B).mpr (fun x xb => dz x ((pD B).mp bp x xb))
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J pdz
  obtain ⟨v,vi⟩ := ZF.exists_compositionInjection z J gi hi
  have no : ¬ M.CardinalLessOrEqual J μ PS := fun ⟨e,ei⟩ =>
    small (ZF.exists_compositionInjection z J ei vi)
  obtain ⟨C,hC,positive⟩ := invariant_embedding_common_fixed_positive z hw rk lim od om
    oξ ξV test fwf complete pS no (fun j js => maps j (se j js))
  refine ⟨base.1,fun B bf => ?_⟩
  obtain ⟨i,ib,ic⟩ := positive B bf
  obtain ⟨id,fix⟩ := (hC i).mp ic
  exact ⟨i,base.2 i id (fun j js => ⟨i,id,fix j js⟩),ib⟩

include z in
/-- An actual singleton family is small whenever the source rank is
nonempty. This is the seed membership used for saturation. -/
theorem singleton_image_small_family {Z E j : M.Domain}
    (zne : ∃ x, M.mem x Z) (je : M.mem j E) :
    ∃ S, Q52ImageSmallFamily (M := M) Z E S ∧ ∀ t, M.mem t S ↔ t = j := by
  obtainₛ S,sS := ⟪{j,j}⟫
  have read t : M.mem t S ↔ t = j := (sS t).trans ⟨fun h => h.elim id id,Or.inl⟩
  obtain ⟨x,xz⟩ := zne
  obtainₛ D,dD := ⟪{x,x}⟫
  obtainₛ f,ff,fr := ⟪t ∈ D ↦ y ∈ S | y = j⟫ using J
  refine ⟨S,⟨fun t ts => (read t).mp ts |>.symm ▸ je,D,f,?_,fn0_of_function_l (ZF.modelsKP z) ff,?_⟩,read⟩
  · intro t td
    exact ((dD t).mp td).elim (fun eq => eq.symm ▸ xz) (fun eq => eq.symm ▸ xz)
  · intro t ts
    have eq := (read t).mp ts
    have xd := (dD x).mpr (.inl rfl)
    exact ⟨x,xd,(fr x t).mpr ⟨xd,eq⟩⟩

/-- The full invariant image base exists, is ε-complete, and is
compatible with the original μ-complete filter, with μ larger
than the powerset Hartogs cutoff of the fixed source rank. -/
theorem invariant_image_filter_exists_complete
    {ω α V δ ξ μ F E θ Z PZ ε K : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (od : M.IsOrdinal δ) (om : M.IsOrdinal μ)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (fwf : KetWfFilter (M := M) δ F) (complete : OrdComplete z μ F)
    (pZ : M.IsPowerSetOf PZ Z) (small : ¬ M.CardinalLessOrEqual J μ PZ)
    (oe : M.IsOrdinal ε) (we : M.mem ω ε)
    (rank : V_d J θ Z) (lθ : M.IsLimitOrdinal θ) (kz : M.MemberSubset K Z)
    (maps : ∀ j, M.mem j E → ∃ c R, Smem_d J c V R ∧
      Smap_d J ω c c V V j ∧ Rd_entry_d δ δ j ∧ Rd_entry_d F F j)
    (collect : ∀ H g, M.IsSetFunctionFromTo J g ε H →
      (∀ i T, M.PairMember J i T g → ∃ y, M.mem y T) →
      ∃ H', M.CardinalLessOrEqual J H' K ∧
        (∀ i T, M.PairMember J i T g → ∃ y, M.mem y H' ∧ M.mem y T)) :
    ∃ G, Q52ImageFilter (M := M) δ Z E G ∧
      IsFilter_d (ℳ := M) δ G ∧ Proper_d G ∧ OrdComplete z ε G ∧
      ∀ X, M.mem X G → Q52Positive (M := M) δ F X := by
  obtain ⟨G,read⟩ := actual_image_filter_exists z δ Z E
  exact ⟨G,read,image_filter_complete_and_compatible z hw oe we rank lθ kz read fwf.1
    (invariant_image_basis_positive z hw rk lim od om oξ ξV test fwf complete pZ small maps) collect⟩

#print axioms invariant_image_basis_positive
#print axioms singleton_image_small_family
#print axioms invariant_image_filter_exists_complete
end Goldberg.Internal
