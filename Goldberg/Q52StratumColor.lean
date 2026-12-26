
import Goldberg.Q52StratumParameters
import Goldberg.Q52FixedStratum
import Goldberg.Q52HighNormalMeasure

set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)
section CoverSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate StratumAtomPiece / stratumAtomPiece_m[𝒞] (γ μ A) in M using I :=
  ⟪Oc_stationary_d(μ,A) ∧ (∀ x ∈ A, isCof(γ,x)) ∧
    ∀ T, T ⊆ μ → ¬ Oc_splits_d(μ,A,T)⟫
set_predicate StratumCoverIndex / stratumCoverIndex_m[𝒞] (γ μ v) in M using I :=
  ⟪∃ L C e, co_inj0_sat_l(L,v,e) ∧ Oc_club_d(μ,C) ∧
    (∀ x ∈ C, isCof(γ,x) → ∃ B ∈ L, x ∈ B) ∧
    ∀ B ∈ L, StratumAtomPiece(γ,μ,B)⟫
set_predicate StratumCoverColor / stratumCoverColor_m[𝒞] (γ μ v) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(v) ∧ StratumCoverIndex(γ,μ,v) ∧
    ∀ t ∈ v, ¬ StratumCoverIndex(γ,μ,t)⟫
end CoverSyntax

/-- The true fixed-stratum theorem, not a choice of representatives, gives a
uniform first-order ordinal coloring into λ. Its value is the *least* ordinal
into which some actual internal family covering the stratum injects. -/
theorem stratum_cover_color_below_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ μ, M.IsRegularCardinal J μ → M.mem b μ →
      ∀ γ, M.IsRegularCardinal J γ → M.mem γ μ →
        ∃ v, (M.mem v lam ∧ StratumCoverColor J γ μ v) ∧
          ∀ w, M.mem w lam ∧ StratumCoverColor J γ μ w → w = v := by
  obtain ⟨b,ob,lb,cover⟩ := fixed_stratum_atomic_cover_of_rankBerkeley z hw rb
  refine ⟨b,ob,lb,fun μ rm bm γ rg gm => ?_⟩
  obtainₛ Z,zr := ⟪x ∈ μ | Formula.satisfies_isCofinality_iff(γ,x)⟫ using J
  obtain ⟨L,C,t,tl,⟨e,inj⟩,cc,coverage,rows,_⟩ :=
    cover μ rm bm γ rg gm Z (fun x xz => (zr x).mp xz)
  have ix : StratumCoverIndex J γ μ t :=
    ⟨L,C,e,(co_inj0_iff_l (ZF.modelsKP z)).mpr inj,cc,
      fun x xc cf => coverage x ((zr x).mpr ⟨cc.1.1 x xc,cf⟩) xc,
      fun A al => ⟨(rows A al).2.1,fun x xa => ((zr x).mp ((rows A al).1 x xa)).2,
         (rows A al).2.2⟩⟩
  obtainₛ S,sr := ⟪v ∈ lam | StratumCoverIndex(γ,μ,v)⟫ using J
  obtain ⟨v,vs,least⟩ := rb.1.least_eq_l z.1 (fun x xs => ((sr x).mp xs).1)
    ⟨t,(sr t).mpr ⟨tl,ix⟩⟩
  obtain ⟨vl,vi⟩ := (sr v).mp vs
  have low : ∀ t, M.mem t v → ¬ StratumCoverIndex J γ μ t := by
    intro t tv ti
    rcases least t ((sr t).mpr ⟨rb.1.transitive v vl t tv,ti⟩) with eq | vt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) v (eq.symm ▸ tv)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) v ((rb.1.mem vl).transitive t tv v vt)
  refine ⟨v,⟨vl,rb.1.mem vl,vi,low⟩,fun w wh => ?_⟩
  obtain ⟨wl,_,wi,wm⟩ := wh
  rcases rb.1.compare_eq_l z.1 wl vl with eq | wv | vw
  · exact eq
  · exact (low w wv wi).elim
  · exact (wm v vw vi).elim

#print axioms stratum_cover_color_below_rankBerkeley

private set_predicate PaddedStratumRow / paddedStratumRow_m (L e i B) in M :=
  ⟪(B ∈ L ∧ rd_entry0_sat_l(B,i,e)) ∨
     ((∀ A ∈ L, ¬ rd_entry0_sat_l(A,i,e)) ∧ ∀ x, x ∉ B)⟫

/-- Invert an actual injection by an internal graph, padding unused indices
by the empty set rather than choosing a representative. Empty rows will never
be selected by a proper ultrafilter. -/
theorem stratum_cover_color_rows {γ μ v : M.Domain}
    (co : StratumCoverColor J γ μ v) :
    ∃ C f P, Oc_club_d μ C ∧ M.IsPowerSetOf P μ ∧ M.IsSetFunctionFromTo J f v P ∧
      (∀ x, M.mem x C → M.IsCofinality J γ x →
        ∃ i X, M.mem i v ∧ M.PairMember J i X f ∧ M.mem x X) ∧
      ∀ i X, M.mem i v → M.PairMember J i X f →
        StratumAtomPiece J γ μ X ∨ ∀ x, ¬ M.mem x X := by
  obtain ⟨_,⟨L,C,e,ic,cc,coverage,good⟩,_⟩ := co
  have inj := (co_inj0_iff_l (ZF.modelsKP z)).mp ic
  obtainₛ P,hp := ⟪𝒫(μ)⟫
  have unique (i A B) (a : PaddedStratumRow (M := M) L e i A)
      (b : PaddedStratumRow (M := M) L e i B) : A = B := by
    rcases a with ⟨al,ai⟩|⟨na,ea⟩ <;> rcases b with ⟨bl,bi⟩|⟨nb,eb⟩
    · exact inj.2 A B i ai bi
    · exact (nb A al ai).elim
    · exact (na B bl bi).elim
    · exact z.1.eq_of_same_members A B fun x => ⟨fun xa => (ea x xa).elim,fun xb => (eb x xb).elim⟩
  obtainₛ (point) f,ff,fr := ⟪i ∈ v ↦ B ∈ P | PaddedStratumRow(L,e,i,B)⟫
  case total =>
    intro i _
    by_cases yes : ∃ A, M.mem A L ∧ M.PairMember J A i e
    · obtain ⟨A,al,ai⟩ := yes
      exact ⟨A,.inl ⟨al,ai⟩⟩
    · obtainₛ B,be := ⟪∅[M]⟫
      exact ⟨B,.inr ⟨fun A al ai => yes ⟨A,al,ai⟩,be⟩⟩
  case bound =>
    intro i A _ ha
    rcases ha with ⟨al,_⟩|⟨_,zA⟩
    · exact (hp A).mpr (good A al).1.1
    · exact (hp A).mpr fun x xa => (zA x xa).elim
  refine ⟨C,f,P,cc,hp,ff,fun x xc cf => ?_,fun i X _ ix => ?_⟩
  · obtain ⟨A,al,xa⟩ := coverage x xc cf
    obtain ⟨i,iv,ai⟩ := inj.1.2.2 A al
    exact ⟨i,A,iv,(fr i A).mpr ⟨iv,.inl ⟨al,ai⟩⟩,xa⟩
  · rcases ((fr i X).mp ix).2 with ⟨xl,_⟩|⟨_,empty⟩
    · exact .inl (good X xl)
    · exact .inr empty

#print axioms stratum_cover_color_rows

/-- The exact remaining ER assumption is homogeneity for the literal,
uniformly definable and provably total color above, not the existence of a
pre-selected family of atomic representatives or an ordinal measure. -/
theorem orbit_seed_selects_stratum_atom_of_homogeneous_color
    {ω lam b v H F : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (vl : M.mem v lam) (φ : Formula 1 1) (closed : φ.FreeClosed)
    (read : Formula.satisfies (stratumUnary H) φ)
    (unique : ∀ H', Formula.satisfies (stratumUnary H') φ → H' = H)
    (big : M.IsSetInjectionFromTo J F lam H)
    (members : ∀ x, M.mem x H → M.mem b x ∧ M.IsRegularCardinal J x)
    (color : ∀ γ μ, M.mem γ H → M.mem μ H → M.mem γ μ → StratumCoverColor J γ μ v) :
    ∃ γ μ ν k U X, M.mem γ H ∧ M.mem μ H ∧ M.mem ν H ∧ M.mem b γ ∧ M.mem γ μ ∧ M.mem μ ν ∧
      M.mem v k ∧ M.mem k lam ∧ Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧
      SeedWeakNormal z μ U ∧ OrdComplete z k U ∧ M.mem X U ∧
      StratumAtomPiece J γ μ X ∧ Oc_slice_d μ X U := by
  obtain ⟨γ,μ,ν,k,U,X,γH,μH,νH,bγ,γμ,μν,vk,kl,ul,clubs,wn,comp,XU,yes⟩ :=
    selected_seed_from_canonical_homogeneous_cover z hw rb vl φ closed read unique big members
      (fun γ μ A => StratumAtomPiece J γ μ A ∨ ∀ x, ¬ M.mem x A)
      (fun γ μ g m gm => stratum_cover_color_rows z (color γ μ g m gm))
  have real := yes.resolve_right (fun empty => by
    obtain ⟨x,hx⟩ := ul.2.1 X XU
    exact empty x hx)
  exact ⟨γ,μ,ν,k,U,X,γH,μH,νH,bγ,γμ,μν,vk,kl,ul,clubs,wn,comp,XU,real,
    ordinary_club_extension_equals_atom ul.1 ul.2.1 clubs XU real.2.2⟩

#print axioms orbit_seed_selects_stratum_atom_of_homogeneous_color

section SparseCutSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate StratumSparseRegular / stratumSparseRegular_m[𝒞] (ω μ) in M using I :=
  ⟪Formula.satisfies_isRegularCardinal_iff(μ) ∧ ∃ η, Formula.satisfies_isOrdinal_iff(η) ∧
    ω ∈ η ∧ η ⊆ μ ∧ AscLimit(ω,η) ∧
    ∀ r ∈ μ, Formula.satisfies_isRegularCardinal_iff(r) → ¬ η ⊆ r⟫
end SparseCutSyntax

/-- No global choice of separating almost-supercompact markers. Use the
class of first true regulars at or above an ASC marker. Above every ordinal
there is such a regular; distinct members have a strict ASC gap on the left. -/
theorem sparse_stratum_regular_unbounded {ω lam : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (b : M.Domain) (ob : M.IsOrdinal b) :
    ∃ μ, M.mem b μ ∧ StratumSparseRegular J ω μ := by
  obtainₛ B,br := ⟪{ω,ω}⟫
  obtain ⟨p,op,bp,up⟩ := ordinal_member_bound z ob B
  have wp := up ω ((br ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  obtain ⟨η,pe,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb op
  obtain ⟨q,eq',rq⟩ := unbounded_regulars_of_rankBerkeley z hw rb η oe
  obtainₛ Q,sq := ⟪succₛ(q)⟫
  have oq := KP.successor_isOrdinal (ZF.modelsKP z) rq.1.1 sq
  obtainₛ A,ar := ⟪r ∈ Q | Formula.satisfies_isRegularCardinal_iff(r) ∧ η ⊆ r⟫ using J
  obtain ⟨μ,ma,min⟩ := oq.least_eq_l z.1 (fun x hx => ((ar x).mp hx).1)
    ⟨q,(ar q).mpr ⟨sq.predecessor_mem,rq,rq.1.1.transitive η eq'⟩⟩
  obtain ⟨mq,rm,em⟩ := (ar μ).mp ma
  refine ⟨μ,em b (oe.transitive p pe b bp),rm,η,oe,oe.transitive p pe ω wp,em,
    (fun i ih α V A he hV lim aV => asc i α V A ih he hV lim aV),?_⟩
  intro r rμ rr er
  rcases min r ((ar r).mpr ⟨oq.transitive μ mq r rμ,rr,er⟩) with e | mr
  · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (e.symm ▸ rμ)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (rm.1.1.transitive r rμ μ mr)

theorem sparse_regular_club_gap {ω γ μ : M.Domain} (hw : M.IsOmega ω)
    (sp : StratumSparseRegular J ω μ) (rγ : M.IsRegularCardinal J γ) (gm : M.mem γ μ) :
    ∃ η F, M.mem γ η ∧ IsFilter_d (ℳ := M) μ F ∧ OrdComplete z η F ∧
      ∀ A, M.mem A F ↔ M.MemberSubset A μ ∧ ∃ C, Oc_club_d μ C ∧ M.MemberSubset C A := by
  obtain ⟨rm,η,oe,we,em,asc,least⟩ := sp
  have ge : M.mem γ η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rγ.1.1 oe with eq | lt | gt
    · exact (least γ gm rγ (eq ▸ fun _ x => x)).elim
    · exact lt
    · exact (least γ gm rγ (rγ.1.1.transitive η gt)).elim
  obtain ⟨F,fil,_,read,comp⟩ := ordinaryClubFilter_exists_and_complete z hw oe we
    (fun i α V A ih he hV lim aV => asc i ih α V A he hV lim aV) rm em
  exact ⟨η,F,ge,fil,comp,read⟩

theorem sparse_atomic_seed_complete_past_its_cofinality
    {ω γ μ X U : M.Domain} (hw : M.IsOmega ω)
    (sp : StratumSparseRegular J ω μ) (rγ : M.IsRegularCardinal J γ) (gm : M.mem γ μ)
    (sl : Oc_slice_d μ X U) :
    ∃ η, M.mem γ η ∧ OrdComplete z η U := by
  obtain ⟨η,F,ge,fil,comp,read⟩ := sparse_regular_club_gap z hw sp rγ gm
  refine ⟨η,ge,atom_extension_complete z (B := X) fil comp fun A => (sl A).trans ?_⟩
  constructor
  · rintro ⟨aμ,C,cc,into⟩
    exact ⟨aμ,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩,fun x xc xx => into x xx xc⟩
  · rintro ⟨aμ,D,DF,into⟩
    obtain ⟨_,C,cc,cd⟩ := (read D).mp DF
    exact ⟨aμ,C,cc,fun x xx xc => into x (cd x xc) xx⟩

#print axioms sparse_stratum_regular_unbounded
#print axioms sparse_regular_club_gap
#print axioms sparse_atomic_seed_complete_past_its_cofinality

section MeasuredCutSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate StratumNormalMeasure / stratumNormalMeasure_m[𝒞] (μ D) in M using I :=
  ⟪IsFilter_d(μ,D) ∧ Proper_d(D) ∧
    (∀ G, IsFilter_d(μ,G) → Proper_d(G) → D ⊆ G → G ⊆ D) ∧
    (∀ S f, S ∈ D → Formula.satisfies_isFunctionFromTo_iff(f,S,μ) →
      (∀ a b, a ∈ S → rd_entry0_sat_l(a,b,f) → b ∈ a) →
      ∃ b T, b ∈ μ ∧ T ∈ D ∧ ∀ a ∈ T, a ∈ S ∧ rd_entry0_sat_l(a,b,f)) ∧
    ∀ C, Oc_club_d(μ,C) → C ∈ D⟫
set_predicate StratumSparseMeasured / stratumSparseMeasured_m[𝒞] (ω μ) in M using I :=
  ⟪Formula.satisfies_isRegularCardinal_iff(μ) ∧ (∃ D, StratumNormalMeasure(μ,D)) ∧
    ∃ η, Formula.satisfies_isOrdinal_iff(η) ∧ ω ∈ η ∧ η ⊆ μ ∧ AscLimit(ω,η) ∧
    ∀ r ∈ μ, Formula.satisfies_isRegularCardinal_iff(r) → (∃ D, StratumNormalMeasure(r,D)) → ¬ η ⊆ r⟫
end MeasuredCutSyntax
theorem sparse_stratum_measured_unbounded {ω lam : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (b : M.Domain) (ob : M.IsOrdinal b) :
    ∃ μ, M.mem b μ ∧ StratumSparseMeasured J ω μ := by
  obtainₛ B,br := ⟪{ω,ω}⟫
  obtain ⟨p,op,bp,up⟩ := ordinal_member_bound z ob B
  have wp := up ω ((br ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  obtain ⟨η,pe,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb op
  obtain ⟨q,D,eq',_,rq,ul,nd,clubs⟩ := unbounded_normal_measures_of_rankBerkeley z hw rb oe
  have measure : StratumNormalMeasure J q D := ⟨ul.1,ul.2.1,ul.2.2,nd,clubs⟩
  obtainₛ Q,sq := ⟪succₛ(q)⟫
  have oq := KP.successor_isOrdinal (ZF.modelsKP z) rq.1.1 sq
  obtainₛ A,ar := ⟪r ∈ Q | Formula.satisfies_isRegularCardinal_iff(r) ∧ (∃ D, StratumNormalMeasure(r,D)) ∧ η ⊆ r⟫ using J
  obtain ⟨μ,ma,min⟩ := oq.least_eq_l z.1 (fun x hx => ((ar x).mp hx).1)
    ⟨q,(ar q).mpr ⟨sq.predecessor_mem,rq,⟨D,measure⟩,rq.1.1.transitive η eq'⟩⟩
  obtain ⟨mq,rm,nm,em⟩ := (ar μ).mp ma
  refine ⟨μ,em b (oe.transitive p pe b bp),rm,nm,η,oe,oe.transitive p pe ω wp,em,
    (fun i ih α V A he hV lim aV => asc i α V A ih he hV lim aV),?_⟩
  intro r rμ rr nr er
  rcases min r ((ar r).mpr ⟨oq.transitive μ mq r rμ,rr,nr,er⟩) with e | mr
  · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (e.symm ▸ rμ)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (rm.1.1.transitive r rμ μ mr)

theorem sparse_measured_club_gap {ω γ μ : M.Domain} (hw : M.IsOmega ω)
    (sp : StratumSparseMeasured J ω μ) (rγ : M.IsRegularCardinal J γ) (mγ : ∃ D, StratumNormalMeasure J γ D) (gm : M.mem γ μ) :
    ∃ η F, M.mem γ η ∧ IsFilter_d (ℳ := M) μ F ∧ OrdComplete z η F ∧
      ∀ A, M.mem A F ↔ M.MemberSubset A μ ∧ ∃ C, Oc_club_d μ C ∧ M.MemberSubset C A := by
  obtain ⟨rm,_,η,oe,we,em,asc,least⟩ := sp
  have ge : M.mem γ η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rγ.1.1 oe with eq | lt | gt
    · exact (least γ gm rγ mγ (eq ▸ fun _ x => x)).elim
    · exact lt
    · exact (least γ gm rγ mγ (rγ.1.1.transitive η gt)).elim
  obtain ⟨F,fil,_,read,comp⟩ := ordinaryClubFilter_exists_and_complete z hw oe we
    (fun i α V A ih he hV lim aV => asc i ih α V A he hV lim aV) rm em
  exact ⟨η,F,ge,fil,comp,read⟩

theorem sparse_measured_atom_complete_past_its_cofinality
    {ω γ μ X U : M.Domain} (hw : M.IsOmega ω)
    (sp : StratumSparseMeasured J ω μ) (rγ : M.IsRegularCardinal J γ) (mγ : ∃ D, StratumNormalMeasure J γ D) (gm : M.mem γ μ)
    (sl : Oc_slice_d μ X U) :
    ∃ η, M.mem γ η ∧ OrdComplete z η U := by
  obtain ⟨η,F,ge,fil,comp,read⟩ := sparse_measured_club_gap z hw sp rγ mγ gm
  refine ⟨η,ge,atom_extension_complete z (B := X) fil comp fun A => (sl A).trans ?_⟩
  constructor
  · rintro ⟨aμ,C,cc,into⟩
    exact ⟨aμ,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩,fun x xc xx => into x xx xc⟩
  · rintro ⟨aμ,D,DF,into⟩
    obtain ⟨_,C,cc,cd⟩ := (read D).mp DF
    exact ⟨aμ,C,cc,fun x xx xc => into x (cd x xc) xx⟩


section BlockSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SparseEligible / sparseEligible_m[𝒞] (ω b h μ) in M using I :=
  ⟪StratumSparseMeasured(ω,μ) ∧ b ∈ μ ∧ ∀ i x, rd_entry0_sat_l(i,x,h) →
    Formula.satisfies_isOrdinal_iff(x) → x ∈ μ⟫
set_predicate SparseNext / sparseNext_m[𝒞] (ω b h μ) in M using I :=
  ⟪SparseEligible(ω,b,h,μ) ∧ ∀ r ∈ μ, ¬ SparseEligible(ω,b,h,r)⟫
set_predicate SparseBlock / sparseBlock_m[𝒞] (ω b K f) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(f,K) ∧ ∀ i ∈ K, ∀ r,
    rd_entry0_sat_l(i,r,f) → ∃ h, Formula.satisfies_isRestriction_iff(h,f,i) ∧ SparseNext(ω,b,h,r)⟫
end BlockSyntax

/-- A genuine, canonically enumerated, arbitrarily long separated block in
the original model. In particular this is not a proper-class choice function
on the witnesses to almost supercompactness. -/
theorem sparse_block_exists_unique {ω lam b K : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) (oK : M.IsOrdinal K) :
    ∃ f, SparseBlock J ω b K f ∧ ∀ f', SparseBlock J ω b K f' → f' = f := by
  let op : BinarySchema 2 :=
    ⟨closedₛ sparseNext_m kpair_convention_l (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env : Env M 2 := ((⟨Fin.elim0,fun _ => b⟩ : Env M 0).push ω).push b
  have sat h μ : op.denote env h μ ↔ SparseNext J ω b h μ := readₛ sparseNext_sat_l J z.1 ..
  have step : M.IsClassFunctionOnTransfiniteSequences J (op.denote env) := by
    rintro h ⟨t,_,hf,dom⟩
    obtain ⟨D,range⟩ := ZF.exists_range_of_setFunction z J hf dom
    obtain ⟨u,ou,bu,up⟩ := ordinal_member_bound z ob D
    obtain ⟨r,ur,sr⟩ := sparse_stratum_measured_unbounded z hw rb u ou
    obtainₛ rr,srr := ⟪succₛ(r)⟫
    have orr := KP.successor_isOrdinal (ZF.modelsKP z) sr.1.1.1 srr
    obtainₛ B,br := ⟪v ∈ rr | SparseEligible(ω,b,h,v)⟫ using J
    have good : SparseEligible J ω b h r := ⟨sr,sr.1.1.1.transitive u ur b bu,
      fun i x ix ox => sr.1.1.1.transitive u ur x (up x ((range x).mpr ⟨i,ix⟩) ox)⟩
    obtain ⟨v,vB,min⟩ := orr.least_eq_l z.1 (fun x xB => ((br x).mp xB).1)
      ⟨r,(br r).mpr ⟨srr.predecessor_mem,good⟩⟩
    obtain ⟨vrr,vg⟩ := (br v).mp vB
    have low : SparseNext J ω b h v := ⟨vg,fun x xv xg => by
      rcases min x ((br x).mpr ⟨orr.transitive v vrr x xv,xg⟩) with eq|vx
      · exact KP.mem_irrefl_d (ZF.modelsKP z) v (eq.symm ▸ xv)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) v ((orr.mem vrr).transitive x xv v vx)⟩
    refine ⟨v,(sat h v).mpr low,fun y hy => ?_⟩
    obtain ⟨yg,ym⟩ := (sat h y).mp hy
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) yg.1.1.1.1 vg.1.1.1.1 with eq | yv | vy
    · exact eq
    · exact (low.2 y yv yg).elim
    · exact (ym v vy vg).elim
  have equiv (f : M.Domain) : SparseBlock J ω b K f ↔ M.IsRecursiveSequence J (op.denote env) f K :=
    ⟨fun h => ⟨h.1,fun i hi r ir => (h.2 i hi r ir).imp fun h p => ⟨p.1,(sat h r).mpr p.2⟩⟩,
    fun h => ⟨h.1,fun i hi r ir => (h.2 i hi r ir).imp fun h p => ⟨p.1,(sat h r).mp p.2⟩⟩⟩
  obtain ⟨f,rec⟩ := ZF.recursiveSequence_exists z J env op step oK
  exact ⟨f,(equiv f).mpr rec,fun f' h => ZF.recursiveSequence_unique z J env op step ((equiv f').mp h) rec⟩

theorem sparse_block_outputs {ω b K f : M.Domain} (fblock : SparseBlock J ω b K f) :
    (∀ i x, M.PairMember J i x f → M.mem b x ∧ StratumSparseMeasured J ω x) ∧
    ∀ i j x y, M.PairMember J i x f → M.PairMember J j y f → M.mem i j → M.mem x y := by
  have val i x (ix : M.PairMember J i x f) := fblock.2 i ((fblock.1.2.2 i).mpr ⟨x,ix⟩) x ix
  have good i x (ix : M.PairMember J i x f) : M.mem b x ∧ StratumSparseMeasured J ω x := by
    obtain ⟨_,_,⟨sp,bx,_⟩,_⟩ := val i x ix
    exact ⟨bx,sp⟩
  refine ⟨good,fun i j x y ix jy ij => ?_⟩
  obtain ⟨h,rest,⟨_,_,up⟩,_⟩ := val j y jy
  exact up i x ((rest.2 i x).mpr ⟨ij,ix⟩) (good i x ix).2.1.1.1

#print axioms sparse_block_exists_unique
#print axioms sparse_block_outputs

end Goldberg.Internal
