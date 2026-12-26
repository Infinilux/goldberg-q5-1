
import Goldberg.Q52StratumParameters
import Goldberg.Q52FixedStratum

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

end Goldberg.Internal
