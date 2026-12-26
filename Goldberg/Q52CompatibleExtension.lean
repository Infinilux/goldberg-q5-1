import Goldberg.Q52SaturatedExtension

/-! If two sufficiently complete proper ordinal filters are jointly
proper and one satisfies the small-index saturation conclusion,
a genuine highly complete atom restriction of that filter extends
the other. The collection of separating witnesses is internal. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate IncompatibleAtomRows / incompatibleAtomRows_m (F G f i T) in M :=
  ⟪∀ B, B ∈ T ↔ B ∈ G ∧
    ∀ A, rd_entry0_sat_l(i,A,f) → ∃ X ∈ F, ∀ x ∈ B, x ∈ A → x ∉ X⟫

private set_predicate AtomCutComplement / atomCutComplement_m (δ f H i X) in M :=
  ⟪∃ A, rd_entry0_sat_l(i,A,f) ∧ ∀ x, x ∈ X ↔ x ∈ δ ∧ (x ∉ H ∨ x ∉ A)⟫

/-- Uniform compatibility endpoint for the invariant-filter extension
argument. A jointly proper pair of actual ε-complete ordinal filters,
one ε-complete and k-saturated for k<λ, has a common actual
ε-complete fully well-founded ultrafilter extension. -/
theorem saturated_compatible_filters_extension_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧ ∀ δ ε k F G,
      M.IsOrdinal δ → M.mem ω δ → M.IsOrdinal ε → M.mem b ε → M.mem k lam →
      IsFilter_d (ℳ := M) δ F → OrdComplete z ε F →
      IsFilter_d (ℳ := M) δ G → Proper_d G → OrdComplete z ε G →
      Q52Saturated z δ G k →
      (∀ B, M.mem B G → Q52Positive (M := M) δ F B) →
      ∃ U, Maximal_d (ℳ := M) δ U ∧ OrdComplete z ε U ∧
        (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U) ∧
        M.MemberSubset F U ∧ M.MemberSubset G U := by
  obtain ⟨b₀,ob₀,_,atoms⟩ := saturated_filter_atomic_of_rankBerkeley z hw rb
  obtain ⟨η,H,K,_,_,_,_,_,_,_,collect⟩ := wellordered_collection_of_rankBerkeley z hw rb rb.1
  obtainₛ PK,pk := ⟪𝒫(K)⟫
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber z J PK
  obtainₛ B,pB := ⟪{h,b₀}⟫
  obtain ⟨b,ob,lb,upper⟩ := ordinal_member_bound z rb.1 B
  have hb := upper h ((pB h).mpr (.inl rfl)) hh.1
  have b₀b := upper b₀ ((pB b₀).mpr (.inr rfl)) ob₀
  refine ⟨b,ob,lb,fun δ ε k F G od wd oe be kl ff fc gf gp gc sat compat => ?_⟩
  obtain ⟨At,D,τ,f,dg,tk,fb,cover,info,disj⟩ := atoms δ ε k G od wd oe
    (oe.transitive b be b₀ b₀b) kl gf gp gc sat
  have tl := rb.1.transitive k kl τ tk
  have te := oe.transitive lam (oe.transitive b be lam lb) τ tl
  apply Classical.byContradiction
  intro no
  have bad (A : M.Domain) (aa : M.mem A At) :
      ∃ B, M.mem B G ∧ ∃ X, M.mem X F ∧ ∀ x, M.mem x B → M.mem x A → ¬ M.mem x X := by
    obtain ⟨pos,U,read,u,uc,uw⟩ := info A aa
    have gu : M.MemberSubset G U := fun B BG => (read B).mpr
      ⟨gf.1 B BG,B,BG,fun x xb _ => xb⟩
    have nfu : ¬ M.MemberSubset F U := fun fu => no ⟨U,u,uc,uw,fu,gu⟩
    have ex : ∃ X, M.mem X F ∧ ¬ M.mem X U := by
      apply Classical.byContradiction
      intro ne
      exact nfu (fun X xf => Classical.byContradiction (fun nx => ne ⟨X,xf,nx⟩))
    obtain ⟨X,xf,nx⟩ := ex
    obtainₛ P,pP := ⟪𝒫(δ)⟫
    obtainₛ Y,yY := ⟪x ∈ δ | x ∉ X⟫
    have yu := (maximal_decides_d (ZF.modelsKP z) pP u (ff.1 X xf) yY).resolve_left nx
    obtain ⟨_,B,bg,bY⟩ := (read Y).mp yu
    exact ⟨B,bg,X,xf,fun x xb xa => ((yY x).mp (bY x xb xa)).2⟩
  obtainₛ P,pow := ⟪𝒫(G)⟫
  obtainₛ m,mf,mr := ⟪i ∈ lam ↦ T ∈ P | IncompatibleAtomRows(F,G,f,i,T)⟫ using J
  case total =>
    intro i il
    obtainₛ T,hT := ⟪B ∈ G | ∀ A, rd_entry0_sat_l(i,A,f) → ∃ X ∈ F, ∀ x ∈ B, x ∈ A → x ∉ X⟫ using J
    exact ⟨T,hT⟩
  case unique =>
    intro i _ T U t u
    exact z.1.eq_of_same_members T U (fun B => (t B).trans (u B).symm)
  case bound =>
    intro i T _ t
    exact (pow T).mpr (fun B bt => ((t B).mp bt).1)
  obtain ⟨Q,⟨j,ji⟩,hit,_⟩ := collect P m mf (fun i T it => by
    have read := ((mr i T).mp it).2
    by_cases h : M.mem i τ
    · obtain ⟨A,aa,ia⟩ := fb.1.1.2.2 i h
      obtain ⟨B,bg,X,xf,dis⟩ := bad A aa
      exact ⟨B,(read B).mpr ⟨bg,fun C ic => by
        have eq := fb.1.1.1.2 i A C ia ic
        exact ⟨X,xf,eq ▸ dis⟩⟩⟩
    · exact ⟨δ,(read δ).mpr ⟨gf.2.1,fun A ia => (h (fb.1.1.input_mem_of_pairMember ia)).elim⟩⟩)
  obtainₛ R,rR := ⟪B ∈ Q | B ∈ G⟫
  obtainₛ PR,pR := ⟪𝒫(R)⟫
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J (fun B br => ((rR B).mp br).1)
  obtain ⟨e,ei⟩ := ZF.exists_compositionInjection z J gi ji
  obtain ⟨l,li⟩ := ZF.power_injection_l J z pR pk ei
  have small : ¬ M.CardinalLessOrEqual J ε PR := by
    rintro ⟨m,mi⟩
    obtain ⟨t,ti⟩ := ZF.exists_inclusionInjection z J (oe.transitive h (oe.transitive b be h hb))
    obtain ⟨v,vi⟩ := ZF.exists_compositionInjection z J ti mi
    exact hh.not_cardinalLessOrEqual (ZF.modelsKP z) (ZF.exists_compositionInjection z J vi li)
  obtain ⟨C,cg,sub⟩ := ordinal_filter_small_family_intersection z od oe gf gc
    (fun B br => ((rR B).mp br).2) pR small
  obtain ⟨J₀,jg,jc,jd⟩ := gf.2.2.2 C D cg dg
  have null (i A : M.Domain) (it : M.mem i τ) (ia : M.PairMember J i A f) :
      ∃ X, M.mem X F ∧ ∀ x, M.mem x J₀ → M.mem x A → ¬ M.mem x X := by
    obtain ⟨T,_,im⟩ := mf.2.2 i (rb.1.transitive τ tl i it)
    obtain ⟨B,bq,bt⟩ := hit i T im
    obtain ⟨bg,h⟩ := (((mr i T).mp im).2 B).mp bt
    obtain ⟨X,xf,n⟩ := h A ia
    exact ⟨X,xf,fun x xj xa => n x (sub B ((rR B).mpr ⟨bq,bg⟩) x (jc x xj)) xa⟩
  obtainₛ n,nf,nr := ⟪i ∈ τ ↦ X ∈ F | AtomCutComplement(δ,f,J₀,i,X)⟫ using J
  case total =>
    intro i it
    obtain ⟨A,_,ia⟩ := fb.1.1.2.2 i it
    obtainₛ X,hX := ⟪x ∈ δ | x ∉ J₀ ∨ x ∉ A⟫
    exact ⟨X,A,ia,hX⟩
  case unique =>
    intro i _ X Y hX hY
    obtain ⟨A,ia,xa⟩ := hX
    obtain ⟨B,ib,yb⟩ := hY
    obtain rfl := fb.1.1.1.2 i A B ia ib
    exact z.1.eq_of_same_members X Y (fun x => (xa x).trans (yb x).symm)
  case bound =>
    intro i X it hX
    obtain ⟨A,ia,read⟩ := hX
    obtain ⟨Y,yf,ny⟩ := null i A it ia
    exact ff.2.2.1 Y X yf (fun x xy => (read x).mpr ⟨ff.1 Y yf x xy,by
      by_cases xj : M.mem x J₀
      · exact .inr (fun xa => ny x xj xa xy)
      · exact .inl xj⟩) (fun x xx => ((read x).mp xx).1)
  obtain ⟨E,ef,all⟩ := fc τ n te nf
  obtain ⟨x,xj,xe⟩ := (compat J₀ jg).2 E ef
  obtain ⟨A,aa,xa⟩ := cover x (jd x xj)
  obtain ⟨i,it,ia⟩ := fb.2 A aa
  obtain ⟨X,_,ix⟩ := nf.2.2 i it
  obtain ⟨A',ia',read⟩ := ((nr i X).mp ix).2
  obtain rfl := fb.1.1.1.2 i A A' ia ia'
  exact ((read x).mp (all i X it ix x xe)).2.elim (fun n => n xj) (fun n => n xa)

#print axioms saturated_compatible_filters_extension_of_rankBerkeley
end Goldberg.Internal
