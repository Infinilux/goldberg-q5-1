import Goldberg.Q52InvariantRankChoice

/-! Object-language data for the least counterexample to invariant
trace-filter extension. Every property is an already verified
internal statement; there are no externally chosen parameters in
the reflected failure predicate. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate Q52OrdComplete / q52OrdComplete_m (ε F) in M :=
  ⟪∀ γ ∈ ε, ∀ f, fn0_sat_l(γ,F,f) → ∃ X ∈ F,
    ∀ i ∈ γ, ∀ A ∈ F, rd_entry0_sat_l(i,A,f) → X ⊆ A⟫

theorem q52OrdComplete_iff {ε F : M.Domain} :
    Q52OrdComplete (M := M) ε F ↔ OrdComplete z ε F := by
  let kp := ZF.modelsKP z
  exact ⟨fun h γ f γε ff => by
      obtain ⟨X,xf,all⟩ := h γ γε f (fn0_of_function_l kp ff)
      exact ⟨X,xf,fun i A ig ia => all i ig A (ff.output_mem_of_pairMember ia) ia⟩,
    fun h γ γε f ff => by
      obtain ⟨X,xf,all⟩ := h γ f γε (fn0_function_l kp ff)
      exact ⟨X,xf,fun i iγ A _ ia => all i A iγ ia⟩⟩

set_predicate Q52SaturationCode / q52SaturationCode_m (δ G k) in M :=
  ⟪∀ f P, Formula.satisfies_isPowerSet_iff(P,δ) → fn0_sat_l(k,P,f) →
    (∀ i ∈ k, ∀ A ∈ P, rd_entry0_sat_l(i,A,f) → Q52Positive(δ,G,A)) →
    (∀ i ∈ k, ∀ l ∈ k, ∀ A ∈ P, ∀ B ∈ P,
      i ≠ l ∧ rd_entry0_sat_l(i,A,f) ∧ rd_entry0_sat_l(l,B,f) →
        ∀ x ∈ A, x ∉ B) → ⊥⟫

theorem q52SaturationCode_iff {δ G k : M.Domain} :
    Q52SaturationCode (M := M) δ G k ↔ Q52Saturated z δ G k := by
  let kp := ZF.modelsKP z
  constructor
  · intro h f P pow fn pos dis
    exact h f P pow (fn0_of_function_l kp fn) (fun i _ A _ ia => pos i A ia)
      (fun i _ l _ A _ B _ h => dis i l A B h.2.1 h.2.2 (fun eq => h.1 (eq ▸ fun _ => Iff.rfl)))
  · intro h f P pow f0 pos dis
    have fn := fn0_function_l kp f0
    exact h f P pow fn
      (fun i A ia => pos i (fn.input_mem_of_pairMember ia) A (fn.output_mem_of_pairMember ia) ia)
      (fun i l A B ia lb ne => dis i (fn.input_mem_of_pairMember ia) l
        (fn.input_mem_of_pairMember lb) A (fn.output_mem_of_pairMember ia)
        B (fn.output_mem_of_pairMember lb) ⟨fun eq => ne (z.1.eq_of_same_members i l eq),ia,lb⟩)

set_predicate Q52CompatibleAt / q52CompatibleAt_m (ω lam ε) in M :=
  ⟪∀ δ k F G, Formula.satisfies_isOrdinal_iff(δ) → ω ∈ δ → k ∈ lam →
    IsFilter_d(δ,F) → Q52OrdComplete(ε,F) → IsFilter_d(δ,G) → Proper_d(G) →
    Q52OrdComplete(ε,G) → Q52SaturationCode(δ,G,k) →
    (∀ B ∈ G, Q52Positive(δ,F,B)) →
      ∃ U, KetWfFilter(δ,U) ∧ KetMaximal(δ,U) ∧ Q52OrdComplete(ε,U) ∧ F ⊆ U ∧ G ⊆ U⟫

theorem q52CompatibleAt_of_verified {ω lam ε : M.Domain}
    (_oe : M.IsOrdinal ε)
    (ext : ∀ δ k F G,
      M.IsOrdinal δ → M.mem ω δ → M.mem k lam →
      IsFilter_d (ℳ := M) δ F → OrdComplete z ε F →
      IsFilter_d (ℳ := M) δ G → Proper_d G → OrdComplete z ε G →
      Q52Saturated z δ G k →
      (∀ B, M.mem B G → Q52Positive (M := M) δ F B) →
      ∃ U, Maximal_d (ℳ := M) δ U ∧ OrdComplete z ε U ∧
        (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U) ∧
        M.MemberSubset F U ∧ M.MemberSubset G U) :
    Q52CompatibleAt (M := M) ω lam ε := by
  intro δ k F G od wd kl ff fc gf gp gc sat comp
  obtain ⟨U,u,uc,wf,fu,gu⟩ := ext δ k F G od wd kl ff ((q52OrdComplete_iff z).mp fc)
    gf gp ((q52OrdComplete_iff z).mp gc) ((q52SaturationCode_iff z).mp sat) comp
  exact ⟨U,⟨u.1,u.2.1,fun ξ oξ => (ketReducedWf_iff z).mpr (wf ξ oξ)⟩,
    u,(q52OrdComplete_iff z).mpr uc,fu,gu⟩

set_predicate Q52CollectorAt / q52CollectorAt_m (ε K) in M :=
  ⟪∀ H g, fn0_sat_l(ε,H,g) →
    (∀ i ∈ ε, ∀ T ∈ H, rd_entry0_sat_l(i,T,g) → ∃ y ∈ T, ¬ ⊥) →
    ∃ H' e, co_inj0_sat_l(H',K,e) ∧
      ∀ i ∈ ε, ∀ T ∈ H, rd_entry0_sat_l(i,T,g) → ∃ y ∈ H', y ∈ T⟫

theorem q52CollectorAt_iff {ε K : M.Domain} :
    Q52CollectorAt (M := M) ε K ↔
      ∀ H g, M.IsSetFunctionFromTo J g ε H →
        (∀ i T, M.PairMember J i T g → ∃ y, M.mem y T) →
        ∃ H', M.CardinalLessOrEqual J H' K ∧
          (∀ i T, M.PairMember J i T g → ∃ y, M.mem y H' ∧ M.mem y T) := by
  let kp := ZF.modelsKP z
  constructor
  · intro h H g fn pos
    obtain ⟨H',e,inj,hit⟩ := h H g (fn0_of_function_l kp fn)
      (fun i _ T _ it => (pos i T it).imp fun y hy => ⟨hy,id⟩)
    exact ⟨H',⟨e,(co_inj0_iff_l kp).mp inj⟩,fun i T it =>
      hit i (fn.input_mem_of_pairMember it) T (fn.output_mem_of_pairMember it) it⟩
  · intro h H g f0 pos
    have fn := fn0_function_l kp f0
    obtain ⟨H',⟨e,ei⟩,hit⟩ := h H g fn (fun i T it =>
      (pos i (fn.input_mem_of_pairMember it) T (fn.output_mem_of_pairMember it) it).imp fun y hy => hy.1)
    exact ⟨H',e,(co_inj0_iff_l kp).mpr ei,fun i _ T _ it => hit i T it⟩

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52InvariantAdmissible / q52InvariantAdmissible_m[𝒞] (ω lam ε μ) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ Formula.satisfies_isOrdinal_iff(ε) ∧ lam ∈ ε ∧
    Q52CompatibleAt(ω,lam,ε) ∧ Formula.satisfies_isOrdinal_iff(μ) ∧ ε ∈ μ ∧
      ∃ θ Z K PZ, Formula.satisfies_isLimitOrdinal_iff(θ) ∧ v_sat_l(θ,Z) ∧
        (∃ x ∈ Z, ¬ ⊥) ∧ K ⊆ Z ∧ Q52CollectorAt(ε,K) ∧
        Formula.satisfies_isPowerSet_iff(PZ,Z) ∧ ¬ ∃ g, co_inj0_sat_l(μ,PZ,g)⟫

set_predicate Q52BadTraceExtension / q52BadTraceExtension_m[𝒞] (ω lam ε μ δ) in M using I :=
  ⟪Q52InvariantAdmissible(ω,lam,ε,μ) ∧ Formula.satisfies_isOrdinal_iff(δ) ∧ μ ∈ δ ∧
    ∃ F, Q52ExactTraceFilter(δ,F) ∧ KetWfFilter(δ,F) ∧ Q52OrdComplete(μ,F) ∧
      ¬ ∃ U, KetWfFilter(δ,U) ∧ KetMaximal(δ,U) ∧ Q52OrdComplete(ε,U) ∧ F ⊆ U⟫
set_predicate Q52LeastBadTraceExtension / q52LeastBadTraceExtension_m[𝒞] (ω lam ε μ δ) in M using I :=
  ⟪Q52BadTraceExtension(ω,lam,ε,μ,δ) ∧
    (∀ l ∈ lam, ¬ ∃ e m d, Q52BadTraceExtension(ω,l,e,m,d)) ∧
    (∀ e ∈ ε, ¬ ∃ m d, Q52BadTraceExtension(ω,lam,e,m,d)) ∧
    (∀ m ∈ μ, ¬ ∃ d, Q52BadTraceExtension(ω,lam,ε,m,d)) ∧
    ∀ d ∈ δ, ¬ Q52BadTraceExtension(ω,lam,ε,μ,d)⟫
end

noncomputable abbrev q52LeastBadTraceFormula : Formula 1 5 :=
  q52LeastBadTraceExtension_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

#print axioms q52OrdComplete_iff
#print axioms q52SaturationCode_iff
#print axioms q52CompatibleAt_of_verified
#print axioms q52CollectorAt_iff
end Goldberg.Internal
