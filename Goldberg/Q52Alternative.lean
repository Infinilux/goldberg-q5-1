import Goldberg.MahloEmbedding
import Goldberg.CriticalRegular
import Goldberg.CommonThetaAnswer

/-! An affirmative answer to Goldberg's Question 5.2 for every non-last
rank Berkeley cardinal. This does not assume there are two rank Berkeley
cardinals when stating the stronger, local cofinality theorem. All
regularity, clubs and embeddings are calculated in the given ZF model. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The critical points witnessing rank Berkeley on a single sufficiently
high limit rank give weakly Mahlos cofinally below the rank Berkeley ordinal. -/
theorem weaklyMahlo_cofinal_below_rankBerkeley {ω μ : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω μ) :
    ∀ b, M.mem b μ → ∃ k, M.mem b k ∧ M.mem k μ ∧ WeaklyMahlo z ω k := by
  intro b hb
  let kp := ZF.modelsKP z
  have upper : ∃ γ, M.mem γ μ ∧ M.MemberSubset b γ ∧ M.MemberSubset ω γ := by
    rcases KP.ordinal_trichotomy_l kp (rb.1.mem hb) (hw.isOrdinal kp) with eq | bw | wb
    · subst b
      exact ⟨ω,rb.2.1,fun _ h => h,fun _ h => h⟩
    · exact ⟨ω,rb.2.1,(hw.isOrdinal kp).transitive b bw,fun _ h => h⟩
    · exact ⟨b,hb,fun _ h => h,(rb.1.mem hb).transitive ω wb⟩
  obtain ⟨γ,hγ,bγ,ωγ⟩ := upper
  obtain ⟨α,V,rank,lim,μV,_,_,_⟩ := limit_rank_for_parameters z (A := μ) (ρ := μ) (lam := μ) (ζ := μ)
  have μα := ZF.v_ordinal_height_l z rank rb.1 μV
  obtain ⟨c,R,j,k,k',src,emap,γk,kμ,ke,jump,ok,fix⟩ := rb.2.2 γ hγ α V μα rank
  have bk : M.mem b k := ordinal_down_l kp (rb.1.mem hb) ok bγ γk
  have wk : M.mem ω k := ordinal_down_l kp (hw.isOrdinal kp) ok ωγ γk
  have reg := critical_regular z hw rank lim src emap ok ⟨γ,γk⟩ ke jump fix
  refine ⟨k,bk,kμ,weaklyMahlo_of_regular_closure_jump z hw wk reg rank lim rank lim src src emap ke jump ?_⟩
  intro a a' ak ae
  have eq := emap.1.1.1.2 a a' a ae (fix a ak)
  exact eq.symm ▸ ak

/-- It suffices that there is a rank Berkeley above the original parameter;
the parameter itself need not be rank Berkeley for this implication. -/
theorem question52_below_rankBerkeley {ω lam μ : M.Domain}
    (hw : M.IsOmega ω) (rbμ : RankBerkeley z ω μ) (lt : M.mem lam μ) :
    Question52 z ω lam := by
  obtain ⟨k,hk,_,hm⟩ := weaklyMahlo_cofinal_below_rankBerkeley z hw
    (ordinary_of_rankBerkeley z hw rbμ) lam lt
  exact ⟨k,hk,hm⟩

/-- A hypothetical counterexample is the last rank Berkeley and the
supremum of the weakly Mahlos in the original model. We neither assert
that this supremum is regular nor assume an embedding moves it. -/
theorem question52_counterexample_last_and_sup {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (bad : ¬ Question52 z ω lam) :
    (∀ μ, OrdinaryRankBerkeley J ω μ → μ = lam ∨ M.mem μ lam) ∧
    (∀ k, WeaklyMahlo z ω k → k = lam ∨ M.mem k lam) ∧
    (∀ b, M.mem b lam → ∃ k, M.mem b k ∧ M.mem k lam ∧ WeaklyMahlo z ω k) := by
  refine ⟨?_,?_,weaklyMahlo_cofinal_below_rankBerkeley z hw rb⟩
  · intro μ rμ
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rμ.1 rb.1 with eq | a | b
    · exact .inl eq
    · exact .inr a
    · obtain ⟨k,hk,_,hm⟩ := weaklyMahlo_cofinal_below_rankBerkeley z hw rμ lam b
      exact (bad ⟨k,hk,hm⟩).elim
  · intro k hm
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) hm.2.1.1.1 rb.1 with eq | a | b
    · exact .inl eq
    · exact .inr a
    · exact (bad ⟨k,b,hm⟩).elim

#print axioms weaklyMahlo_cofinal_below_rankBerkeley
#print axioms question52_below_rankBerkeley
#print axioms question52_counterexample_last_and_sup
end Goldberg.Internal
