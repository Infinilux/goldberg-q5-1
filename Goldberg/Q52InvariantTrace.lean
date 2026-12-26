import Goldberg.Q52InvariantFilter

/-! Application of invariant-filter Ketonen descent to the exact
ordinary-club/cofinality-tail filter. In high reflecting ranks the
filter is fixed by every map fixing its carrier. The common fixed
point set of a small family must realize cofinalities unbounded in
the carrier, and those cofinalities themselves are fixed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)
section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52ExactTraceFilter / q52ExactTraceFilter_m[𝒞] (δ F) in M using I :=
  ⟪∀ A, A ∈ F ↔ Q52TraceFilter(δ,A)⟫
set_predicate Q52Cofinality / q52Cofinality_m[𝒞] (k a) in M using I := ⟪isCof(k,a)⟫
end
noncomputable def q52TraceFormula : Formula 1 2 :=
  q52ExactTraceFilter_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)
noncomputable def q52CofFormula : Formula 1 2 :=
  q52Cofinality_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)

/-- Every reflected rank self-embedding that fixes δ also fixes the
actual trace filter on δ. There is no assumption that a chosen filter
extension is invariant. -/
theorem exact_trace_fixed_reflected
    {ω α V c R j δ F : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (df : Rd_entry_d δ δ j) (FV : M.mem F V)
    (read : Q52ExactTraceFilter J δ F) (ref : Lr_reflect_d q52TraceFormula V) :
    Rd_entry_d F F j := by
  obtain ⟨G,_,fg⟩ := map.1.1.2.2 F FV
  let env (d f : M.Domain) : Env M 2 := ⟨Fin.cases d (fun _ => f),fun _ => d⟩
  have move := graph_reflected_transfer z hw (v_transitive_l J rk) src map
    q52TraceFormula (by decide) ref (env δ F) (env δ G)
    (Fin.cases df (Fin.cases fg (fun i => Fin.elim0 i)))
  unfold q52TraceFormula at move
  rw [q52ExactTraceFilter_sat_l J z.1,q52ExactTraceFilter_sat_l J z.1] at move
  have eq : G = F := z.1.eq_of_same_members G F (fun A => ((move.mp read) A).trans (read A).symm)
  exact eq ▸ fg

/-- The actual ambient cofinality of a fixed limit ordinal below the
carrier is also fixed in a cofinality-reflecting layer. -/
theorem fixed_ordinal_cofinality_fixed
    {ω α V c R j a k : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (afix : Rd_entry_d a a j) (cf : M.IsCofinality J k a)
    (ref : Lr_reflect_d q52CofFormula V) :
    Rd_entry_d k k j := by
  obtain ⟨f,hf⟩ := cf.hasCofinalSequence
  have kv : M.mem k V := (cf.minimal (hf.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq ▸ map.1.1.input_mem_of_pairMember afix)
    (fun ka => (v_transitive_l J rk) a (map.1.1.input_mem_of_pairMember afix) k ka)
  obtain ⟨k',_,ke⟩ := map.1.1.2.2 k kv
  let env (b x : M.Domain) : Env M 2 := ⟨Fin.cases b (fun _ => x),fun _ => b⟩
  have move := graph_reflected_transfer z hw (v_transitive_l J rk) src map
    q52CofFormula (by decide) ref (env k a) (env k' a)
    (Fin.cases ke (Fin.cases afix (fun i => Fin.elim0 i)))
  unfold q52CofFormula at move
  rw [q52Cofinality_sat_l J z.1,q52Cofinality_sat_l J z.1] at move
  exact (cf.eq (move.mp cf)).symm ▸ ke

/-- Strong conclusion of the invariant trace argument. For every
cofinality bound b, and every member B of the exact trace filter,
there is an ordinal a∈B fixed by the entire actual small family,
with an actual regular cofinality k>b also fixed by the family.
This is not yet stationarity of the regular cardinals themselves. -/
theorem trace_common_fixed_cofinalities_unbounded
    {ω α V δ ξ κ F S PS : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ) (ok : M.IsOrdinal κ)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (fwf : KetWfFilter (M := M) δ F) (complete : OrdComplete z κ F)
    (read : Q52ExactTraceFilter J δ F)
    (pS : M.IsPowerSetOf PS S) (small : ¬ M.CardinalLessOrEqual J κ PS)
    (FV : M.mem F V) (ref : Lr_reflect_d q52TraceFormula V)
    (cfref : Lr_reflect_d q52CofFormula V)
    (maps : ∀ j, M.mem j S → ∃ c R, Smem_d J c V R ∧
      Smap_d J ω c c V V j ∧ Rd_entry_d δ δ j) :
    ∃ C, (∀ i, M.mem i C ↔ M.mem i δ ∧ ∀ j, M.mem j S → Rd_entry_d i i j) ∧
      ∀ b B, M.mem b δ → M.mem B F →
        ∃ a k, M.mem a B ∧ M.mem a C ∧ M.mem k C ∧ M.mem b k ∧
          M.IsCofinality J k a ∧ M.IsRegularCardinal J k := by
  obtain ⟨C,hC,pos⟩ := invariant_embedding_common_fixed_positive z hw rk lim
    reg.1.1 ok oξ ξV test fwf complete pS small (fun j js => by
      obtain ⟨c,R,src,map,df⟩ := maps j js
      exact ⟨c,R,src,map,df,exact_trace_fixed_reflected z hw rk src map df FV read ref⟩)
  obtain ⟨_,tails⟩ := trace_filter_contains z wd reg read
  refine ⟨C,hC,fun b B bd BF => ?_⟩
  obtain ⟨T,TF,hT⟩ := tails b bd
  obtain ⟨D,DF,dB,dT⟩ := fwf.1.2.2.2 B T BF TF
  obtain ⟨a,ad,ac⟩ := pos D DF
  obtain ⟨aδ,k,bk,cf⟩ := (hT a).mp (dT a ad)
  obtain ⟨f,hf⟩ := cf.hasCofinalSequence
  have kd : M.mem k δ := (cf.minimal (hf.isLimitOrdinal.hasCofinalOrdinalSequence_self z J)).elim
    (fun eq => eq.symm ▸ aδ) (fun ka => reg.1.1.transitive a aδ k ka)
  refine ⟨a,k,dB a ad,ac,(hC k).mpr ⟨kd,fun j js => ?_⟩,bk,cf,cf.isRegularCardinal z J⟩
  obtain ⟨c,R,src,map,_⟩ := maps j js
  exact fixed_ordinal_cofinality_fixed z hw rk src map (((hC a).mp ac).2 j js) cf cfref

#print axioms exact_trace_fixed_reflected
#print axioms fixed_ordinal_cofinality_fixed
#print axioms trace_common_fixed_cofinalities_unbounded
end Goldberg.Internal
