
import Goldberg.Q52StratumCarrier

/-! Existence from rank Berkeley alone, not a conditional homogeneous-color statement.
The selected atom is a positive fixed-cofinality atom, not a positive set of regulars. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section EndSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate StratumColorSupply / stratumColorSupply_m[𝒞] (lam b) in M using I :=
  ⟪∀ μ, Formula.satisfies_isRegularCardinal_iff(μ) → b ∈ μ →
    ∀ γ, Formula.satisfies_isRegularCardinal_iff(γ) → γ ∈ μ →
    ∃ v ∈ lam, StratumCoverColor(γ,μ,v)⟫
set_predicate StratumSeedWeak / stratumSeedWeak_m[𝒞] (μ U) in M using I :=
  ⟪∀ S f, S ∈ U → Formula.satisfies_isFunctionFromTo_iff(f,S,μ) →
    (∀ x y, x ∈ S → rd_entry0_sat_l(x,y,f) → y ∈ x) →
    ∃ b H, b ∈ μ ∧ H ∈ U ∧ H ⊆ S ∧ ∀ x y, x ∈ H → rd_entry0_sat_l(x,y,f) → y ∈ b⟫
set_predicate StratumSeedComplete / stratumSeedComplete_m[𝒞] (η U) in M using I :=
  ⟪∀ l f, l ∈ η → Formula.satisfies_isFunctionFromTo_iff(f,l,U) →
    ∃ X ∈ U, ∀ i A, i ∈ l → rd_entry0_sat_l(i,A,f) → X ⊆ A⟫
set_predicate StratumSeedUltra / stratumSeedUltra_m (μ U) in M :=
  ⟪IsFilter_d(μ,U) ∧ Proper_d(U) ∧
    ∀ G, IsFilter_d(μ,G) → Proper_d(G) → U ⊆ G → G ⊆ U⟫
set_predicate SparseOrbitEndpoint / sparseOrbitEndpoint_m[𝒞] (b) in M using I :=
  ⟪∃ γ μ X U η, b ∈ γ ∧ γ ∈ μ ∧ Formula.satisfies_isRegularCardinal_iff(γ) ∧
    Formula.satisfies_isRegularCardinal_iff(μ) ∧ γ ∈ η ∧
    StratumAtomPiece(γ,μ,X) ∧ X ∈ U ∧ Oc_slice_d(μ,X,U) ∧ StratumSeedUltra(μ,U) ∧
    StratumSeedWeak(μ,U) ∧ StratumSeedComplete(η,U)⟫
set_predicate SparseMeasuredEndpoint / sparseMeasuredEndpoint_m[𝒞] (b) in M using I :=
  ⟪∃ γ μ X U η, b ∈ γ ∧ γ ∈ μ ∧ Formula.satisfies_isRegularCardinal_iff(γ) ∧
    Formula.satisfies_isRegularCardinal_iff(μ) ∧ γ ∈ η ∧
    StratumAtomPiece(γ,μ,X) ∧ X ∈ U ∧ Oc_slice_d(μ,X,U) ∧ StratumSeedUltra(μ,U) ∧
    StratumSeedWeak(μ,U) ∧ StratumSeedComplete(η,U) ∧
    (∃ D, StratumNormalMeasure(γ,D)) ∧ ∃ D, StratumNormalMeasure(μ,D)⟫
set_predicate SparseGapMeasuredEndpoint / sparseGapMeasuredEndpoint_m[𝒞] (ω b) in M using I :=
  ⟪∃ γ μ X U η, b ∈ γ ∧ γ ∈ μ ∧ Formula.satisfies_isRegularCardinal_iff(γ) ∧
    Formula.satisfies_isRegularCardinal_iff(μ) ∧ γ ∈ η ∧
    StratumAtomPiece(γ,μ,X) ∧ X ∈ U ∧ Oc_slice_d(μ,X,U) ∧ StratumSeedUltra(μ,U) ∧
    StratumSeedWeak(μ,U) ∧ StratumSeedComplete(η,U) ∧
    (∃ D, StratumNormalMeasure(γ,D)) ∧ StratumSparseMeasured(ω,μ)⟫
set_predicate SparseBadPair / sparseBadPair_m[𝒞] (ω lam b) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ Formula.satisfies_isOrdinal_iff(b) ∧
     StratumColorSupply(lam,b) ∧ ¬ SparseGapMeasuredEndpoint(ω,b)⟫
set_predicate SparseLeastBad / sparseLeastBad_m[𝒞] (ω lam b) in M using I :=
  ⟪SparseBadPair(ω,lam,b) ∧ (∀ l ∈ lam, ¬ ∃ t, SparseBadPair(ω,l,t)) ∧
    ∀ t ∈ b, ¬ SparseBadPair(ω,lam,t)⟫
set_predicate SparseIndexData / sparseIndexData_m[𝒞] (ω lam b d K) in M using I :=
  ⟪Formula.satisfies_isRegularCardinal_iff(d) ∧ lam ∈ d ∧
    Formula.satisfies_isOrdinal_iff(K) ∧ ∃ H, SparseHomogeneousCarrier(ω,lam,b,d,K,H)⟫
set_predicate SparseLeastIndices / sparseLeastIndices_m[𝒞] (ω lam b d K) in M using I :=
  ⟪SparseIndexData(ω,lam,b,d,K) ∧
    (∀ e ∈ d, ¬ ∃ L, SparseIndexData(ω,lam,b,e,L)) ∧
    ∀ L ∈ K, ¬ SparseIndexData(ω,lam,b,d,L)⟫
set_predicate MarkedSparseCounterCarrier / markedSparseCounterCarrier_m[𝒞] (H) in M using I :=
  ⟪∃ ω lam b d K, Formula.satisfies_isOmega_iff(ω) ∧ SparseLeastBad(ω,lam,b) ∧
    SparseLeastIndices(ω,lam,b,d,K) ∧ SparseHomogeneousCarrier(ω,lam,b,d,K,H)⟫
end EndSyntax

include z in
private theorem sparse_min_ord {p : M.Domain → Prop} {a : M.Domain}
    (oa : M.IsOrdinal a) (pa : p a)
    (sep : ∀ u, ∃ S, ∀ x, M.mem x S ↔ M.mem x u ∧ p x) :
    ∃ b, p b ∧ ∀ x, M.mem x b → ¬ p x := by
  obtainₛ u,hu := ⟪succₛ(a)⟫
  have ou := KP.successor_isOrdinal (ZF.modelsKP z) oa hu
  obtain ⟨S,sr⟩ := sep u
  obtain ⟨b,bs,min⟩ := ou.least_eq_l z.1 (fun x xs => ((sr x).mp xs).1)
    ⟨a,(sr a).mpr ⟨hu.predecessor_mem,pa⟩⟩
  obtain ⟨bu,pb⟩ := (sr b).mp bs
  refine ⟨b,pb,fun x xb px => ?_⟩
  rcases min x ((sr x).mpr ⟨ou.transitive b bu x xb,px⟩) with eq|bx
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ xb)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((ou.mem bu).transitive x xb b bx)

include z in
private theorem sparse_min_unique {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e|ab|ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

private theorem sparse_min_bad_exists {ω l b : M.Domain} (bad : SparseBadPair J ω l b) :
    ∃ L B, SparseLeastBad J ω L B := by
  obtain ⟨L,⟨b₁,lb⟩,mL⟩ := sparse_min_ord z bad.1.1 (show ∃ B, SparseBadPair J ω l B from ⟨b,bad⟩)
    (fun u => by obtainₛ S,sr := ⟪t ∈ u | ∃ B, SparseBadPair(ω,t,B)⟫ using J; exact ⟨S,sr⟩)
  obtain ⟨B,bb,mB⟩ := sparse_min_ord z lb.2.1 lb
    (fun u => by obtainₛ S,sr := ⟪t ∈ u | SparseBadPair(ω,L,t)⟫ using J; exact ⟨S,sr⟩)
  exact ⟨L,B,bb,mL,mB⟩

private theorem sparse_min_index_exists {ω l b d K : M.Domain} (some : SparseIndexData J ω l b d K) :
    ∃ D T, SparseLeastIndices J ω l b D T := by
  obtain ⟨D,⟨k₁,dk⟩,mD⟩ := sparse_min_ord z some.1.1.1
    (show ∃ k, SparseIndexData J ω l b d k from ⟨K,some⟩)
    (fun u => by obtainₛ S,sr := ⟪e ∈ u | ∃ k, SparseIndexData(ω,l,b,e,k)⟫ using J; exact ⟨S,sr⟩)
  obtain ⟨T,kk,mT⟩ := sparse_min_ord z dk.2.2.1 dk
    (fun u => by obtainₛ S,sr := ⟪k ∈ u | SparseIndexData(ω,l,b,D,k)⟫ using J; exact ⟨S,sr⟩)
  exact ⟨D,T,kk,mD,mT⟩

private theorem sparse_counter_carrier_unique {H G : M.Domain}
    (h : MarkedSparseCounterCarrier J H) (g : MarkedSparseCounterCarrier J G) : H = G := by
  obtain ⟨ω,l₀,b,d,K,hw,⟨bad,ml,mb⟩,⟨idx,md,mk⟩,carrier⟩ := h
  obtain ⟨ω',Λ,B,D,T,hw',⟨bad',ml',mb'⟩,⟨idx',md',mk'⟩,carrier'⟩ := g
  obtain rfl := Structure.IsOmega.eq_l z.1 hw hw'
  obtain rfl := sparse_min_unique z bad.1.1 bad'.1.1 ⟨b,bad⟩ ⟨B,bad'⟩ ml ml'
  obtain rfl := sparse_min_unique z bad.2.1 bad'.2.1 bad bad' mb mb'
  obtain rfl := sparse_min_unique z idx.1.1.1 idx'.1.1.1 ⟨K,idx⟩ ⟨T,idx'⟩ md md'
  obtain rfl := sparse_min_unique z idx.2.2.1 idx'.2.2.1 idx idx' mk mk'
  exact sparse_homogeneous_carrier_unique z hw bad.1 bad.2.1 idx.2.2.1 idx.1 bad.2.2.1 carrier carrier'

/-- The actual ordinary rank-Berkeley hypothesis by itself gives arbitrarily
high regulars carrying a weakly normal club ultrafilter equal to restriction
to a stationary fixed-cofinality atom. Its internal ordinal completeness
extends *strictly past* the cofinality on which it concentrates. This does
not assert stationarity of regulars in μ. -/
theorem rankBerkeley_unbounded_measured_gap_atom {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    SparseGapMeasuredEndpoint J ω b := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨t,ot,_,cc⟩ := stratum_cover_color_below_rankBerkeley z hw rb
  obtainₛ T,tr := ⟪{t,t}⟫
  obtain ⟨B,oB,bB,upper⟩ := ordinal_member_bound z ob T
  have tB := upper t ((tr t).mpr (.inl rfl)) ot
  have supply : StratumColorSupply J lam B := fun μ rm bm γ rg gm => by
    obtain ⟨v,hv,_⟩ := cc μ rm (rm.1.1.transitive B bm t tB) γ rg gm
    exact ⟨v,hv⟩
  have fail' (h : SparseGapMeasuredEndpoint J ω B) : False := by
    obtain ⟨γ,μ,X,U,η,Bg,gm,rg,rest⟩ := h
    exact fail ⟨γ,μ,X,U,η,rg.1.1.transitive B Bg b bB,gm,rg,rest⟩
  obtain ⟨l,p,hmin⟩ := sparse_min_bad_exists z (show SparseBadPair J ω lam B from ⟨rb,oB,supply,fail'⟩)
  obtain ⟨r,lr,rr⟩ := unbounded_regulars_of_rankBerkeley z hw hmin.1.1 l hmin.1.1.1
  obtain ⟨k₀,ok,er⟩ := sparse_homogeneous_carrier_exists z hw hmin.1.1 hmin.1.2.1 rr lr hmin.1.2.2.1
  obtainₛ K,sK := ⟪succₛ(k₀)⟫
  have oK := KP.successor_isOrdinal (ZF.modelsKP z) ok sK
  obtain ⟨H,cH⟩ := er K oK sK.predecessor_mem
  obtain ⟨d,Q,hidx⟩ := sparse_min_index_exists z (show SparseIndexData J ω l p r K from ⟨rr,lr,oK,H,cH⟩)
  obtain ⟨_,ld,oQ,H',cH'⟩ := hidx.1
  have key : MarkedSparseCounterCarrier J H' := ⟨ω,l,p,d,Q,hw,hmin,hidx,cH'⟩
  let φ : Formula 1 1 := markedSparseCounterCarrier_m (𝒞 := kpair_convention_l) (.bound 0)
  have closed : φ.FreeClosed := by exact markedSparseCounterCarrier_m_freeClosed kpair_convention_l (.bound 0 : Term 1) rfl
  have test S : Formula.satisfies (stratumUnary S) φ ↔ MarkedSparseCounterCarrier J S := by
    change Formula.satisfies _ (markedSparseCounterCarrier_m (𝒞 := kpair_convention_l) (.bound 0)) ↔ _
    exact markedSparseCounterCarrier_sat_l J z.1 _ _
  obtain ⟨big,members,v,vl,color⟩ := sparse_homogeneous_carrier_properties z oQ hidx.1.1 hmin.1.2.2.1 cH'
  obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection z J (hidx.1.1.1.1.transitive l ld)
  obtain ⟨F,fi⟩ := ZF.exists_compositionInjection z J ui big.choose_spec
  obtain ⟨γ,μ,ν,k,U,X,γH,μH,_,pg,gm,_,_,_,ul,_,wn,_,XU,piece,sl⟩ :=
    orbit_seed_selects_stratum_atom_of_homogeneous_color z hw hmin.1.1 vl φ closed ((test H').mpr key)
      (fun G hp => sparse_counter_carrier_unique z ((test G).mp hp) key)
      fi (fun x xH => ⟨(members x xH).1,(members x xH).2.1⟩) color
  obtain ⟨η,ge,comp⟩ := sparse_measured_atom_complete_past_its_cofinality z hw (members μ μH).2
    (members γ γH).2.1 (members γ γH).2.2.1 gm sl
  exact hmin.1.2.2.2 ⟨γ,μ,X,U,η,pg,gm,(members γ γH).2.1,(members μ μH).2.1,
    ge,piece,XU,sl,ul,wn,comp,(members γ γH).2.2.1,(members μ μH).2⟩

theorem rankBerkeley_unbounded_measured_weak_normal_atomic_stratum {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    SparseMeasuredEndpoint J b := by
  obtain ⟨γ,μ,X,U,η,bγ,gm,rg,rm,ge,p,XU,sl,ul,wn,cp,nd,sp⟩ :=
    rankBerkeley_unbounded_measured_gap_atom z hw rb ob
  exact ⟨γ,μ,X,U,η,bγ,gm,rg,rm,ge,p,XU,sl,ul,wn,cp,nd,sp.2.1⟩

theorem rankBerkeley_unbounded_weak_normal_atomic_stratum {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    SparseOrbitEndpoint J b := by
  obtain ⟨γ,μ,X,U,η,bγ,gm,rg,rm,ge,atX,XU,sl,ul,wn,cp,_,_⟩ :=
    rankBerkeley_unbounded_measured_weak_normal_atomic_stratum z hw rb ob
  exact ⟨γ,μ,X,U,η,bγ,gm,rg,rm,ge,atX,XU,sl,ul,wn,cp⟩

#print axioms rankBerkeley_unbounded_measured_gap_atom
#print axioms rankBerkeley_unbounded_measured_weak_normal_atomic_stratum
#print axioms rankBerkeley_unbounded_weak_normal_atomic_stratum

end Goldberg.Internal
