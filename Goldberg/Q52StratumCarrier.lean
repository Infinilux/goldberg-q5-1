
import Goldberg.Q52StratumColor
import Goldberg.Q52Homogeneous
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section CarrierSyntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SparseColorEntry / sparseColorEntry_m[𝒞] (lam K f q) in M using I :=
  ⟪∃ i ∈ K, ∃ j ∈ K, i ∈ j ∧ ∃ v ∈ lam, ∃ t r s,
    pairCodes(t,i,j) ∧ pairCodes(q,t,v) ∧ rd_entry0_sat_l(i,r,f) ∧ rd_entry0_sat_l(j,s,f) ∧ StratumCoverColor(r,s,v)⟫
set_predicate SparseColorTable / sparseColorTable_m[𝒞] (lam K f c) in M using I :=
  ⟪∀ q, q ∈ c ↔ SparseColorEntry(lam,K,f,q)⟫
set_predicate SparseHomogeneousCarrier / sparseHomogeneousCarrier_m[𝒞] (ω lam b d K H) in M using I :=
  ⟪∃ f c B v, SparseBlock(ω,b,K,f) ∧ SparseColorTable(lam,K,f,c) ∧
     ERCanonicalHomogeneous(K,lam,c,d,v,B) ∧ ∀ x, x ∈ H ↔ ∃ i ∈ B, rd_entry0_sat_l(i,x,f)⟫
end CarrierSyntax

private theorem sparse_colorTable_exists (lam K f : M.Domain) :
    ∃ c, SparseColorTable J lam K f c := by
  obtainₛ KK,kk := ⟪K × K⟫ using J
  obtainₛ P,pp := ⟪KK × lam⟫ using J
  obtainₛ c,cr := ⟪q ∈ P | SparseColorEntry(lam,K,f,q)⟫ using J
  refine ⟨c,fun q => (cr q).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨i,ik,j,jk,_,v,vl,t,_,_,pt,qt,_⟩ := h
  exact (pp q).mpr ⟨t,(kk t).mpr ⟨i,ik,j,jk,pt⟩,v,vl,qt⟩

private theorem sparse_color_read {lam K f c i j v : M.Domain}
    (cr : SparseColorTable J lam K f c) :
    ProductValue J i j v c ↔ M.mem i K ∧ M.mem j K ∧ M.mem i j ∧ M.mem v lam ∧
      ∃ r s, M.PairMember J i r f ∧ M.PairMember J j s f ∧ StratumCoverColor J r s v := by
  constructor
  · rintro ⟨t,pt,q,qt,qc⟩
    obtain ⟨a,ak,b,bk,ab,w,wl,u,r,s,pu,qu,ar,bs,co⟩ := (cr q).mp qc
    obtain ⟨rfl,rfl⟩ := (J).injective qt qu
    obtain ⟨rfl,rfl⟩ := (J).injective pt pu
    exact ⟨ak,bk,ab,wl,r,s,ar,bs,co⟩
  · rintro ⟨ik,jk,ij,vl,r,s,ir,js,co⟩
    obtain ⟨t,pt⟩ := (J).total i j
    obtain ⟨q,qt⟩ := (J).total t v
    exact ⟨t,pt,q,qt,(cr q).mpr ⟨i,ik,j,jk,ij,v,vl,t,r,s,pt,qt,ir,js,co⟩⟩

theorem sparse_block_color_is_ER_coloring {ω lam b K f c : M.Domain}
    (bl : SparseBlock J ω b K f) (cr : SparseColorTable J lam K f c)
    (colors : ∀ μ, M.IsRegularCardinal J μ → M.mem b μ →
      ∀ γ, M.IsRegularCardinal J γ → M.mem γ μ → ∃ v, M.mem v lam ∧ StratumCoverColor J γ μ v) :
    ERColoring z K lam c := by
  obtain ⟨out,inc⟩ := sparse_block_outputs z bl
  refine ⟨fun i j ik jk ij => ?_,fun i j v w v₀ w₀ => ?_⟩
  · obtain ⟨r,ir⟩ := (bl.1.2.2 i).mp ik
    obtain ⟨s,js⟩ := (bl.1.2.2 j).mp jk
    obtain ⟨v,vl,co⟩ := colors s (out j s js).2.1 (out j s js).1 r (out i r ir).2.1 (inc i j r s ir js ij)
    exact ⟨v,vl,(sparse_color_read z cr).mpr ⟨ik,jk,ij,vl,r,s,ir,js,co⟩⟩
  · obtain ⟨_,_,_,_,r,s,ir,js,ov,cv,mv⟩ := (sparse_color_read z cr).mp v₀
    obtain ⟨_,_,_,_,r',s',ir',js',ow,cw,mw⟩ := (sparse_color_read z cr).mp w₀
    obtain rfl := bl.1.2.1.2 i r r' ir ir'
    obtain rfl := bl.1.2.1.2 j s s' js js'
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ov ow with e | vw | wv
    · exact e
    · exact (mw v vw cv).elim
    · exact (mv w wv cw).elim

/-- Apply the genuine choice-free Erdős–Rado theorem to the actual atom
color on the canonical sparse block; lift the homogeneous indices to the
actual regular cardinals. Both sets are internal, not classes. -/
theorem sparse_homogeneous_carrier_exists
    {ω lam b d : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) (reg : M.IsRegularCardinal J d) (ld : M.mem lam d)
    (colors : ∀ μ, M.IsRegularCardinal J μ → M.mem b μ →
      ∀ γ, M.IsRegularCardinal J γ → M.mem γ μ → ∃ v, M.mem v lam ∧ StratumCoverColor J γ μ v) :
    ∃ k₀, M.IsOrdinal k₀ ∧ ∀ K, M.IsOrdinal K → M.mem k₀ K →
      ∃ H, SparseHomogeneousCarrier J ω lam b d K H := by
  obtain ⟨k₀,ok,er⟩ := er_canonical_threshold_exists z reg ld
  refine ⟨k₀,ok,fun K oK kk => ?_⟩
  obtain ⟨f,bl,_⟩ := sparse_block_exists_unique z hw rb ob oK
  obtain ⟨c,cr⟩ := sparse_colorTable_exists z lam K f
  obtain ⟨v,B,canon⟩ := er K c oK kk (sparse_block_color_is_ER_coloring z bl cr colors)
  obtain ⟨D,dr⟩ := ZF.exists_range_of_setFunction z J bl.1.2.1 bl.1.2.2
  obtainₛ H,hr := ⟪x ∈ D | ∃ i ∈ B, rd_entry0_sat_l(i,x,f)⟫
  exact ⟨H,f,c,B,v,bl,cr,canon,fun x => (hr x).trans ⟨And.right,fun ⟨i,ib,ix⟩ =>
    ⟨(dr x).mpr ⟨i,ix⟩,i,ib,ix⟩⟩⟩

theorem sparse_homogeneous_carrier_unique
    {ω lam b d K H H' : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d)
    (colors : ∀ μ, M.IsRegularCardinal J μ → M.mem b μ →
      ∀ γ, M.IsRegularCardinal J γ → M.mem γ μ → ∃ v, M.mem v lam ∧ StratumCoverColor J γ μ v)
    (x : SparseHomogeneousCarrier J ω lam b d K H) (x' : SparseHomogeneousCarrier J ω lam b d K H') :
    H = H' := by
  obtain ⟨f,c,B,v,bl,cr,can,hr⟩ := x
  obtain ⟨g,c',B',v',bl',cr',can',hr'⟩ := x'
  obtain ⟨F,_,u⟩ := sparse_block_exists_unique z hw rb ob oK
  obtain rfl := u f bl
  obtain rfl := u g bl'
  obtain rfl := z.1.eq_of_same_members c c' fun q => (cr q).trans (cr' q).symm
  obtain ⟨_,rfl⟩ := er_canonical_unique z oK reg.1.1 rb.1 (sparse_block_color_is_ER_coloring z bl cr colors) can can'
  exact z.1.eq_of_same_members H H' fun x => (hr x).trans (hr' x).symm

#print axioms sparse_homogeneous_carrier_exists
#print axioms sparse_homogeneous_carrier_unique

theorem sparse_homogeneous_carrier_properties
    {ω lam b d K H : M.Domain} (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d)
    (colors : ∀ μ, M.IsRegularCardinal J μ → M.mem b μ →
      ∀ γ, M.IsRegularCardinal J γ → M.mem γ μ → ∃ v, M.mem v lam ∧ StratumCoverColor J γ μ v)
    (hh : SparseHomogeneousCarrier J ω lam b d K H) :
    M.CardinalLessOrEqual J d H ∧
    (∀ x, M.mem x H → M.mem b x ∧ StratumSparseMeasured J ω x) ∧
    ∃ v, M.mem v lam ∧
      ∀ γ μ, M.mem γ H → M.mem μ H → M.mem γ μ → StratumCoverColor J γ μ v := by
  obtain ⟨f,c,B,v,bl,cr,canon,hr⟩ := hh
  obtain ⟨vl,bk,col,⟨k,ki,_⟩⟩ := er_canonical_is_homogeneous z oK reg
    (sparse_block_color_is_ER_coloring z bl cr colors) canon
  obtain ⟨good,inc⟩ := sparse_block_outputs z bl
  obtainₛ g,gr := ⟪f ↾ B⟫ using J
  have gfn : M.IsSetFunctionFromTo J g B H := by
    refine ⟨⟨gr.1,fun i x y ix iy => bl.1.2.1.2 i x y ((gr.2 i x).mp ix).2 ((gr.2 i y).mp iy).2⟩,?_,fun i iB => ?_⟩
    · intro i
      constructor
      · intro iB
        obtain ⟨x,ix⟩ := (bl.1.2.2 i).mp (bk i iB)
        exact ⟨x,(gr.2 i x).mpr ⟨iB,ix⟩⟩
      · rintro ⟨x,ix⟩
        exact ((gr.2 i x).mp ix).1
    · obtain ⟨x,ix⟩ := (bl.1.2.2 i).mp (bk i iB)
      exact ⟨x,(hr x).mpr ⟨i,iB,ix⟩,(gr.2 i x).mpr ⟨iB,ix⟩⟩
  have gin : M.IsSetInjectionFromTo J g B H := ⟨gfn,fun i j x ix jx => by
    obtain ⟨iB,ix'⟩ := (gr.2 i x).mp ix
    obtain ⟨jB,jx'⟩ := (gr.2 j x).mp jx
    rcases oK.compare_eq_l z.1 (bk i iB) (bk j jB) with eq | ij | ji
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) x (inc i j x x ix' jx' ij)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) x (inc j i x x jx' ix' ji)).elim⟩
  refine ⟨ZF.exists_compositionInjection z J ki gin,fun x xH => ?_,v,vl,fun γ μ gH mH gm => ?_⟩
  · obtain ⟨i,_,ix⟩ := (hr x).mp xH
    exact good i x ix
  · obtain ⟨i,iB,ig⟩ := (hr γ).mp gH
    obtain ⟨j,jB,jm⟩ := (hr μ).mp mH
    have ij : M.mem i j := by
      rcases oK.compare_eq_l z.1 (bk i iB) (bk j jB) with eq | ij | ji
      · subst j
        exact (KP.mem_irrefl_d (ZF.modelsKP z) μ ((bl.1.2.1.2 i γ μ ig jm) ▸ gm)).elim
      · exact ij
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ ((good j μ jm).2.1.1.1.transitive γ gm μ (inc j i μ γ jm ig ji))).elim
    obtain ⟨_,_,_,_,r,s,ir,js,co⟩ := (sparse_color_read z cr).mp (col i j iB jB ij)
    obtain rfl := bl.1.2.1.2 i γ r ig ir
    obtain rfl := bl.1.2.1.2 j μ s jm js
    exact co

#print axioms sparse_homogeneous_carrier_properties

end Goldberg.Internal
