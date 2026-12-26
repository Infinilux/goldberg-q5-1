import Goldberg.Q52InvariantBase

/-! A higher rank selfmap fixing the carrier and reflecting inner
rank sends the actual image-intersection filter to a filter
containing its image seed. The general saturation and compatibility
theorems then furnish a highly complete ultrafilter extension. -/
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
set_predicate Q52FixedRankMapSet / q52FixedRankMapSet_m[𝒞] (ω V δ E) in M using I :=
  ⟪∀ j, j ∈ E ↔ ∃ c R, smem_sat_l(c,V,R) ∧ smap_sat_l(ω,c,c,V,V,j) ∧ rd_entry0_sat_l(δ,δ,j)⟫
end
noncomputable abbrev q52FixedMapSetFormula : Formula 1 4 :=
  q52FixedRankMapSet_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
noncomputable abbrev q52ImageFilterFormula : Formula 1 4 :=
  q52ImageFilter_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)

/-- The actual full set of elementary selfmaps of one rank fixing
δ is a subset of the powerset of the Cartesian square of the rank. -/
theorem fixed_rank_map_set_exists (ω V δ : M.Domain) :
    ∃ E, Q52FixedRankMapSet J ω V δ E := by
  obtainₛ C,cC := ⟪V × V⟫ using J
  obtainₛ P,pP := ⟪𝒫(C)⟫
  obtainₛ E,eE := ⟪j ∈ P | ∃ c R, smem_sat_l(c,V,R) ∧ smap_sat_l(ω,c,c,V,V,j) ∧
    rd_entry0_sat_l(δ,δ,j)⟫ using J
  refine ⟨E,fun j => (eE j).trans ⟨And.right,fun ⟨c,R,src,map,df⟩ => ?_⟩⟩
  have fn := map.1.1
  have sub : M.MemberSubset j C := fun p pp => by
    obtain ⟨x,y,pair⟩ := fn.1.1 p pp
    have edge : M.PairMember J x y j := ⟨p,pair,pp⟩
    exact (cC p).mpr ⟨x,fn.input_mem_of_pairMember edge,y,fn.output_mem_of_pairMember edge,pair⟩
  exact ⟨(pP j).mpr sub,c,R,src,map,df⟩

/-- The higher map's actual image of the constructed filter contains
the ordinary image seed i[δ]. The restriction of i to the fixed
inner rank is itself among the image embedding family. -/
theorem invariant_image_filter_derived_saturation
    {ω α V δ E Z G β H c R i k k' : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (_lim : M.IsLimitOrdinal α)
    (ωV : M.mem ω V) (δV : M.mem δ V)
    (hH : V_d J β H) (hl : M.IsLimitOrdinal β) (αβ : M.mem α β)
    (src : Smem_d J c H R) (map : Smap_d J ω c c H H i)
    (crit : Rd_entry_d k k' i) (moved : M.mem k k') (klim : M.IsLimitOrdinal k)
    (ωk : M.mem ω k) (fixed : ∀ x, M.mem x k → Rd_entry_d x x i)
    (αfix : Rd_entry_d α α i) (dfix : Rd_entry_d δ δ i)
    (EH : M.mem E H) (ZH : M.mem Z H) (GH : M.mem G H)
    (zne : ∃ x, M.mem x Z)
    (eread : Q52FixedRankMapSet J ω V δ E)
    (gread : Q52ImageFilter (M := M) δ Z E G)
    (rs : Lr_reflect_d (satFormula : Formula 1 4) H)
    (rm : Lr_reflect_d (smemFormula : Formula 1 3) H)
    (rr : Lr_reflect_d (rankFormula : Formula 1 2) H)
    (re : Lr_reflect_d q52FixedMapSetFormula H)
    (rg : Lr_reflect_d q52ImageFilterFormula H) :
    Q52Saturated z δ G k := by
  have tr := v_transitive_l J hH
  have tv := v_transitive_l J rk
  obtain ⟨W,_,ve⟩ := map.1.1.2.2 V (ZF.v_mem_l J z rk hH αβ)
  obtain ⟨c₀,c₁,R₀,R₁,j,rW,s₀,s₁,jmap,jread⟩ := restrict_rank_of_reflected_satisfaction z hw
    hH hl src map crit klim ωk fixed rk ⟨ω,ωV⟩ αfix ve rs rm rr
  have eqW := ZF.v_unique_l J z rW rk
  subst W
  obtain ⟨ec,eR⟩ := smem_unique_l J z.1 s₁ s₀
  subst c₁
  subst R₁
  obtain ⟨E',_,ee⟩ := map.1.1.2.2 E EH
  obtain ⟨Z',_,ze⟩ := map.1.1.2.2 Z ZH
  obtain ⟨G',_,ge⟩ := map.1.1.2.2 G GH
  have emove := graph_reflected_transfer z hw tr src map q52FixedMapSetFormula (by decide) re
    (quadruple M ω V δ E) (quadruple M ω V δ E')
    (Fin.cases (fixed ω ωk) (Fin.cases ve (Fin.cases dfix (Fin.cases ee (fun i => Fin.elim0 i)))))
  rw [q52FixedRankMapSet_sat_l J z.1,q52FixedRankMapSet_sat_l J z.1] at emove
  have Eread := emove.mp eread
  have je : M.mem j E' := (Eread j).mpr ⟨c₀,R₀,s₀,jmap,(jread δ δ).mpr ⟨δV,dfix⟩⟩
  have gmove := graph_reflected_transfer z hw tr src map q52ImageFilterFormula (by decide) rg
    (quadruple M δ Z E G) (quadruple M δ Z' E' G')
    (Fin.cases dfix (Fin.cases ze (Fin.cases ee (Fin.cases ge (fun i => Fin.elim0 i)))))
  rw [q52ImageFilter_sat_l z.1,q52ImageFilter_sat_l z.1] at gmove
  have Gread := gmove.mp gread
  have zn' : ∃ x, M.mem x Z' := by
    obtain ⟨x,xz⟩ := zne
    obtain ⟨y,_,xe⟩ := map.1.1.2.2 x (tr Z ZH x xz)
    exact ⟨y,(map.member_l J z hw src src xe ze).mp xz⟩
  obtain ⟨S,small,sS⟩ := singleton_image_small_family z zn' je
  obtainₛ I,hI := ⟪x ∈ δ | ∃ t ∈ δ, rd_entry0_sat_l(t,x,i)⟫ using J
  have id : M.MemberSubset I δ := fun x xi => ((hI x).mp xi).1
  have base : Q52CommonImageBelow (M := M) δ S I := by
    refine ⟨id,fun x xd all => ?_⟩
    obtain ⟨t,td,tx⟩ := all j ((sS j).mpr rfl)
    exact (hI x).mpr ⟨xd,t,td,((jread t x).mp tx).2⟩
  have IG : M.mem I G' := (Gread I).mpr ⟨id,S,small,base⟩
  exact derived_image_filter_saturation z hw hH hl hH src src map dfix ge crit moved fixed
    (fun x xi => ((hI x).mp xi).2) IG

#print axioms fixed_rank_map_set_exists
#print axioms invariant_image_filter_derived_saturation
end Goldberg.Internal
