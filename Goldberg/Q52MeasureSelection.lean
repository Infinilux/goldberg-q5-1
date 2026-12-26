import Goldberg.Q52SampleMeasure
import Goldberg.Q52ClubCompleteness
import Goldberg.Q52FixedStratum
import Goldberg.Q52WellorderedUltrafilters
import Goldberg.ClosedParameterAnswer
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! Candidate-selection constraints for Q5.2. All compression tables and
measure projections are actual sets of the original ZF model. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.LargeCardinal YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section CompressionSyntax
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
set_predicate CompressionValue / compressionValue_m[𝒞] (p e b d x v) in M using K :=
  ⟪∃ a, Formula.satisfies_orderedPairMem_iff(x,a,p) ∧
    ((b ∈ a ∧ ∃ g, Formula.satisfies_orderedPairMem_iff(x,g,e) ∧
        Formula.satisfies_orderedPairMem_iff(b,v,g)) ∨
      (b ∉ a ∧ Formula.satisfies_extensionalEq_iff_eq(v,d)))⟫

set_predicate CompressionConstant / compressionConstant_m[𝒞] (U p e b d v) in M using K :=
  ⟪∃ A ∈ U, ∀ x ∈ A, CompressionValue(p,e,b,d,x,v)⟫
end CompressionSyntax

/-- Uniformly large ordinal projection is incompatible with a genuine
sample field injecting its value into a fixed smaller ordinal.
In particular, if δ=κ⁺, adding actual injections of the projected ordinal
into κ cannot preserve a δ-complete atom. Completeness alone is enough:
normality, Łoś, choice of injection witnesses, and choice of large sets
are not assumptions. -/
theorem no_complete_uniform_compressed_samples
    {δ κ X U p e E d : M.Domain}
    (card : M.IsCardinal J δ) (κδ : M.mem κ δ) (dκ : M.mem d κ)
    (ult : Maximal_d (ℳ := M) X U) (complete : OrdComplete z δ U)
    (pf : M.IsSetFunctionFromTo J p X δ) (ef : M.IsSetFunctionFromTo J e X E)
    (inject : ∀ x a g, M.PairMember J x a p → M.PairMember J x g e →
      M.IsSetInjectionFromTo J g a κ)
    (tails : ∀ b, M.mem b δ → ∃ A, M.mem A U ∧
      ∀ x a, M.mem x A → M.PairMember J x a p → M.mem b a) : False := by
  have read {b x v : M.Domain} (xX : M.mem x X) (h : CompressionValue J p e b d x v) :
      M.mem v κ := by
    obtain ⟨a,xa,case'⟩ := h
    rcases case' with ⟨_,g,xg,bv⟩ | ⟨_,rfl⟩
    · exact (inject x a g xa xg).1.output_mem_of_pairMember bv
    · exact dκ
  have uniq {b x v w : M.Domain}
      (hv : CompressionValue J p e b d x v) (hw : CompressionValue J p e b d x w) : v = w := by
    obtain ⟨a,xa,hv⟩ := hv
    obtain ⟨a',xa',hw⟩ := hw
    obtain rfl := pf.1.2 x a a' xa xa'
    rcases hv with ⟨ba,g,xg,bv⟩ | ⟨nb,rfl⟩ <;>
      rcases hw with ⟨ba',g',xg',bw⟩ | ⟨nb',rfl⟩
    · obtain rfl := ef.1.2 x g g' xg xg'
      exact (inject x a g xa xg).1.1.2 b v w bv bw
    · exact (nb' ba).elim
    · exact (nb ba').elim
    · rfl
  have all (b : M.Domain) (bδ : M.mem b δ) :
      ∃ v, M.mem v κ ∧ CompressionConstant J U p e b d v := by
    obtainₛ f,ff,fr := ⟪x ∈ X ↦ v ∈ κ | CompressionValue(p,e,b,d,x,v)⟫ using J
    · intro x xX
      obtain ⟨a,_,xa⟩ := pf.2.2 x xX
      by_cases ba : M.mem b a
      · obtain ⟨g,_,xg⟩ := ef.2.2 x xX
        obtain ⟨v,_,bv⟩ := (inject x a g xa xg).1.2.2 b ba
        exact ⟨v,a,xa,.inl ⟨ba,g,xg,bv⟩⟩
      · exact ⟨d,a,xa,.inr ⟨ba,rfl⟩⟩
    · intro x _ v w hv hw
      exact uniq hv hw
    · intro x v xX h
      exact read xX h
    obtain ⟨A,AU,v,hr⟩ := large_constant_of_ordinal_complete z ult complete κδ ff
    obtain ⟨x,xA⟩ := ult.2.1 A AU
    exact ⟨v,ff.output_mem_of_pairMember (hr x xA),A,AU,fun x xA => ((fr x v).mp (hr x xA)).2⟩
  have cu {b v w} (h : CompressionConstant J U p e b d v) (h' : CompressionConstant J U p e b d w) :
      v = w := by
    obtain ⟨A,AU,hr⟩ := h
    obtain ⟨B,BU,hr'⟩ := h'
    obtain ⟨T,TU,ta,tb⟩ := ult.1.2.2.2 A B AU BU
    obtain ⟨x,xt⟩ := ult.2.1 T TU
    exact uniq (hr x (ta x xt)) (hr' x (tb x xt))
  obtainₛ f,ff,fr := ⟪b ∈ δ ↦ v ∈ κ | CompressionConstant(U,p,e,b,d,v)⟫ using J
  case bound =>
    intro b v bδ hv
    obtain ⟨w,wκ,hw⟩ := all b bδ
    exact (cu hv hw).symm ▸ wκ
  apply ZF.cardinal_not_le_member_l J z card κδ
  refine ⟨f,ff,fun b c v bv cv => ?_⟩
  obtain ⟨A,AU,ar⟩ := ((fr b v).mp bv).2
  obtain ⟨B,BU,br⟩ := ((fr c v).mp cv).2
  obtain ⟨D,DU,dr⟩ := tails b (ff.input_mem_of_pairMember bv)
  obtain ⟨L,LU,lr⟩ := tails c (ff.input_mem_of_pairMember cv)
  obtain ⟨Y,YU,ya,yb⟩ := ult.1.2.2.2 A B AU BU
  obtain ⟨Z,ZU,zy,zd⟩ := ult.1.2.2.2 Y D YU DU
  obtain ⟨T,TU,tz,tl⟩ := ult.1.2.2.2 Z L ZU LU
  obtain ⟨x,xt⟩ := ult.2.1 T TU
  have xy := zy x (tz x xt)
  have xX := ult.1.1 T TU x xt
  obtain ⟨a,_,xa⟩ := pf.2.2 x xX
  obtain ⟨g,_,xg⟩ := ef.2.2 x xX
  have ba := dr x a (zd x (tz x xt)) xa
  have ca := lr x a (tl x xt) xa
  have value {i : M.Domain} (ia : M.mem i a) (h : CompressionValue J p e i d x v) :
      M.PairMember J i v g := by
    obtain ⟨a',xa',cases'⟩ := h
    obtain rfl := pf.1.2 x a a' xa xa'
    rcases cases' with ⟨_,g',xg',iv⟩ | ⟨ni,_⟩
    · obtain rfl := ef.1.2 x g g' xg xg'
      exact iv
    · exact (ni ia).elim
  exact (inject x a g xa xg).2 b c v (value ba (ar x (ya x xy))) (value ca (br x (yb x xy)))


section LiftSyntax
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
set_predicate CompressionCore / compressionCore_m[𝒞] (δ X p A B) in M using K :=
  ⟪∀ a, a ∈ B ↔ a ∈ δ ∧ ∀ x ∈ X, Formula.satisfies_orderedPairMem_iff(x,a,p) → x ∈ A⟫
end LiftSyntax

/-- Lift a filter along an actual surjective projection, without choosing
any points of its fibres. Ordinal completeness belongs to the lifted
filter itself before one asks about any atom. -/
theorem compression_lift_complete {δ X U p : M.Domain}
    (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (complete : OrdComplete z δ U)
    (pf : M.IsSetFunctionFromTo J p X δ)
    (onto : M.IsSetSurjectiveOnto J p X δ) :
    ∃ F, IsFilter_d (ℳ := M) X F ∧ Proper_d F ∧ OrdComplete z δ F ∧
      (∀ A, M.mem A F ↔ M.MemberSubset A X ∧
        ∃ B, M.mem B U ∧ CompressionCore J δ X p A B) := by
  obtainₛ F,fr := ⟪A ∈ 𝒫(X) | ∃ B ∈ U, CompressionCore(δ,X,p,A,B)⟫ using J
  have core_up {A B : M.Domain} (AU : M.mem A F)
      (AB : M.MemberSubset A B) (BX : M.MemberSubset B X) : M.mem B F := by
    obtain ⟨_,D,DU,dr⟩ := (fr A).mp AU
    obtainₛ C,cr := ⟪a ∈ δ | ∀ x ∈ X, Formula.satisfies_orderedPairMem_iff(x,a,p) → x ∈ B⟫ using J
    exact (fr B).mpr ⟨BX,C,fil.2.2.1 D C DU
      (fun a ad => (cr a).mpr ⟨fil.1 D DU a ad,fun x xX xa => AB x (((dr a).mp ad).2 x xX xa)⟩)
      (fun a ac => ((cr a).mp ac).1),cr⟩
  have pre {D : M.Domain} (DU : M.mem D U) :
      ∃ B, M.mem B F ∧ ∀ x, M.mem x B ↔ M.mem x X ∧
        ∃ a, M.mem a D ∧ M.PairMember J x a p := by
    obtainₛ B,br := ⟪x ∈ X | ∃ a ∈ D, Formula.satisfies_orderedPairMem_iff(x,a,p)⟫ using J
    refine ⟨B,(fr B).mpr ⟨fun x xb => ((br x).mp xb).1,D,DU,fun a => ?_⟩,br⟩
    refine ⟨fun ad => ⟨fil.1 D DU a ad,fun x xX xa => (br x).mpr ⟨xX,a,ad,xa⟩⟩,?_⟩
    intro ⟨aδ,hr⟩
    obtain ⟨x,xX,xa⟩ := onto a aδ
    obtain ⟨b,bD,xb⟩ := ((br x).mp (hr x xX xa)).2
    exact (pf.1.2 x a b xa xb).symm ▸ bD
  have ffil : IsFilter_d (ℳ := M) X F := by
    refine ⟨fun A h => ((fr A).mp h).1,
      (fr X).mpr ⟨fun _ h => h,δ,fil.2.1,fun a => ⟨fun aδ => ⟨aδ,fun _ h _ => h⟩,And.left⟩⟩,
      fun A B AF ab bx => core_up AF ab bx,?_⟩
    intro A B aF bF
    obtain ⟨_,C,CU,cr⟩ := (fr A).mp aF
    obtain ⟨_,D,DU,dr⟩ := (fr B).mp bF
    obtain ⟨L,LU,lc,ld⟩ := fil.2.2.2 C D CU DU
    obtain ⟨Y,YF,yr⟩ := pre LU
    refine ⟨Y,YF,fun x xy => ?_,fun x xy => ?_⟩
    · obtain ⟨xX,a,aL,xa⟩ := (yr x).mp xy
      exact ((cr a).mp (lc a aL)).2 x xX xa
    · obtain ⟨xX,a,aL,xa⟩ := (yr x).mp xy
      exact ((dr a).mp (ld a aL)).2 x xX xa
  refine ⟨F,ffil,?_,?_,fr⟩
  · intro A AF
    obtain ⟨_,B,BU,br⟩ := (fr A).mp AF
    obtain ⟨a,aB⟩ := proper B BU
    obtain ⟨x,xX,xa⟩ := onto a (fil.1 B BU a aB)
    exact ⟨x,((br a).mp aB).2 x xX xa⟩
  · intro γ g γδ gg
    obtainₛ (point) h,hf,hr := ⟪i ∈ γ ↦ B ∈ U |
      ∃ A, Formula.satisfies_orderedPairMem_iff(i,A,g) ∧ CompressionCore(δ,X,p,A,B)⟫ using J
    case value =>
      intro i hi
      obtain ⟨A,AF,iA⟩ := gg.2.2 i hi
      obtain ⟨_,B,BU,br⟩ := (fr A).mp AF
      refine ⟨B,BU,⟨A,iA,br⟩,?_⟩
      intro C hc
      obtain ⟨A',iA',cr⟩ := hc
      obtain rfl := gg.1.2 i A A' iA iA'
      exact z.1.eq_of_same_members B C (fun a => (br a).trans (cr a).symm)
    obtain ⟨L,LU,sub⟩ := complete γ h γδ hf
    obtain ⟨Y,YF,yr⟩ := pre LU
    refine ⟨Y,YF,fun i A hi iA x xy => ?_⟩
    obtain ⟨xX,a,aL,xa⟩ := (yr x).mp xy
    obtain ⟨B,_,iB⟩ := hf.2.2 i hi
    obtain ⟨A',iA',br⟩ := ((hr i B).mp iB).2
    obtain rfl := gg.1.2 i A A' iA iA'
    exact ((br a).mp (sub i B hi iB a aL)).2 x xX xa

/-- The natural enrichment by injection records is a proper complete
filter, but never atomic when the projected cardinal admits compression
into a fixed smaller one on every sample. This is precisely why replacing
the countable sample space in Q5.1 by arbitrary injection records is not
an automatically valid application of Q5.1. -/
theorem compression_enriched_lift_not_atomic
    {δ κ X U p e E d : M.Domain}
    (reg : M.IsRegularCardinal J δ) (κδ : M.mem κ δ) (dκ : M.mem d κ)
    (ult : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (uniform : ∀ A b, M.mem A U → M.mem b δ → ∃ a, M.mem a A ∧ M.mem b a)
    (pf : M.IsSetFunctionFromTo J p X δ) (onto : M.IsSetSurjectiveOnto J p X δ)
    (ef : M.IsSetFunctionFromTo J e X E)
    (inject : ∀ x a g, M.PairMember J x a p → M.PairMember J x g e →
      M.IsSetInjectionFromTo J g a κ) :
    ∃ F, IsFilter_d (ℳ := M) X F ∧ Proper_d F ∧ OrdComplete z δ F ∧
      ¬ Atomic M X F := by
  obtain ⟨F,fil,proper,comp,fr⟩ := compression_lift_complete z ult.1 ult.2.1 complete pf onto
  refine ⟨F,fil,proper,comp,fun atom => ?_⟩
  obtain ⟨B,_,_,V,vult,ext⟩ := atom X (fun _ h => h) (fun D DF =>
    (proper D DF).imp fun x xd => ⟨xd,fil.1 D DF x xd⟩)
  have vc := atom_extension_complete z fil comp ext
  apply no_complete_uniform_compressed_samples z reg.isCardinal κδ dκ vult vc pf ef inject
  intro b bδ
  obtainₛ C,cr := ⟪a ∈ δ | b ∈ a⟫
  have CU := tail_large_of_uniform z ult uniform bδ cr
  obtainₛ A,ar := ⟪x ∈ X | ∃ a ∈ C, Formula.satisfies_orderedPairMem_iff(x,a,p)⟫ using J
  have AF : M.mem A F := (fr A).mpr ⟨fun x xa => ((ar x).mp xa).1,C,CU,fun a => by
    refine ⟨fun ac => ⟨((cr a).mp ac).1,fun x xX xa => (ar x).mpr ⟨xX,a,ac,xa⟩⟩,?_⟩
    intro ⟨aδ,hr⟩
    obtain ⟨x,xX,xa⟩ := onto a aδ
    obtain ⟨a',ac,xa'⟩ := ((ar x).mp (hr x xX xa)).2
    exact (pf.1.2 x a a' xa xa').symm ▸ ac⟩
  have AV := (ext A).mpr ⟨fil.1 A AF,A,AF,fun _ h _ => h⟩
  refine ⟨A,AV,fun x a xa xpa => ?_⟩
  obtain ⟨a',ac,xpa'⟩ := ((ar x).mp xa).2
  exact (pf.1.2 x a a' xpa xpa').symm ▸ ((cr a').mp ac).2


/-- At a successor δ=κ⁺ the full injection-record carrier and both
projections are actual internal sets: x is a pair (a,g) with a<δ and
g:a↪κ. There is no choice of one g per a. This carrier supports a
proper δ-complete lift of any uniform δ-complete measure on δ but
cannot support an atom of that lift. -/
theorem actual_successor_compression_carrier_not_atomic
    {δ κ U d : M.Domain}
    (reg : M.IsRegularCardinal J δ) (succ : M.IsCardinalSuccessor J δ κ)
    (dκ : M.mem d κ)
    (ult : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (uniform : ∀ A b, M.mem A U → M.mem b δ → ∃ a, M.mem a A ∧ M.mem b a) :
    ∃ X E p e F, M.IsSetFunctionFromTo J p X δ ∧ M.IsSetSurjectiveOnto J p X δ ∧
      M.IsSetFunctionFromTo J e X E ∧
      (∀ x a g, M.PairMember J x a p → M.PairMember J x g e →
        M.IsSetInjectionFromTo J g a κ) ∧
      IsFilter_d (ℳ := M) X F ∧ Proper_d F ∧ OrdComplete z δ F ∧ ¬ Atomic M X F := by
  let K := ZF.modelsKP z
  obtainₛ D,dr := ⟪δ × κ⟫ using J
  obtainₛ E,er := ⟪𝒫(D)⟫
  obtainₛ P,pr := ⟪δ × E⟫ using J
  obtainₛ X,xr := ⟪x ∈ P |
    ∃ a ∈ δ, ∃ g ∈ E, KPair_d(x,a,g) ∧ co_inj0_sat_l(a,κ,g)⟫
  obtainₛ (point) p,pf,phr := ⟪x ∈ X ↦ a ∈ δ | ∃ g ∈ E, KPair_d(x,a,g)⟫
  · intro x xX
    obtain ⟨_,a,aδ,g,gE,xag,_⟩ := (xr x).mp xX
    exact ⟨a,aδ,⟨g,gE,xag⟩,fun b ⟨h,_,xbg⟩ => (kpair_injective_l M xag xbg).1⟩
  have onto : M.IsSetSurjectiveOnto J p X δ := by
    intro a aδ
    obtain ⟨g,gi⟩ := ZF.cardinal_succ_bound_l J z succ aδ
    have gE : M.mem g E := (er g).mpr (fun q qg => by
      obtain ⟨b,c,bc⟩ := gi.1.1.1 q qg
      have bg : M.PairMember J b c g := ⟨q,bc,qg⟩
      exact (dr q).mpr ⟨b,reg.isCardinal.1.transitive a aδ b (gi.1.input_mem_of_pairMember bg),
        c,gi.1.output_mem_of_pairMember bg,bc⟩)
    obtain ⟨x,xag⟩ := (kp_pair_l K).total a g
    have xp := (pr x).mpr ⟨a,aδ,g,gE,xag⟩
    have xX := (xr x).mpr ⟨xp,a,aδ,g,gE,xag,(co_inj0_iff_l K).mpr gi⟩
    exact ⟨x,xX,(phr x a).mpr ⟨xX,g,gE,xag⟩⟩
  obtainₛ (point) e,ef,ehr := ⟪x ∈ X ↦ g ∈ E | ∃ a ∈ δ, KPair_d(x,a,g)⟫
  · intro x xX
    obtain ⟨_,a,aδ,g,gE,xag,_⟩ := (xr x).mp xX
    exact ⟨g,gE,⟨a,aδ,xag⟩,fun h ⟨b,_,xbh⟩ => (kpair_injective_l M xag xbh).2⟩
  have inject x a g (xa : M.PairMember J x a p) (xg : M.PairMember J x g e) :
      M.IsSetInjectionFromTo J g a κ := by
    obtain ⟨g',_,xag'⟩ := ((phr x a).mp xa).2
    obtain ⟨a',_,xa'g⟩ := ((ehr x g).mp xg).2
    obtain ⟨_,a₀,_,g₀,_,xag₀,gi⟩ := (xr x).mp (pf.input_mem_of_pairMember xa)
    obtain ⟨ea,_⟩ := kpair_injective_l M xag' xag₀
    obtain ⟨_,eg⟩ := kpair_injective_l M xa'g xag₀
    exact eg.symm ▸ ea.symm ▸ (co_inj0_iff_l K).mp gi
  obtain ⟨F,fil,proper,comp,no⟩ := compression_enriched_lift_not_atomic z reg succ.2.1 dκ ult complete uniform pf onto ef inject
  exact ⟨X,E,p,e,F,pf,onto,ef,inject,fil,proper,comp,no⟩


section ActualSampleSeed
set_predicate SampleGoodClub / sampleGoodClub_m (D A B) in M :=
  ⟪∃ C ∈ D, ∀ x ∈ A, x ⊆ C → x ∈ B⟫
set_predicate SampleBadClub / sampleBadClub_m (D A B) in M :=
  ⟪∃ C ∈ D, ∀ x ∈ A, x ⊆ C → x ∉ B⟫
set_predicate SampleInside / sampleInside_m (A C B) in M :=
  ⟪∀ x ∈ A, x ⊆ C → x ∈ B⟫
set_predicate SampleOutside / sampleOutside_m (A C B) in M :=
  ⟪∀ x ∈ A, x ⊆ C → x ∉ B⟫
end ActualSampleSeed

/-- A sample atom, including the full countable-sample carrier, has
well-founded internal reduced products in all ordinal ranges. This
retains the original source and is not merely well-foundedness of
its minimum-coordinate pushforward. -/
theorem sample_atom_full_wellfounded_of_asc
    {ω θ Vθ Pθ κ δ X S F A G ξ : M.Domain}
    (hw : M.IsOmega ω) (wθ : M.mem ω θ)
    (asc : AlmostSupercompactLimit z ω θ)
    (rθ : V_d J θ Vθ) (pθ : M.IsPowerSetOf Pθ Vθ)
    (hart : M.IsHartogsNumber J κ Pθ) (κδ : M.mem κ δ)
    (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (ultra : Maximal_d (ℳ := M) X G)
    (aG : M.mem A G)
    (generated : ∀ B, M.mem B G ↔ M.MemberSubset B X ∧
      ∃ U, M.mem U F ∧ ∀ x, M.mem x U → M.mem x A → M.mem x B)
    (oξ : M.IsOrdinal ξ) :
    ReducedWellFoundedOn z X ξ G := by
  let K := ZF.modelsKP z
  obtainₛ D,dr := ⟪C ∈ 𝒫(δ) | OmegaClub(ω,δ,C)⟫ using J
  have clubs C : M.mem C D ↔ OmegaClub J ω δ C :=
    ⟨fun h => ((dr C).mp h).2,fun h => (dr C).mpr ⟨h.1,h⟩⟩
  have good B (BG : M.mem B G) : SampleGoodClub D A B := by
    obtain ⟨_,U,UF,u⟩ := (generated B).mp BG
    obtain ⟨C,cc,h⟩ := presentation_underClub z hw wδ reg p U UF
    exact ⟨C,(clubs C).mpr cc,fun x xa xc => u x (h x (ultra.1.1 A aG x xa) xc) xa⟩
  have gen : M.MemberSubset F G := fun B BF => (generated B).mpr
    ⟨p.filter.1 B BF,B,BF,fun _ h _ => h⟩
  obtainₛ PX,pX := ⟪𝒫(X)⟫
  have bad B (bx : M.MemberSubset B X) (nBG : ¬ M.mem B G) : SampleBadClub D A B := by
    obtainₛ T,hr := ⟪x ∈ X | x ∉ B⟫
    have TG := (maximal_decides_d K pX ultra bx hr).resolve_left nBG
    obtain ⟨C,cd,inc⟩ := good T TG
    exact ⟨C,cd,fun x xa xc => ((hr x).mp (inc x xa xc)).2⟩
  obtain ⟨p₀,h₀⟩ := (kp_pair_l K).total X G
  obtain ⟨p₁,h₁⟩ := (kp_pair_l K).total D A
  obtain ⟨p₂,h₂⟩ := (kp_pair_l K).total p₀ p₁
  obtain ⟨q,hq⟩ := (kp_pair_l K).total p₂ ξ
  obtain ⟨β,W,rW,lW,qW,θW,_,_⟩ := limit_rank_for_parameters z
    (A := q) (ρ := θ) (lam := θ) (ζ := θ)
  obtain ⟨α,V,c,d,R,T,j,q₀,αθ,rV,lV,src,dst,map,_,eq⟩ :=
    asc ω β W q wθ (ZF.v_ordinal_height_l z rW (v_ordinal_l J rθ) θW) rW lW qW
  have tv := v_transitive_l J rV
  have tw := v_transitive_l J rW
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tv tw src dst map
  obtain ⟨r₂,ξ₀,_,_,_,e₂,eξ⟩ := map.kpair_preimage_l z hw tv tw src dst eq hq
  obtain ⟨r₀,r₁,_,_,_,e₀,e₁⟩ := map.kpair_preimage_l z hw tv tw src dst e₂ h₂
  obtain ⟨X₀,G₀,xv,gv,_,ex,eg⟩ := map.kpair_preimage_l z hw tv tw src dst e₀ h₀
  obtain ⟨D₀,A₀,dv,av,_,ed,ea⟩ := map.kpair_preimage_l z hw tv tw src dst e₁ h₁
  have oξ₀ : M.IsOrdinal ξ₀ := by
    have tr := bd (KP.ord0_m (.bound 0)) (KP.ord0_delta_l ..) (by decide)
      (⟨fun _ => ξ₀,fun _ => ξ₀⟩ : Env M 1) (⟨fun _ => ξ,fun _ => ξ⟩ : Env M 1) (fun _ => eξ)
    rw [KP.ord0_sat_l K,KP.ord0_sat_l K] at tr
    exact tr.mpr oξ
  obtainₛ H,hr := ⟪C ∈ D | ∃ b ∈ V, rd_entry0_sat_l(b,C,j)⟫
  have smallV := boundedIndex_below_hartogs z Classical.em rθ pθ hart κδ reg αθ lV rV
  have smallH := boundedIndex_of_graph_image z Classical.em wδ smallV (fn0_of_function_l K map.1.1)
    (fun C ch => ((hr C).mp ch).2)
  obtain ⟨C,cc,cr⟩ := omegaClub_intersection J z hw wδ reg smallH
    (fun C CH => (clubs C).mp ((hr C).mp CH).1)
  obtainₛ Y,yr := ⟪x ∈ X | x ⊆ C⟫
  have YG := gen Y (p.contains Y ((p.base Y).mpr ⟨C,cc,yr⟩))
  obtain ⟨I,IG,ia,iy⟩ := ultra.1.2.2.2 A Y aG YG
  obtain ⟨x,xi⟩ := ultra.2.1 I IG
  have xa := ia x xi
  have xx := ((yr x).mp (iy x xi)).1
  have xC := ((yr x).mp (iy x xi)).2
  have meet {L₀ : M.Domain} (ld : M.mem L₀ D₀) :
      ∃ L, Rd_entry_d L₀ L j ∧ M.MemberSubset x L := by
    have lv := tv D₀ dv L₀ ld
    obtain ⟨L,_,eL⟩ := map.1.1.2.2 L₀ lv
    have lD := (map.member_l J z hw src dst eL ed).mp ld
    have lH := (hr L).mpr ⟨lD,L₀,lv,eL⟩
    exact ⟨L,eL,fun y yx => ((cr y).mp (xC y yx)).2 L lH⟩
  have goodDelta (B₀ B : M.Domain) (be : Rd_entry_d B₀ B j) :
      SampleGoodClub D₀ A₀ B₀ ↔ SampleGoodClub D A B := by
    have tr := bd (sampleGoodClub_m (.bound 0) (.bound 1) (.bound 2))
      (.existsMem _ (.forallMem _ (.imp (.atom ..) (.mem ..)))) (by decide)
      (triple M D₀ A₀ B₀) (triple M D A B)
      (Fin.cases ed (Fin.cases ea (Fin.cases be (fun i => Fin.elim0 i))))
    rw [sampleGoodClub_sat_l,sampleGoodClub_sat_l] at tr
    exact tr
  have badDelta (B₀ B : M.Domain) (be : Rd_entry_d B₀ B j) :
      SampleBadClub D₀ A₀ B₀ ↔ SampleBadClub D A B := by
    have tr := bd (sampleBadClub_m (.bound 0) (.bound 1) (.bound 2))
      (.existsMem _ (.forallMem _ (.imp (.atom ..) (.neg (.mem ..))))) (by decide)
      (triple M D₀ A₀ B₀) (triple M D A B)
      (Fin.cases ed (Fin.cases ea (Fin.cases be (fun i => Fin.elim0 i))))
    rw [sampleBadClub_sat_l,sampleBadClub_sat_l] at tr
    exact tr
  have trace : Ed_filter_d J j x X₀ G₀ := by
    intro B₀
    constructor
    · intro BG
      have bv := tv G₀ gv B₀ BG
      obtain ⟨B,_,be⟩ := map.1.1.2.2 B₀ bv
      have bg := (map.member_l J z hw src dst be eg).mp BG
      have sub := (map.subset_l z hw tv tw src dst be ex).mpr (ultra.1.1 B bg)
      obtain ⟨L₀,ld,into⟩ := (goodDelta B₀ B be).mpr (good B bg)
      obtain ⟨L,le,xL⟩ := meet ld
      have mem : ∀ x, M.mem x A → M.MemberSubset x L → M.mem x B := by
        have tr := bd (sampleInside_m (.bound 0) (.bound 1) (.bound 2))
          (.forallMem _ (.imp (.atom ..) (.mem ..))) (by decide)
          (triple M A₀ L₀ B₀) (triple M A L B)
          (Fin.cases ea (Fin.cases le (Fin.cases be (fun i => Fin.elim0 i))))
        rw [sampleInside_sat_l,sampleInside_sat_l] at tr
        exact tr.mp into
      exact ⟨sub,B,be,mem x xa xL⟩
    · rintro ⟨sub,B,be,xb⟩
      apply Classical.byContradiction
      intro no
      have bX := (map.subset_l z hw tv tw src dst be ex).mp sub
      have nBG := fun h => no ((map.member_l J z hw src dst be eg).mpr h)
      obtain ⟨L₀,ld,avoid⟩ := (badDelta B₀ B be).mpr (bad B bX nBG)
      obtain ⟨L,le,xL⟩ := meet ld
      have mem : ∀ x, M.mem x A → M.MemberSubset x L → ¬ M.mem x B := by
        have tr := bd (sampleOutside_m (.bound 0) (.bound 1) (.bound 2))
          (.forallMem _ (.imp (.atom ..) (.neg (.mem ..)))) (by decide)
          (triple M A₀ L₀ B₀) (triple M A L B)
          (Fin.cases ea (Fin.cases le (Fin.cases be (fun i => Fin.elim0 i))))
        rw [sampleOutside_sat_l,sampleOutside_sat_l] at tr
        exact tr.mp avoid
      exact mem x xa xL xb
  exact derived_filter_image_reduced_wellfounded z hw rV lV rW lW src dst map
    ex xx eξ oξ₀ eg trace

#print axioms sample_atom_full_wellfounded_of_asc

theorem source_bounded_mod_constant {D δ U b A f : M.Domain}
    (ultra : Maximal_d (ℳ := M) D U) (complete : OrdComplete z δ U)
    (fb : M.IsSetFunctionFromTo J f D δ) (bδ : M.mem b δ) (AU : M.mem A U)
    (bound : ∀ x y, M.mem x A → M.PairMember J x y f → M.mem y b) :
    ∃ y B, M.mem y b ∧ M.mem B U ∧ ∀ x, M.mem x B → M.PairMember J x y f := by
  apply Classical.byContradiction
  intro no
  obtainₛ P,hP := ⟪𝒫(D)⟫
  have existsE {y : M.Domain} (yb : M.mem y b) : ∃ E, M.mem E U ∧ FiberCompl D f y E := by
    obtainₛ F,hF := ⟪x ∈ D | rd_entry0_sat_l(x,y,f)⟫ using J
    obtainₛ E,hE := ⟪x ∈ D | x ∉ F⟫
    rcases maximal_decides_d (ZF.modelsKP z) hP ultra (fun x hx => ((hF x).mp hx).1) hE with FU | EU
    · exact (no ⟨y,F,yb,FU,fun x hx => ((hF x).mp hx).2⟩).elim
    · exact ⟨E,EU,fun x => (hE x).trans ⟨fun ⟨xd,h⟩ => ⟨xd,fun xy => h ((hF x).mpr ⟨xd,xy⟩)⟩,
        fun ⟨xd,h⟩ => ⟨xd,fun xf => h ((hF x).mp xf).2⟩⟩⟩
  obtainₛ g,gg,hg := ⟪y ∈ b ↦ E ∈ U | FiberCompl(D,f,y,E) ∧ E ∈ U⟫ using J
  · intro y hy
    obtain ⟨E,EU,hE⟩ := existsE hy
    exact ⟨E,hE,EU⟩
  · intro y _ E E' h h'
    exact z.1.eq_of_same_members E E' (fun x => (h.1 x).trans (h'.1 x).symm)
  obtain ⟨X,XU,all⟩ := complete b g bδ gg
  obtain ⟨Y,YU,yx,ya⟩ := ultra.1.2.2.2 X A XU AU
  obtain ⟨x,xY⟩ := ultra.2.1 Y YU
  obtain ⟨y,_,xy⟩ := fb.2.2 x (ultra.1.1 Y YU x xY)
  have yb := bound x y (ya x xY) xy
  obtain ⟨E,_,yE⟩ := gg.2.2 y yb
  exact (((((hg y E).mp yE).2.1 x).mp (all y E yb yE x (yx x xY))).2 xy)


/-- Failure of unboundedness of a source-valued map gives a strict
bound by exactly the same complement argument on the source carrier. -/
theorem source_not_unboundedMod_bounded {D δ U f : M.Domain}
    (reg : M.IsRegularCardinal J δ) (ultra : Maximal_d (ℳ := M) D U)
    (ff : M.IsSetFunctionFromTo J f D δ) (nu : ¬ UnboundedMod δ U f) :
    ∃ A b, M.mem A U ∧ M.mem b δ ∧ ∀ x y,
      M.mem x A → M.PairMember J x y f → M.mem y b := by
  have hb : ∃ b, M.mem b δ ∧ ¬ (∃ A, M.mem A U ∧ ∀ x, M.mem x A →
      ∃ y, M.PairMember J x y f ∧ M.mem b y) := by
    apply Classical.byContradiction
    intro hn
    apply nu
    exact fun b bδ => Classical.byContradiction (fun h => hn ⟨b,bδ,h⟩)
  obtain ⟨b,bδ,no⟩ := hb
  obtainₛ P,hP := ⟪𝒫(D)⟫
  obtainₛ S,hS := ⟪x ∈ D | ∃ y, rd_entry0_sat_l(x,y,f) ∧ b ∈ y⟫ using J
  obtainₛ A,hA := ⟪x ∈ D | x ∉ S⟫
  rcases maximal_decides_d (ZF.modelsKP z) hP ultra (fun x hx => ((hS x).mp hx).1) hA with SU | AU
  · exact (no ⟨S,SU,fun x hx => ((hS x).mp hx).2⟩).elim
  · obtain ⟨c,cδ,bc⟩ := reg.isLimitOrdinal.2.2 b bδ
    refine ⟨A,c,AU,cδ,fun x y xa xy => ?_⟩
    rcases reg.1.1.compare_eq_l z.1 (ff.output_mem_of_pairMember xy) bδ with eq | yb | by'
    · exact eq.symm ▸ bc
    · exact (reg.1.1.mem cδ).transitive b bc y yb
    · exact (((hA x).mp xa).2 ((hS x).mpr ⟨ff.input_mem_of_pairMember xy,y,xy,by'⟩)).elim

set_predicate SourceNonconstant / sourceNonconstant_m (D U γ) in M :=
  ⟪∃ f, fn0_sat_l(D,γ,f) ∧ ¬ LargeConstant(U,f)⟫

/-- Retaining the original source: μ is the FIRST ordinal admitting a
nonconstant map on the given ultrafilter. The original source is proved
μ-complete, not merely its ordinal pushforward. -/
theorem least_nonconstant_source_range {ω κ D δ U f₀ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
    (ult : Maximal_d (ℳ := M) D U) (compl : OrdComplete z κ U)
    (ff₀ : M.IsSetFunctionFromTo J f₀ D δ) (nc₀ : ¬ LargeConstant U f₀) :
    ∃ μ f, M.MemberSubset κ μ ∧ M.IsRegularCardinal J μ ∧
      OrdComplete z μ U ∧ M.IsSetFunctionFromTo J f D μ ∧ ¬ LargeConstant U f := by
  let K := ZF.modelsKP z
  obtainₛ s,hs := ⟪succₛ(δ)⟫
  have os := KP.successor_isOrdinal K od hs
  obtainₛ B,hB := ⟪γ ∈ s | SourceNonconstant(D,U,γ)⟫ using J
  have haveB : M.mem δ B := (hB δ).mpr ⟨hs.predecessor_mem,f₀,fn0_of_function_l K ff₀,nc₀⟩
  obtain ⟨μ,μB,least⟩ := os.least_eq_l z.1 (fun i iB => ((hB i).mp iB).1) ⟨δ,haveB⟩
  obtain ⟨μs,f,f0,fnc⟩ := (hB μ).mp μB
  have oμ := os.mem μs
  have ff := fn0_function_l K f0
  have sub : M.MemberSubset κ μ := by
    rcases KP.ordinal_trichotomy_l K ok oμ with eq | lt | gt
    · exact eq ▸ (fun _ h => h)
    · exact oμ.transitive κ lt
    · exact (fnc (large_constant_of_ordinal_complete z ult compl gt ff)).elim
  have smaller (γ : M.Domain) (γμ : M.mem γ μ) :
      ∀ g, M.IsSetFunctionFromTo J g D γ → LargeConstant (M := M) U g := by
    intro g gg
    apply Classical.byContradiction
    intro no
    have γB := (hB γ).mpr ⟨os.transitive μ μs γ γμ,g,fn0_of_function_l K gg,no⟩
    rcases least γ γB with eq | lt
    · exact KP.mem_irrefl_d K μ (eq ▸ γμ)
    · exact KP.mem_irrefl_d K μ (oμ.transitive γ γμ μ lt)
  have μcard : M.IsCardinal J μ := by
    refine ⟨oμ,fun γ γμ ⟨h,hh⟩ => ?_⟩
    obtain ⟨l,ll,lr⟩ := ZF.exists_inverseBijectionWithPairs z J hh
    obtain ⟨g,gg,gr⟩ := ZF.exists_compositionFunction z J ff ll.1.1
    obtain ⟨A,AU,i,read⟩ := smaller γ γμ g gg
    obtain ⟨x,xA⟩ := ult.2.1 A AU
    obtain ⟨_,a,xa,ai⟩ := (gr x i).mp (read x xA)
    apply fnc
    refine ⟨A,AU,a,fun y yA => ?_⟩
    obtain ⟨_,b,yb,bi⟩ := (gr y i).mp (read y yA)
    exact (ll.1.2 b a i bi ai) ▸ yb
  have inf : M.IsInfiniteCardinal J ω μ :=
    ⟨μcard,ZF.exists_inclusionInjection z J (oμ.transitive ω (sub ω wκ))⟩
  have compμ := ordinal_complete_of_large_constants z oμ ult (fun γ g hγ hg => smaller γ hγ g hg)
  obtain ⟨W,push,wult⟩ := fi_push_ultra_l J z ff ult
  have free : Nonprincipal μ W := by
    intro A b AW _ one
    obtain ⟨_,L,LU,pre⟩ := (push A).mp AW
    exact fnc ⟨L,LU,b,fun x hx => by
      obtain ⟨y,yA,xy⟩ := (pre x).mp hx
      exact one y yA ▸ xy⟩
  exact ⟨μ,f,sub,complete_nonprincipal_regular z hw inf wult
    (push_ordinal_complete z ff push ult.1 compμ) free,compμ,ff,fnc⟩

/-- Find the least unbounded seed without losing the original domain.
Every smaller actual source function is constant modulo the source
ultrafilter, even when it does not factor through the normalized seed. -/
theorem least_unbounded_full_source_seed {ω κ D δ U f₀ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
    (ult : Maximal_d (ℳ := M) D U) (compl : OrdComplete z κ U)
    (ff₀ : M.IsSetFunctionFromTo J f₀ D δ) (nc₀ : ¬ LargeConstant U f₀)
    (wf : ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z D ξ U) :
    ∃ μ h, M.MemberSubset κ μ ∧ M.IsRegularCardinal J μ ∧ OrdComplete z μ U ∧
      M.IsSetFunctionFromTo J h D μ ∧ UnboundedMod μ U h ∧
      ∀ g, M.IsSetFunctionFromTo J g D μ → BelowMod U g h → LargeConstant U g := by
  obtain ⟨μ,f,sub,reg,comp,ff,nc⟩ := least_nonconstant_source_range z hw wκ ok od ult compl ff₀ nc₀
  have nonunbounded g (fg : M.IsSetFunctionFromTo J g D μ) (no : ¬ UnboundedMod μ U g) :
      LargeConstant U g := by
    obtain ⟨A,b,AU,bμ,bd⟩ := source_not_unboundedMod_bounded z reg ult fg no
    obtain ⟨v,B,_,BU,br⟩ := source_bounded_mod_constant z ult comp fg bμ AU bd
    exact ⟨B,BU,v,br⟩
  obtain ⟨P,hP⟩ := ZF.exists_functionSpace z J D μ
  obtainₛ S,sr := ⟪g ∈ P | UnboundedMod(μ,U,g)⟫
  have fu : UnboundedMod μ U f := Classical.byContradiction (fun no => nc (nonunbounded f ff no))
  have fS := (sr f).mpr ⟨(hP f).mpr ff,fu⟩
  obtain ⟨h,hS,min⟩ := wf μ reg.1.1 S (fun g gS => (hP g).mp ((sr g).mp gS).1) ⟨f,fS⟩
  refine ⟨μ,h,sub,reg,comp,(hP h).mp ((sr h).mp hS).1,((sr h).mp hS).2,fun g fg lt => ?_⟩
  exact nonunbounded g fg (fun un => min g ((sr g).mpr ⟨(hP g).mpr fg,un⟩) lt)

#print axioms source_bounded_mod_constant
#print axioms source_not_unboundedMod_bounded
#print axioms least_nonconstant_source_range
#print axioms least_unbounded_full_source_seed


set_predicate SampleSeedComp / sampleSeedComp_m (A f g d x y) in M :=
  ⟪(x ∈ A ∧ ∃ w, rd_entry0_sat_l(x,w,f) ∧ rd_entry0_sat_l(w,y,g)) ∨ (x ∉ A ∧ y = d)⟫
/-- Normalization retains the exact map h from the original source.
The stronger source-regressive constancy property is already proved
before pushing forward. -/
theorem normal_measure_from_full_source_seed {D δ U f : M.Domain}
    (reg : M.IsRegularCardinal J δ) (ultra : Maximal_d (ℳ := M) D U)
    (ff : M.IsSetFunctionFromTo J f D δ)
    (unbd : UnboundedMod δ U f)
    (min : ∀ g, M.IsSetFunctionFromTo J g D δ → BelowMod U g f → LargeConstant U g) :
    ∃ V, Fi_push_d J δ f U V ∧ Maximal_d (ℳ := M) δ V ∧ OrdNormal z δ V ∧
      (∀ C, Oc_club_d δ C → M.mem C V) := by
  obtain ⟨V,push,vu⟩ := fi_push_ultra_l J z ff ultra
  have uniform : ∀ X b, M.mem X V → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a := by
    intro X b XV bδ
    obtain ⟨_,A,AU,ar⟩ := (push X).mp XV
    obtain ⟨B,BU,br⟩ := unbd b bδ
    obtain ⟨Y,YU,ya,yb⟩ := ultra.1.2.2.2 A B AU BU
    obtain ⟨x,hx⟩ := ultra.2.1 Y YU
    obtain ⟨a,ax,xa⟩ := (ar x).mp (ya x hx)
    obtain ⟨c,xc,bc⟩ := br x (yb x hx)
    exact ⟨a,ax,(ff.1.2 x a c xa xc).symm ▸ bc⟩
  have norm : OrdNormal z δ V := by
    intro S g SV gg regressive
    obtain ⟨_,A,AU,ar⟩ := (push S).mp SV
    have subA : M.MemberSubset A D := ultra.1.1 A AU
    obtain ⟨d₀,d₀δ⟩ := reg.isLimitOrdinal.2.1
    obtainₛ h,hh,hr := ⟪x ∈ D ↦ y ∈ δ | SampleSeedComp(A,f,g,d₀,x,y)⟫ using J
    · intro x xd
      rcases Classical.em (M.mem x A) with xa | nx
      · obtain ⟨w,ws,xw⟩ := (ar x).mp xa
        obtain ⟨y,_,wy⟩ := gg.2.2 w ws
        exact ⟨y,.inl ⟨xa,w,xw,wy⟩⟩
      · exact ⟨d₀,.inr ⟨nx,fun _ => Iff.rfl⟩⟩
    · intro x _ y v hy hv
      rcases hy with ⟨xa,w,xw,wy⟩ | ⟨nx,eq⟩
      · rcases hv with ⟨_,t,xt,tv⟩ | ⟨nx,_⟩
        · obtain rfl := ff.1.2 x w t xw xt
          exact gg.1.2 w y v wy tv
        · exact (nx xa).elim
      · rcases hv with ⟨xa,_,_,_⟩ | ⟨_,eq'⟩
        · exact (nx xa).elim
        · exact (z.1.eq_of_same_members y d₀ eq).trans (z.1.eq_of_same_members v d₀ eq').symm
    · intro x y xd hy
      rcases hy with ⟨_,_,_,wy⟩ | ⟨_,eq⟩
      · exact gg.output_mem_of_pairMember wy
      · exact (z.1.eq_of_same_members y d₀ eq).symm ▸ d₀δ
    have lt : BelowMod U h f := by
      refine ⟨A,AU,fun x xa => ?_⟩
      obtain ⟨w,ws,xw⟩ := (ar x).mp xa
      obtain ⟨y,_,wy⟩ := gg.2.2 w ws
      exact ⟨y,w,(hr x y).mpr ⟨subA x xa,.inl ⟨xa,w,xw,wy⟩⟩,xw,regressive w y ws wy⟩
    obtain ⟨K,KU,k,kread⟩ := min h hh lt
    obtain ⟨x,xK⟩ := ultra.2.1 K KU
    have kδ := hh.output_mem_of_pairMember (kread x xK)
    obtainₛ E,hE := ⟪w ∈ S | rd_entry0_sat_l(w,k,g)⟫ using J
    obtain ⟨L,lpre⟩ := fe_pull_exists_l J z ff E
    have LU : M.mem L U := by
      obtain ⟨Y,YU,ya,yk⟩ := ultra.1.2.2.2 A K AU KU
      refine ultra.1.2.2.1 Y L YU (fun x hx => ?_)
        (fun x hx => ((lpre x).mp hx).elim fun _ hw => ff.input_mem_of_pairMember hw.2)
      obtain ⟨w,ws,xw⟩ := (ar x).mp (ya x hx)
      obtain ⟨v,_,wv⟩ := gg.2.2 w ws
      have xv := (hr x v).mpr ⟨subA x (ya x hx),.inl ⟨ya x hx,w,xw,wv⟩⟩
      have eq := hh.1.2 x k v (kread x (yk x hx)) xv
      exact (lpre x).mpr ⟨w,(hE w).mpr ⟨ws,eq.symm ▸ wv⟩,xw⟩
    exact ⟨k,E,kδ,(push E).mpr ⟨fun x hx => vu.1.1 S SV x ((hE x).mp hx).1,L,LU,lpre⟩,
      fun x hx => (hE x).mp hx⟩
  exact ⟨V,push,vu,norm,normal_uniform_ultra_contains_clubs z reg vu norm uniform⟩

#print axioms normal_measure_from_full_source_seed


private set_predicate ActualSampleMinimum / actualSampleMinimum_m (x y) in M :=
  ⟪y ∈ x ∧ ∀ t ∈ y, t ∉ x⟫

/-- The minimum map on actual countable samples is unbounded modulo any
proper filter extending the original ω-club sample filter. -/
theorem sample_min_unbounded_source
    {ω δ X S F G : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal J δ) (p : Presentation J ω δ X S F)
    (ultra : Maximal_d (ℳ := M) X G) (gen : M.MemberSubset F G) :
    ∃ f, M.IsSetFunctionFromTo J f X δ ∧ UnboundedMod δ G f ∧ ¬ LargeConstant G f := by
  let K := ZF.modelsKP z
  have od := reg.1.1
  have lim := reg.isLimitOrdinal
  have mins (x : M.Domain) (xX : M.mem x X) : ∃ y, ActualSampleMinimum x y := by
    obtain ⟨sub,eq⟩ := (p.space x).mp xX
    obtain ⟨e,_,ew⟩ := hw.1.1
    obtain ⟨g,gg⟩ := eq.symm z J
    obtain ⟨a,ax,_⟩ := gg.1.1.2.2 e ew
    obtain ⟨y,yx,min⟩ := od.least_eq_l z.1 sub ⟨a,ax⟩
    refine ⟨y,yx,fun t ty tx => ?_⟩
    rcases min t tx with eq | yt
    · exact KP.mem_irrefl_d K y (eq ▸ ty)
    · exact KP.mem_irrefl_d K y ((od.mem (sub y yx)).transitive t ty y yt)
  obtainₛ f,ff,hf := ⟪x ∈ X ↦ y ∈ δ | ActualSampleMinimum(x,y)⟫ using J
  case unique =>
    intro x hx y v hy hv
    have xd := ((p.space x).mp hx).1
    rcases od.compare_eq_l z.1 (xd y hy.1) (xd v hv.1) with eq | yv | vy
    · exact eq
    · exact (hv.2 y yv hy.1).elim
    · exact (hy.2 v vy hv.1).elim
  case bound =>
    intro x y hx hy
    exact ((p.space x).mp hx).1 y hy.1
  have unbd : UnboundedMod δ G f := by
    intro b bd
    obtainₛ C,hC := ⟪y ∈ δ | b ∈ y⟫
    have clubC : OmegaClub J ω δ C := by
      refine ⟨fun y hy => ((hC y).mp hy).1,?_,?_⟩
      · intro y yd
        rcases od.compare_eq_l z.1 yd bd with eq | yb | by'
        · obtain ⟨t,td,bt⟩ := lim.2.2 b bd
          exact ⟨t,(hC t).mpr ⟨td,bt⟩,eq.symm ▸ bt⟩
        · obtain ⟨t,td,bt⟩ := lim.2.2 b bd
          exact ⟨t,(hC t).mpr ⟨td,bt⟩,(od.mem td).transitive b bt y yb⟩
        · obtain ⟨t,td,yt⟩ := lim.2.2 y yd
          exact ⟨t,(hC t).mpr ⟨td,(od.mem td).transitive y yt b by'⟩,yt⟩
      · intro t td cof acc
        obtain ⟨g,hg⟩ := cof
        obtain ⟨q,qt⟩ := hg.isLimitOrdinal.2.1
        obtain ⟨y,yt,_,yC⟩ := acc q qt
        exact (hC t).mpr ⟨td,(od.mem td).transitive y yt b ((hC y).mp yC).2⟩
    obtainₛ L,hL := ⟪x ∈ X | x ⊆ C⟫
    refine ⟨L,gen L (p.contains L ((p.base L).mpr ⟨C,clubC,hL⟩)),fun x xl => ?_⟩
    obtain ⟨a,_,xa⟩ := ff.2.2 x ((hL x).mp xl).1
    exact ⟨a,xa,((hC a).mp (((hL x).mp xl).2 a ((hf x a).mp xa).2.1)).2⟩
  refine ⟨f,ff,unbd,?_⟩
  rintro ⟨B,BG,k,br⟩
  obtain ⟨x,xb⟩ := ultra.2.1 B BG
  obtain ⟨L,LG,lr⟩ := unbd k (ff.output_mem_of_pairMember (br x xb))
  obtain ⟨T,TG,tb,tl⟩ := ultra.1.2.2.2 B L BG LG
  obtain ⟨y,yt⟩ := ultra.2.1 T TG
  obtain ⟨v,yv,kv⟩ := lr y (tl y yt)
  exact KP.mem_irrefl_d K k (((ff.1.2 y k v (br y (tb y yt)) yv).symm ▸ kv))

/-- A high sample atom can be normalized *directly at the sample source*.
Unlike minimum-push normalization, this provides the stronger constancy
for all actual functions of the full samples lying below the seed. -/
theorem sample_normal_seed_of_rankBerkeley
    {ω lam b : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ δ X S F A G μ h U, M.mem b μ ∧ M.mem lam μ ∧ M.IsRegularCardinal J δ ∧
      Presentation J ω δ X S F ∧ M.mem A G ∧ Maximal_d (ℳ := M) X G ∧
      (∀ B, M.mem B G ↔ M.MemberSubset B X ∧
        ∃ V, M.mem V F ∧ ∀ x, M.mem x V → M.mem x A → M.mem x B) ∧
      M.IsRegularCardinal J μ ∧ OrdComplete z μ G ∧ M.IsSetFunctionFromTo J h X μ ∧
      UnboundedMod μ G h ∧
      (∀ g, M.IsSetFunctionFromTo J g X μ → BelowMod G g h → LargeConstant G g) ∧
      Fi_push_d J μ h G U ∧ Maximal_d (ℳ := M) μ U ∧ OrdNormal z μ U ∧
      (∀ C, Oc_club_d μ C → M.mem C U) := by
  obtainₛ P,pP := ⟪{ω,lam}⟫
  obtain ⟨c,oc,bc,up⟩ := ordinal_member_bound z ob P
  have wc := up ω ((pP ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  have lc := up lam ((pP lam).mpr (.inr rfl)) rb.1
  obtain ⟨θ,cθ,oθ,asc⟩ := asc_unbounded_of_ordinary z hw rb oc
  have wθ := oθ.transitive c cθ ω wc
  have lθ := oθ.transitive c cθ lam lc
  have bθ := oθ.transitive c cθ b bc
  obtain ⟨Vθ,rθ⟩ := ZF.v_exists_l J z oθ
  obtainₛ Pθ,pθ := ⟪𝒫(Vθ)⟫
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber z J Pθ
  obtain ⟨d,od,atomic⟩ := eventual_answer_of_rankBerkeley z hw rb
  obtainₛ Q,hQ := ⟪{κ,d}⟫
  obtain ⟨e,oe,θe,upper⟩ := ordinal_member_bound z oθ Q
  have κe := upper κ ((hQ κ).mpr (.inl rfl)) hκ.1
  have de := upper d ((hQ d).mpr (.inr rfl)) od
  obtain ⟨δ,eδ,reg⟩ := unbounded_regulars_of_rankBerkeley z hw rb e oe
  have oδ := reg.1.1
  have κδ := oδ.transitive e eδ κ κe
  have θδ := oδ.transitive e eδ θ θe
  have dδ := oδ.transitive e eδ d de
  obtain ⟨wδ,X,S,F,p,proper,atom⟩ := atomic δ dδ reg
  obtain ⟨A,aX,_,G,ultra,generated⟩ := atom X (fun _ h => h) (fun B BF =>
    (proper B BF).imp fun x xB => ⟨xB,p.filter.1 B BF x xB⟩)
  have aG := (generated A).mpr ⟨aX,X,p.filter.2.1,fun _ _ h => h⟩
  have gen : M.MemberSubset F G := fun B BF => (generated B).mpr
    ⟨p.filter.1 B BF,B,BF,fun _ h _ => h⟩
  have comp := atom_extension_complete z p.filter
    (sampleFilter_etaComplete_of_asc z hw wδ oθ asc reg (oδ.transitive θ θδ) p) generated
  have wf ξ (oξ : M.IsOrdinal ξ) := sample_atom_full_wellfounded_of_asc z hw wθ asc rθ pθ hκ κδ
    wδ reg p ultra aG generated oξ
  obtain ⟨f,ff,_,nc⟩ := sample_min_unbounded_source z hw reg p ultra gen
  obtain ⟨μ,h,sub,rμ,compμ,hf,unbd,strong⟩ := least_unbounded_full_source_seed z hw wθ oθ oδ
    ultra comp ff nc wf
  obtain ⟨U,push,uult,norm,clubs⟩ := normal_measure_from_full_source_seed z rμ ultra hf unbd strong
  exact ⟨δ,X,S,F,A,G,μ,h,U,sub b bθ,sub lam lθ,reg,p,aG,ultra,generated,
    rμ,compμ,hf,unbd,strong,push,uult,norm,clubs⟩

#print axioms sample_min_unbounded_source
#print axioms sample_normal_seed_of_rankBerkeley


/-- Every proper extension of the sample basis is fixed as a full set by
a rank self-map fixing δ. The common fixed-sample event is independent
of the extension; atomhood and representative selection are unnecessary. -/
theorem smap_fixes_sample_ultrafilter
    {ω δ ρ V c R j X S F G : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (fixδ : Rd_entry_d δ δ j) (p : Presentation J ω δ X S F)
    (fil : IsFilter_d (ℳ := M) X G) (proper : Proper_d G)
    (ext : M.MemberSubset F G) :
    Rd_entry_d X X j ∧ Rd_entry_d G G j ∧
      ∃ B, M.mem B G ∧ ∀ x, M.mem x B → Rd_entry_d x x j := by
  obtain ⟨ex,eF⟩ := smap_fixed_presentation z hw wd reg rk lim src map fixδ p
  obtain ⟨B,BF,fixed,_⟩ := smap_fixed_samples z hw wd reg rk lim src map fixδ p
  obtainₛ P,pow := ⟪𝒫(X)⟫
  have ep := smap_fixed_power z hw rk lim src map ex pow
  have gv := v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember ep)
    (fun A AG => (pow A).mpr (fil.1 A AG))
  have gExt := extendsStratum_of_proper_filter pow fil proper ext fil.2.1
  have eg := smap_fixes_stratum_filter z hw rk src map ex ex ep eF pow gExt gv BF
    (fun x _ xB => fixed x xB)
  exact ⟨ex,eg,B,ext B BF,fixed⟩

section FunctionPool
private set_predicate ActualFunctionPool / actualFunctionPool_m (D μ P g) in M :=
  ⟪g ∈ P ↔ fn0_sat_l(D,μ,g)⟫
private theorem actualFunctionPool_delta {n : Nat} (D μ P g : Term n) :
    Formula.IsDelta0 (actualFunctionPool_m D μ P g) :=
  .iff (.mem ..) (fn0_delta_l ..)
private noncomputable def fullFunctionPool_m {n : Nat} (D μ P : Term n) : Formula 1 n :=
  .forallE (actualFunctionPool_m D.weaken μ.weaken P.weaken .newest)
private theorem fullFunctionPool_iff
    {α V : M.Domain} (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V})
    {n : Nat} (ρ : Env (rt_model_l V ne) n) (D μ P : Term n) :
    Formula.satisfies ρ (fullFunctionPool_m D μ P) ↔
      ∀ g, M.mem g (P.eval ρ).val ↔ Fn0_d (D.eval ρ).val (μ.eval ρ).val g := by
  let K := ZF.modelsKP z
  have tv := v_transitive_l J rk
  have read (g : (rt_model_l V ne).Domain) :
      Formula.satisfies (ρ.push g) (actualFunctionPool_m D.weaken μ.weaken P.weaken .newest) ↔
      ActualFunctionPool (P := (P.eval ρ).val) (D.eval ρ).val (μ.eval ρ).val g.val := by
    have t := rt_model_delta_l tv ne (actualFunctionPool_delta D.weaken μ.weaken P.weaken .newest) (ρ.push g)
    rw [actualFunctionPool_sat_l (M := M) (hE := z.1)] at t
    have terms (A : Term n) :
        A.weaken.eval (image_env_l Subtype.val (ρ.push g)) = (A.eval ρ).val := by
      cases A <;> rfl
    rw [terms,terms,terms] at t
    exact t
  simp only [fullFunctionPool_m,Formula.satisfies_forall_iff,read]
  constructor
  · intro h g
    constructor
    · intro gp
      exact (h ⟨g,tv _ (P.eval ρ).property g gp⟩).mp gp
    · intro fn
      obtain ⟨F,FV,fr⟩ := v_fspace_exists_l J K rk lim (D.eval ρ).property (μ.eval ρ).property
      exact (h ⟨g,tv F FV g ((fr g).mpr fn)⟩).mpr fn
  · intro h g
    exact h g.val
end FunctionPool

/-- The entire internal function space is fixed, including functions
not individually in the range of the elementary map. -/
theorem smap_fixed_function_pool
    {ω ρ V c R j D μ : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d D D j) (eμ : Rd_entry_d μ μ j) :
    ∃ P, Rd_entry_d P P j ∧ ∀ g, M.mem g P ↔ M.IsSetFunctionFromTo J g D μ := by
  let K := ZF.modelsKP z
  let dv := map.1.1.input_mem_of_pairMember ed
  let mv := map.1.1.input_mem_of_pairMember eμ
  obtain ⟨P,PV,pool⟩ := v_fspace_exists_l J K rk lim dv mv
  obtain ⟨P',P'V,eP⟩ := map.1.1.2.2 P PV
  let ne : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨D,dv⟩⟩
  let env : Env (rt_model_l V ne) 3 := triple (rt_model_l V ne) ⟨D,dv⟩ ⟨μ,mv⟩ ⟨P,PV⟩
  let env' : Env (rt_model_l V ne) 3 := triple (rt_model_l V ne) ⟨D,dv⟩ ⟨μ,mv⟩ ⟨P',P'V⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩ ne ne
    (fullFunctionPool_m (.bound 0) (.bound 1) (.bound 2)) (by decide) env env'
    (Fin.cases ed (Fin.cases eμ (Fin.cases eP (fun i => Fin.elim0 i))))
  have p' := (fullFunctionPool_iff z rk lim ne env' (.bound 0) (.bound 1) (.bound 2)).mp
    (transfer.mp ((fullFunctionPool_iff z rk lim ne env (.bound 0) (.bound 1) (.bound 2)).mpr pool))
  have eq := z.1.eq_of_same_members P' P (fun g => (p' g).trans (pool g).symm)
  exact ⟨P,eq ▸ eP,fun g => (pool g).trans ⟨fn0_function_l K,fn0_of_function_l K⟩⟩

#print axioms smap_fixes_sample_ultrafilter
#print axioms smap_fixed_function_pool


set_predicate SourceBoundedUnbounded / sourceBoundedUnbounded_m (μ G h) in M :=
  ⟪∀ b ∈ μ, ∃ A ∈ G, ∀ x ∈ A, ∃ v ∈ μ, rd_entry0_sat_l(x,v,h) ∧ b ∈ v⟫
set_predicate SourceBoundedBelow / sourceBoundedBelow_m (μ G g h) in M :=
  ⟪∃ A ∈ G, ∀ x ∈ A, ∃ v ∈ μ, ∃ w ∈ μ,
    rd_entry0_sat_l(x,v,g) ∧ rd_entry0_sat_l(x,w,h) ∧ v ∈ w⟫
set_predicate SourceBoundedConst / sourceBoundedConst_m (μ G g) in M :=
  ⟪∃ A ∈ G, ∃ v ∈ μ, ∀ x ∈ A, rd_entry0_sat_l(x,v,g)⟫
set_predicate StrongSourceSeedCode / strongSourceSeedCode_m (μ G P h) in M :=
  ⟪SourceBoundedUnbounded(μ,G,h) ∧
    ∀ g ∈ P, SourceBoundedBelow(μ,G,g,h) → SourceBoundedConst(μ,G,g)⟫
theorem strongSourceSeedCode_delta {n : Nat} (μ G P h : Term n) :
    Formula.IsDelta0 (strongSourceSeedCode_m μ G P h) :=
  .conj (.forallMem _ (.existsMem _ (.forallMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.mem ..))))))
    (.forallMem _ (.imp (.existsMem _ (.forallMem _ (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))))
      (.existsMem _ (.existsMem _ (.forallMem _ (rd_entry0_delta_l ..))))))

theorem strongSourceSeedCode_iff {μ G P h D : M.Domain}
    (ff : M.IsSetFunctionFromTo J h D μ)
    (pool : ∀ g, M.mem g P ↔ M.IsSetFunctionFromTo J g D μ)
    (proper : Proper_d G) :
    StrongSourceSeedCode μ G P h ↔ UnboundedMod μ G h ∧
      ∀ g, M.IsSetFunctionFromTo J g D μ → BelowMod G g h → LargeConstant G g := by
  constructor
  · rintro ⟨un,strong⟩
    refine ⟨fun b bμ => ?_,fun g gf lt => ?_⟩
    · obtain ⟨A,AG,ar⟩ := un b bμ
      exact ⟨A,AG,fun x xa => (ar x xa).imp fun v q => q.2⟩
    · obtain ⟨A,AG,ar⟩ := lt
      obtain ⟨B,BG,v,_,br⟩ := strong g ((pool g).mpr gf)
        ⟨A,AG,fun x xa => by
          obtain ⟨v,w,xv,xw,vw⟩ := ar x xa
          exact ⟨v,gf.output_mem_of_pairMember xv,w,ff.output_mem_of_pairMember xw,xv,xw,vw⟩⟩
      exact ⟨B,BG,v,br⟩
  · rintro ⟨un,strong⟩
    refine ⟨fun b bμ => ?_,fun g gp lt => ?_⟩
    · obtain ⟨A,AG,ar⟩ := un b bμ
      exact ⟨A,AG,fun x xa => (ar x xa).imp fun v q => ⟨ff.output_mem_of_pairMember q.1,q⟩⟩
    · have gf := (pool g).mp gp
      obtain ⟨A,AG,ar⟩ := lt
      obtain ⟨B,BG,v,br⟩ := strong g gf
        ⟨A,AG,fun x xa => by
          obtain ⟨v,_,w,_,xv,xw,vw⟩ := ar x xa
          exact ⟨v,w,xv,xw,vw⟩⟩
      obtain ⟨x,xb⟩ := proper B BG
      exact ⟨B,BG,v,gf.output_mem_of_pairMember (br x xb),br⟩

theorem unbounded_not_large_constant {μ D G h : M.Domain}
    (ult : Maximal_d (ℳ := M) D G) (ff : M.IsSetFunctionFromTo J h D μ)
    (un : UnboundedMod μ G h) (nc : LargeConstant G h) : False := by
  obtain ⟨A,AG,v,ar⟩ := nc
  obtain ⟨x,xa⟩ := ult.2.1 A AG
  obtain ⟨B,BG,br⟩ := un v (ff.output_mem_of_pairMember (ar x xa))
  obtain ⟨C,CG,ca,cb⟩ := ult.1.2.2.2 A B AG BG
  obtain ⟨y,yc⟩ := ult.2.1 C CG
  obtain ⟨w,yw,vw⟩ := br y (cb y yc)
  exact KP.mem_irrefl_d (ZF.modelsKP z) v ((ff.1.2 y w v yw (ar y (ca y yc))) ▸ vw)

/-- A high sample normalization whose cardinal μ is fixed is invariant
modulo its original sample ultrafilter, and on a genuine large set of
actual samples the output h(x) is fixed as an ordinal by this very map.
Neither the graph h nor any particular cofinal witness is assumed fixed. -/
theorem sample_seed_values_fixed
    {ω δ μ ρ V c R j X S F G h : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (fixδ : Rd_entry_d δ δ j) (fixμ : Rd_entry_d μ μ j)
    (oμ : M.IsOrdinal μ) (p : Presentation J ω δ X S F)
    (ult : Maximal_d (ℳ := M) X G) (ext : M.MemberSubset F G)
    (hf : M.IsSetFunctionFromTo J h X μ) (un : UnboundedMod μ G h)
    (strong : ∀ g, M.IsSetFunctionFromTo J g X μ → BelowMod G g h → LargeConstant G g) :
    ∃ h' B, Rd_entry_d h h' j ∧ M.mem B G ∧
      (∀ x, M.mem x B → Rd_entry_d x x j) ∧
      (∀ x v, M.mem x B → M.PairMember J x v h →
        M.PairMember J x v h' ∧ Rd_entry_d v v j) := by
  let K := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  obtain ⟨ex,eG,A,AG,fixed⟩ := smap_fixes_sample_ultrafilter z hw wd reg rk lim src map fixδ p ult.1 ult.2.1 ext
  obtain ⟨P,eP,pool⟩ := smap_fixed_function_pool z hw rk lim src map ex fixμ
  have hv := tr P (map.1.1.input_mem_of_pairMember eP) h ((pool h).mpr hf)
  obtain ⟨h',_,eh⟩ := map.1.1.2.2 h hv
  have hf' := fn0_function_l K ((map.function_l z hw tr tr src src ex fixμ eh).mp (fn0_of_function_l K hf))
  have move := bd (strongSourceSeedCode_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (strongSourceSeedCode_delta ..) (by decide)
    (quadruple M μ G P h) (quadruple M μ G P h')
    (Fin.cases fixμ (Fin.cases eG (Fin.cases eP (Fin.cases eh (fun i => Fin.elim0 i)))))
  rw [strongSourceSeedCode_sat_l (hE := z.1),strongSourceSeedCode_sat_l (hE := z.1)] at move
  obtain ⟨un',strong'⟩ := (strongSourceSeedCode_iff z hf' pool ult.2.1).mp
    (move.mp ((strongSourceSeedCode_iff z hf pool ult.2.1).mpr ⟨un,strong⟩))
  obtainₛ E,er := ⟪x ∈ X | ∃ v ∈ μ, rd_entry0_sat_l(x,v,h) ∧ rd_entry0_sat_l(x,v,h')⟫ using J
  have ev : M.mem E G := by
    apply Classical.byContradiction
    intro no
    obtainₛ P₀,p₀ := ⟪𝒫(X)⟫
    obtainₛ C,cr := ⟪x ∈ X | x ∉ E⟫
    have CG := (maximal_decides_d K p₀ ult (fun x xe => ((er x).mp xe).1) cr).resolve_left no
    obtain ⟨B,BG,ba,bc⟩ := ult.1.2.2.2 A C AG CG
    have lt : BelowMod G h h' := by
      refine ⟨B,BG,fun x xb => ?_⟩
      obtain ⟨v,vμ,xv⟩ := hf.2.2 x (ult.1.1 B BG x xb)
      obtain ⟨w,wμ,vw⟩ := map.1.1.2.2 v (tr μ (map.1.1.input_mem_of_pairMember fixμ) v vμ)
      have xw := (map.entry_l z hw tr tr src src (fixed x (ba x xb)) vw eh).mp xv
      have le := map.ordinal_le_l z hw tr tr src src vw (oμ.mem vμ)
      have neq : v ≠ w := fun eq => ((cr x).mp (bc x xb)).2
        ((er x).mpr ⟨ult.1.1 B BG x xb,v,vμ,xv,eq.symm ▸ xw⟩)
      have vw' : M.mem v w := by
        rcases oμ.compare_eq_l z.1 vμ (hf'.output_mem_of_pairMember xw) with e | lt | gt
        · exact (neq e).elim
        · exact lt
        · exact (KP.mem_irrefl_d K w (le w gt)).elim
      exact ⟨v,w,xv,xw,vw'⟩
    exact unbounded_not_large_constant z ult hf un (strong' h hf lt)
  obtain ⟨B,BG,ba,be⟩ := ult.1.2.2.2 A E AG ev
  refine ⟨h',B,eh,BG,fun x xb => fixed x (ba x xb),fun x v xb xv => ?_⟩
  obtain ⟨_,u,_,xu,xu'⟩ := (er x).mp (be x xb)
  obtain rfl := hf.1.2 x v u xv xu
  obtain ⟨w,_,vw⟩ := map.1.1.2.2 v
    (tr μ (map.1.1.input_mem_of_pairMember fixμ) v (hf.output_mem_of_pairMember xv))
  have xw := (map.entry_l z hw tr tr src src (fixed x (ba x xb)) vw eh).mp xv
  exact ⟨xu',(hf'.1.2 x w v xw xu') ▸ vw⟩

#print axioms strongSourceSeedCode_iff
#print axioms sample_seed_values_fixed


/-- Full-source form of the cofinal-witness obstruction. The table can
depend on the *whole original sample*, not just the value h(x). Thus
normalization has not silently thrown away this potential information. -/
theorem no_source_uniform_cofinal_table
    {μ X G h γ S D T : M.Domain}
    (reg : M.IsRegularCardinal J μ) (short : M.mem γ μ)
    (ult : Maximal_d (ℳ := M) X G)
    (complete : OrdComplete z μ G) (hf : M.IsSetFunctionFromTo J h X μ)
    (unbd : UnboundedMod μ G h)
    (strong : ∀ g, M.IsSetFunctionFromTo J g X μ → BelowMod G g h → LargeConstant G g)
    (large : M.mem S G) (prod : M.IsCartesianProduct J D S γ)
    (table : M.IsSetFunctionFromTo J T D μ)
    (below : ∀ x i y v, M.mem x S → M.mem i γ → ProductValue J x i y T →
      M.PairMember J x v h → M.mem y v)
    (cofinal : ∀ x v b, M.mem x S → M.PairMember J x v h → M.mem b v →
      ∃ i y, M.mem i γ ∧ M.mem b y ∧ ProductValue J x i y T) : False := by
  let K := ZF.modelsKP z
  have sub : M.MemberSubset S X := ult.1.1 S large
  have row {i : M.Domain} (hi : M.mem i γ) :
      ∃ b, M.mem b μ ∧ LargeTableFiber J S i b T G := by
    have iμ := reg.1.1.transitive γ short i hi
    obtainₛ f,ff,fr := ⟪x ∈ X ↦ y ∈ μ |
      (x ∈ S ∧ ProductValue(x,i,y,T)) ∨ (x ∉ S ∧ y = i)⟫ using J
    · intro x _
      by_cases xs : M.mem x S
      · obtain ⟨y,_,h⟩ := productValue_of_pair z prod table xs hi
        exact ⟨y,.inl ⟨xs,h⟩⟩
      · exact ⟨i,.inr ⟨xs,rfl⟩⟩
    · intro x _ y v yy vv
      rcases yy with ⟨xs,y⟩ | ⟨nx,eq⟩ <;> rcases vv with ⟨xs',vv⟩ | ⟨nx',eq'⟩
      · exact productValue_unique z table y vv
      · exact (nx' xs).elim
      · exact (nx xs').elim
      · exact eq.trans eq'.symm
    · intro x y _ q
      rcases q with ⟨_,p,_,edge⟩ | ⟨_,eq⟩
      · exact table.output_mem_of_pairMember edge
      · exact eq.symm ▸ iμ
    have lt : BelowMod G f h := by
      refine ⟨S,large,fun x xs => ?_⟩
      obtain ⟨v,_,xv⟩ := hf.2.2 x (sub x xs)
      obtain ⟨y,_,yt⟩ := productValue_of_pair z prod table xs hi
      exact ⟨y,v,(fr x y).mpr ⟨sub x xs,.inl ⟨xs,yt⟩⟩,xv,below x i y v xs hi yt xv⟩
    obtain ⟨A,AG,b,ar⟩ := strong f ff lt
    obtain ⟨x,xA⟩ := ult.2.1 A AG
    have bμ := ff.output_mem_of_pairMember (ar x xA)
    obtainₛ B,br := ⟪x ∈ S | ProductValue(x,i,b,T)⟫ using J
    obtain ⟨Y,YG,ya,ys⟩ := ult.1.2.2.2 A S AG large
    have BG := ult.1.2.2.1 Y B YG (fun x xy => by
      rcases ((fr x b).mp (ar x (ya x xy))).2 with good | bad
      · exact (br x).mpr good
      · exact (bad.1 (ys x xy)).elim) (fun x xb => sub x ((br x).mp xb).1)
    exact ⟨b,bμ,B,BG,br⟩
  have unique {i b c : M.Domain} (h : LargeTableFiber J S i b T G)
      (h' : LargeTableFiber J S i c T G) : b = c := by
    obtain ⟨A,AU,ar⟩ := h
    obtain ⟨B,BU,br⟩ := h'
    obtain ⟨Z,ZU,za,zb⟩ := ult.1.2.2.2 A B AU BU
    obtain ⟨x,xz⟩ := ult.2.1 Z ZU
    exact productValue_unique z table ((ar x).mp (za x xz)).2 ((br x).mp (zb x xz)).2
  obtainₛ f,ff,fr := ⟪i ∈ γ ↦ b ∈ μ | LargeTableFiber(S,i,b,T,G)⟫ using J
  · intro i b hi h
    obtain ⟨c,cμ,hc⟩ := row hi
    exact (unique h hc).symm ▸ cμ
  obtain ⟨b,bμ,fb⟩ := ZF.ord_range_bound_l J z reg short
    (ZF.exists_inclusionInjection z J (fun _ h => h)) ff
  obtainₛ g,gg,gr := ⟪i ∈ γ ↦ A ∈ G |
    ∃ v, rd_entry0_sat_l(i,v,f) ∧ TableFiber(S,i,v,T,A) ∧ A ∈ G⟫ using J
  · intro i hi
    obtain ⟨v,_,iv⟩ := ff.2.2 i hi
    obtain ⟨A,AG,ar⟩ := ((fr i v).mp iv).2
    exact ⟨A,v,iv,ar,AG⟩
  · intro i _ A B a b
    obtain ⟨v,iv,ar,_⟩ := a
    obtain ⟨w,iw,br,_⟩ := b
    obtain rfl := ff.1.2 i v w iv iw
    exact z.1.eq_of_same_members A B (fun x => (ar x).trans (br x).symm)
  · intro i A _ h
    obtain ⟨_,_,_,AG⟩ := h
    exact AG
  obtain ⟨Y,YG,all⟩ := complete γ g short gg
  obtain ⟨B,BG,br⟩ := unbd b bμ
  obtain ⟨Z,ZG,zy,zB⟩ := ult.1.2.2.2 Y B YG BG
  obtain ⟨Q,QG,qz,qs⟩ := ult.1.2.2.2 Z S ZG large
  obtain ⟨x,xq⟩ := ult.2.1 Q QG
  obtain ⟨v,xv,bv⟩ := br x (zB x (qz x xq))
  obtain ⟨i,y,hi,by',xy⟩ := cofinal x v b (qs x xq) xv bv
  obtain ⟨A,_,iA⟩ := gg.2.2 i hi
  obtain ⟨w,iw,ar,_⟩ := ((gr i A).mp iA).2
  have xw := ((ar x).mp (all i A hi iA x (zy x (qz x xq)))).2
  have eq := productValue_unique z table xy xw
  have wb := fb.output_mem_of_pairMember iw
  exact KP.mem_irrefl_d K b ((reg.1.1.mem bμ).transitive w wb b (eq ▸ by'))

#print axioms no_source_uniform_cofinal_table


/-- An elementary rank map transports the full internal function space,
even when the ordinal range moves. The source and target both contain
every relevant actual function. -/
theorem smap_image_function_pool
    {ω ρ V c R j D μ μ' : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d D D j) (eμ : Rd_entry_d μ μ' j) :
    ∃ P P', Rd_entry_d P P' j ∧
      (∀ g, M.mem g P ↔ M.IsSetFunctionFromTo J g D μ) ∧
      (∀ g, M.mem g P' ↔ M.IsSetFunctionFromTo J g D μ') := by
  let K := ZF.modelsKP z
  let dv := map.1.1.input_mem_of_pairMember ed
  let mv := map.1.1.input_mem_of_pairMember eμ
  let mv' := map.1.1.output_mem_of_pairMember eμ
  obtain ⟨P,PV,pool⟩ := v_fspace_exists_l J K rk lim dv mv
  obtain ⟨P',P'V,eP⟩ := map.1.1.2.2 P PV
  let ne : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨D,dv⟩⟩
  let env : Env (rt_model_l V ne) 3 := triple (rt_model_l V ne) ⟨D,dv⟩ ⟨μ,mv⟩ ⟨P,PV⟩
  let env' : Env (rt_model_l V ne) 3 := triple (rt_model_l V ne) ⟨D,dv⟩ ⟨μ',mv'⟩ ⟨P',P'V⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩ ne ne
    (fullFunctionPool_m (.bound 0) (.bound 1) (.bound 2)) (by decide) env env'
    (Fin.cases ed (Fin.cases eμ (Fin.cases eP (fun i => Fin.elim0 i))))
  have pp := (fullFunctionPool_iff z rk lim ne env' (.bound 0) (.bound 1) (.bound 2)).mp
    (transfer.mp ((fullFunctionPool_iff z rk lim ne env (.bound 0) (.bound 1) (.bound 2)).mpr pool))
  exact ⟨P,P',eP,fun g => (pool g).trans ⟨fn0_function_l K,fn0_of_function_l K⟩,
    fun g => (pp g).trans ⟨fn0_function_l K,fn0_of_function_l K⟩⟩

set_predicate LeastCompleteSource / leastCompleteSource_m (D μ G P) in M :=
  ⟪(∃ f ∈ P, ¬ SourceBoundedConst(μ,G,f)) ∧
    ∀ γ ∈ μ, ∀ f ∈ P, fn0_sat_l(D,γ,f) → SourceBoundedConst(μ,G,f)⟫
theorem leastCompleteSource_delta {n : Nat} (D μ G P : Term n) :
    Formula.IsDelta0 (leastCompleteSource_m D μ G P) :=
  .conj (.existsMem _ (.neg (.existsMem _ (.existsMem _ (.forallMem _ (rd_entry0_delta_l ..))))))
    (.forallMem _ (.forallMem _ (.imp (fn0_delta_l ..)
      (.existsMem _ (.existsMem _ (.forallMem _ (rd_entry0_delta_l ..)))))))

/-- The smallest nonconstant ordinal range is absolute to the fixed
sample ultrafilter. There is no assumption that the rank map fixes μ. -/
theorem sample_completeness_ordinal_fixed
    {ω δ μ ρ V c R j X S F G h : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (fixδ : Rd_entry_d δ δ j) (μV : M.mem μ V) (oμ : M.IsOrdinal μ)
    (p : Presentation J ω δ X S F)
    (ult : Maximal_d (ℳ := M) X G) (ext : M.MemberSubset F G)
    (comp : OrdComplete z μ G)
    (hf : M.IsSetFunctionFromTo J h X μ) (nc : ¬ LargeConstant G h) :
    Rd_entry_d μ μ j := by
  let K := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  obtain ⟨ex,eG,_,_,_⟩ := smap_fixes_sample_ultrafilter z hw wd reg rk lim src map fixδ p ult.1 ult.2.1 ext
  obtain ⟨μ',_,eμ⟩ := map.1.1.2.2 μ μV
  have oμ' := map.ordinal_l z hw tr tr src src eμ oμ
  obtain ⟨P,P',eP,pool,pool'⟩ := smap_image_function_pool z hw rk lim src map ex eμ
  have boundedConst {r f : M.Domain} (ff : M.IsSetFunctionFromTo J f X r) :
      SourceBoundedConst r G f ↔ LargeConstant G f := by
    constructor
    · rintro ⟨A,AG,v,_,br⟩
      exact ⟨A,AG,v,br⟩
    · rintro ⟨A,AG,v,br⟩
      obtain ⟨x,xa⟩ := ult.2.1 A AG
      exact ⟨A,AG,v,ff.output_mem_of_pairMember (br x xa),br⟩
  have code : LeastCompleteSource X μ G P := by
    refine ⟨⟨h,(pool h).mpr hf,fun h => nc ((boundedConst hf).mp h)⟩,fun γ γμ f fP ff => ?_⟩
    exact (boundedConst ((pool f).mp fP)).mpr
      (large_constant_of_ordinal_complete z ult comp γμ (fn0_function_l K ff))
  have move := bd (leastCompleteSource_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (leastCompleteSource_delta ..) (by decide) (quadruple M X μ G P) (quadruple M X μ' G P')
    (Fin.cases ex (Fin.cases eμ (Fin.cases eG (Fin.cases eP (fun i => Fin.elim0 i)))))
  rw [leastCompleteSource_sat_l (hE := z.1),leastCompleteSource_sat_l (hE := z.1)] at move
  obtain ⟨⟨g,gP,ncg⟩,smaller⟩ := move.mp code
  have gf := (pool' g).mp gP
  rcases KP.ordinal_trichotomy_l K oμ oμ' with eq | lt | gt
  · exact eq.symm ▸ eμ
  · have hP := (pool' h).mpr (hf.mono_target_l J (oμ'.transitive μ lt))
    exact (nc ((boundedConst ((pool' h).mp hP)).mp
      (smaller μ lt h hP (fn0_of_function_l K hf)))).elim
  · exact (ncg ((boundedConst gf).mpr (large_constant_of_ordinal_complete z ult comp gt gf))).elim

#print axioms smap_image_function_pool
#print axioms sample_completeness_ordinal_fixed


private set_predicate BoundedSeedPush / boundedSeedPush_m (D Q G h U) in M :=
  ⟪U ⊆ Q ∧ ∀ B ∈ Q, B ∈ U ↔
    ∃ A ∈ G, ∀ x ∈ D, x ∈ A ↔ ∃ y ∈ B, rd_entry0_sat_l(x,y,h)⟫
private theorem boundedSeedPush_delta {n : Nat} (D Q G h U : Term n) :
    Formula.IsDelta0 (boundedSeedPush_m D Q G h U) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _
    (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..)))))))

private theorem boundedSeedPush_iff {D μ Q G h U : M.Domain}
    (pow : M.IsPowerSetOf Q μ) (fil : IsFilter_d (ℳ := M) D G)
    (hf : M.IsSetFunctionFromTo J h D μ) :
    BoundedSeedPush D Q G h U ↔ Fi_push_d J μ h G U := by
  constructor
  · rintro ⟨sub,read⟩ B
    refine ⟨fun BU => ?_,fun ⟨bμ,A,AG,ar⟩ => ?_⟩
    · have bQ := sub B BU
      obtain ⟨A,AG,ar⟩ := (read B bQ).mp BU
      refine ⟨(pow B).mp bQ,A,AG,fun x => ?_⟩
      refine ⟨fun xa => (ar x (fil.1 A AG x xa)).mp xa,fun h => ?_⟩
      obtain ⟨y,yB,xy⟩ := h
      exact (ar x (hf.input_mem_of_pairMember xy)).mpr ⟨y,yB,xy⟩
    · exact (read B ((pow B).mpr bμ)).mpr ⟨A,AG,fun x _ => ar x⟩
  · intro push
    refine ⟨fun B BU => (pow B).mpr ((push B).mp BU).1,fun B bQ => ?_⟩
    refine ⟨fun BU => ?_,fun ⟨A,AG,ar⟩ => ?_⟩
    · obtain ⟨_,A,AG,ar⟩ := (push B).mp BU
      exact ⟨A,AG,fun x _ => ar x⟩
    · refine (push B).mpr ⟨(pow B).mp bQ,A,AG,fun x => ?_⟩
      refine ⟨fun xa => (ar x (fil.1 A AG x xa)).mp xa,fun h => ?_⟩
      obtain ⟨y,yB,xy⟩ := h
      exact (ar x (hf.input_mem_of_pairMember xy)).mpr ⟨y,yB,xy⟩

/-- The actual pushforward measure is fixed by every rank map fixing δ.
The cardinal itself is first proved fixed by its unique completeness
property, and the seed is only fixed on a common large event. -/
theorem sample_normal_push_fixed
    {ω δ μ ρ V c R j X S F G h U : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (fixδ : Rd_entry_d δ δ j) (μV : M.mem μ V) (oμ : M.IsOrdinal μ)
    (p : Presentation J ω δ X S F)
    (ult : Maximal_d (ℳ := M) X G) (ext : M.MemberSubset F G)
    (comp : OrdComplete z μ G)
    (hf : M.IsSetFunctionFromTo J h X μ) (un : UnboundedMod μ G h)
    (strong : ∀ g, M.IsSetFunctionFromTo J g X μ → BelowMod G g h → LargeConstant G g)
    (push : Fi_push_d J μ h G U) :
    Rd_entry_d μ μ j ∧ Rd_entry_d U U j := by
  let K := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have eμ := sample_completeness_ordinal_fixed z hw wd reg rk lim src map fixδ μV oμ p ult ext
    comp hf (fun nc => unbounded_not_large_constant z ult hf un nc)
  obtain ⟨ex,eG,_,_,_⟩ := smap_fixes_sample_ultrafilter z hw wd reg rk lim src map fixδ p ult.1 ult.2.1 ext
  obtain ⟨h',L,eh,LG,_,same⟩ := sample_seed_values_fixed z hw wd reg rk lim src map fixδ eμ oμ p ult ext hf un strong
  have hf' := fn0_function_l K ((map.function_l z hw tr tr src src ex eμ eh).mp (fn0_of_function_l K hf))
  obtainₛ Q,pow := ⟪𝒫(μ)⟫
  have eQ := smap_fixed_power z hw rk lim src map eμ pow
  have uV := v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember eQ)
    (fun B BU => (pow B).mpr ((push B).mp BU).1)
  obtain ⟨U',_,eu⟩ := map.1.1.2.2 U uV
  have move := bd (boundedSeedPush_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (boundedSeedPush_delta ..) (by decide) (⟨Fin.cases X (Fin.cases Q (Fin.cases G (Fin.cases h (fun _ => U)))),fun _ => U⟩ : Env M 5)
    (⟨Fin.cases X (Fin.cases Q (Fin.cases G (Fin.cases h' (fun _ => U')))),fun _ => U'⟩ : Env M 5)
    (Fin.cases ex (Fin.cases eQ (Fin.cases eG (Fin.cases eh (Fin.cases eu (fun i => Fin.elim0 i))))))
  rw [boundedSeedPush_sat_l (hE := z.1),boundedSeedPush_sat_l (hE := z.1)] at move
  have push' := (boundedSeedPush_iff z pow ult.1 hf').mp
    (move.mp ((boundedSeedPush_iff z pow ult.1 hf).mpr push))
  have transfer {f g W W' : M.Domain} (ff : M.IsSetFunctionFromTo J f X μ)
      (gf : M.IsSetFunctionFromTo J g X μ) (p : Fi_push_d J μ f G W)
      (p' : Fi_push_d J μ g G W')
      (sg : ∀ x v, M.mem x L → M.PairMember J x v f → M.PairMember J x v g) :
      M.MemberSubset W W' := by
    intro B BW
    obtain ⟨bμ,A,AG,ar⟩ := (p B).mp BW
    obtainₛ A',ar' := ⟪x ∈ X | ∃ v ∈ B, rd_entry0_sat_l(x,v,g)⟫ using J
    obtain ⟨T,TG,tl,ta⟩ := ult.1.2.2.2 L A LG AG
    have aG := ult.1.2.2.1 T A' TG (fun x xt => by
      obtain ⟨v,vB,xv⟩ := (ar x).mp (ta x xt)
      exact (ar' x).mpr ⟨ult.1.1 T TG x xt,v,vB,sg x v (tl x xt) xv⟩)
      (fun x xa => ((ar' x).mp xa).1)
    exact (p' B).mpr ⟨bμ,A',aG,fun x => (ar' x).trans
      ⟨And.right,fun h => ⟨by obtain ⟨_,_,e⟩ := h; exact gf.input_mem_of_pairMember e,h⟩⟩⟩
  have eq := z.1.eq_of_same_members U' U (fun B => ⟨transfer hf' hf push' push
    (fun x v xl xv => by
      obtain ⟨w,_,xw⟩ := hf.2.2 x (ult.1.1 L LG x xl)
      exact (hf'.1.2 x w v (same x w xl xw).1 xv) ▸ xw) B,
    transfer hf hf' push push' (fun x v xl xv => (same x v xl xv).1) B⟩)
  exact ⟨eμ,eq ▸ eu⟩

#print axioms sample_normal_push_fixed

#print axioms actual_successor_compression_carrier_not_atomic

#print axioms compression_lift_complete
#print axioms compression_enriched_lift_not_atomic

#print axioms no_complete_uniform_compressed_samples
end Goldberg.Internal
