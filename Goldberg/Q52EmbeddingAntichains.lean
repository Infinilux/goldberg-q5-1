import Goldberg.Q52KetonenEmbeddingOrder
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

/-! Cardinal bound for actual wellordered embedding-order antichains.
The native bounded application sequence supplies every rank at some
fixed stage. Each stage is treated as an actual set, and one uses the
full-image critical-point bound, not an external enumeration. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate AppCriticalBelow / appCriticalBelow_m (ω lam f) in M :=
  ⟪∃ k ∈ lam, ∃ k' ∈ lam, ω ∈ k ∧ k ∈ k' ∧ rd_entry0_sat_l(k,k',f) ∧
    ∀ t ∈ k, rd_entry0_sat_l(t,t,f)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- All statements needed from each bounded application iterate.
The rank-fixedness and exact Ketonen comparability will be obtained
from the already proved high-rank theorems. -/
set_predicate AppAntichainFrame / appAntichainFrame_m[𝒞] (ω lam δ θ W c K r f) in M using I :=
  ⟪smap_sat_l(ω,c,c,W,W,f) ∧ AppCriticalBelow(ω,lam,f) ∧
    (∀ A ∈ W, ∀ B ∈ W, rd_entry0_sat_l(A,B,f) → KetEmbeddingAntichain(ω,δ,A) →
      KetEmbeddingAntichain(ω,δ,B)) ∧
    (∀ U ∈ K, ∀ G ∈ W, rd_entry0_sat_l(U,G,f) → KetEmbeddingLe(ω,δ,U,G)) ∧
    ∀ U ∈ K, ∀ G ∈ W, ∀ a ∈ θ, KetMaximal(δ,U) →
      rd_entry0_sat_l(U,G,f) → rd_entry0_sat_l(U,a,r) → rd_entry0_sat_l(a,a,f) → U = G⟫
end

set_predicate AppFixedLayer / appFixedLayer_m (A f S) in M :=
  ⟪∀ U, U ∈ S ↔ U ∈ A ∧ rd_entry0_sat_l(U,U,f)⟫

/-- Each fixed-stage part of an embedding antichain is fully covered
by its application iterate. The standard critical-point no-injection
lemma then rules out an injection even from λ into that part. -/
theorem antichain_fixed_layer_small
    {ω V W θ j seq lam δ c R K r A n f S : M.Domain}
    (hw : M.IsOmega ω) (_oθ : M.IsOrdinal θ) (ol : M.IsOrdinal lam)
    (rw : V_d J θ W) (lim : M.IsLimitOrdinal θ)
    (src : Smem_d J c W R) (_lamθ : M.mem lam θ)
    (seqW : BoundedApplicationSequence z ω V W θ j seq)
    (frame : ∀ m g, M.mem m ω → M.PairMember J m g seq →
      AppAntichainFrame J ω lam δ θ W c K r g)
    (points : ∀ n m, M.mem n ω → M.mem m ω → M.SuccessorOf m n →
      ∀ f g, M.PairMember J n f seq → M.PairMember J m g seq → AppPointMove (M := M) W f g)
    (anti : KetEmbeddingAntichain J ω δ A) (AW : M.mem A W)
    (allK : ∀ U, M.mem U K ↔ KetWfFilter (M := M) δ U)
    (nω : M.mem n ω) (nf : M.PairMember J n f seq)
    (layer : AppFixedLayer (M := M) A f S) :
    ¬ M.CardinalLessOrEqual J lam S := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rw
  obtain ⟨fmap,crit,apres,compare,_⟩ := frame n f nω nf
  have SA : M.MemberSubset S A := fun U US => ((layer U).mp US).1
  have SW := v_subset_mem_l J rw AW SA
  have santi : KetEmbeddingAntichain J ω δ S := ⟨
    fun U US => anti.1 U (SA U US),
    fun U US T TS le => anti.2 U (SA U US) T (SA T TS) le⟩
  obtain ⟨T,TW,ST⟩ := fmap.1.1.2.2 S SW
  have tanti := apres S SW T TW ST santi
  obtain ⟨B,BW,TB⟩ := fmap.1.1.2.2 T TW
  have banti := apres T TW B BW TB tanti
  obtain ⟨n',ns,n'ω⟩ := hw.1.2 n nω
  obtain ⟨g,_,n'g⟩ := seqW.graph.2.2 n' n'ω
  have gmap := (frame n' g n'ω n'g).1
  obtain ⟨B',B'W,TB'⟩ := gmap.1.1.2.2 T TW
  obtain ⟨eq₁,eq₂⟩ := seqW.comm n nω n nω (fun _ h => h) n' n'ω ns f f g nf nf n'g
    S SW T TW T TW B' B'W B BW ST ST TB' TB
  have eqBB := z.1.eq_of_same_members B' B (fun x => ⟨eq₁ x,eq₂ x⟩)
  have TBnext : Rd_entry_d T B g := eqBB ▸ TB'
  have each : ∀ U, M.mem U T → Rd_entry_d U U g :=
    points n n' nω n'ω ns f g nf n'g S SW T TW ST
      (fun U US => ((layer U).mp US).2)
  have Tf : ∀ U, M.mem U T → Rd_entry_d U U f := by
    intro U UT
    have UW := tr T TW U UT
    obtain ⟨U',U'W,UU'⟩ := fmap.1.1.2.2 U UW
    have U'B := (fmap.member_l J z hw src src UU' TB).mp UT
    have UB := (gmap.member_l J z hw src src (each U UT) TBnext).mp UT
    -- The image antichain's members must lie in the canonical K;
    -- this follows below from the exact rank/fully-WF filter space.
    have UK : M.mem U K := (allK U).mpr (banti.1 U UB).1
    have eq : U=U' := z.1.eq_of_same_members U U' (banti.2 U UB U' U'B
      (compare U UK U' U'W UU'))
    exact eq.symm ▸ UU'
  have TS : T = S := z.1.eq_of_same_members T S (fun U => ⟨
    fun UT => (fmap.member_l J z hw src src (Tf U UT) ST).mpr UT,
    fun US => (fmap.member_l J z hw src src ((layer U).mp US).2 ST).mp US⟩)
  have Sfix : Rd_entry_d S S f := TS ▸ ST
  have full : GraphFull (M := M) S S f := fun U US => ⟨U,US,((layer U).mp US).2⟩
  obtain ⟨k,kl,k',k'l,wk,kk',ke,fixed⟩ := crit
  rintro ⟨i,inj⟩
  obtain ⟨inc,iinc⟩ := ZF.exists_inclusionInjection z J (ol.transitive k kl)
  obtain ⟨p,pinj⟩ := ZF.exists_compositionInjection z J iinc inj
  exact no_critical_injection_of_full z rw lim fmap
    (graphDelta0_of_smap z hw tr tr src src fmap) Sfix ke kk' (ol.mem kl) fixed
    Classical.em ⟨ω,wk⟩ full pinj

#print axioms antichain_fixed_layer_small

private set_predicate AppLeastStage / appLeastStage_m (ω seq U n f) in M :=
  ⟪n ∈ ω ∧ rd_entry0_sat_l(n,f,seq) ∧ rd_entry0_sat_l(U,U,f) ∧
    ∀ m ∈ n, ∀ g, rd_entry0_sat_l(m,g,seq) → ¬ rd_entry0_sat_l(U,U,g)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate AppAntichainLabel / appAntichainLabel_m[𝒞] (ω lam A R seq U q) in M using I :=
  ⟪∃ n f b, AppLeastStage(ω,seq,U,n,f) ∧ b ∈ lam ∧ kpair0_sat_l(q,n,b) ∧
    ∃ S, AppFixedLayer(A,f,S) ∧ Formula.satisfies_isWellOrderCollapseValue_iff(R,S,U,b)⟫
end

include z in
private theorem restricted_wellorder {A S R : M.Domain} (awo : M.IsSetCodedWellOrder J R A)
    (sub : M.MemberSubset S A) : M.IsSetCodedWellOrder J R S :=
  ⟨⟨awo.linear.1,⟨fun U US => awo.linear.2.1.1 U (sub U US),
    fun U US T TS X XS => awo.linear.2.1.2 U (sub U US) T (sub T TS) X (sub X XS)⟩,
    fun U US T TS => awo.linear.2.2 U (sub U US) T (sub T TS)⟩,
    fun D DS ne => awo.least D (fun x xD => sub x (DS x xD)) ne⟩

/-- A wellordered set covered by actual omega fixed stages of size
strictly below λ injects into λ, without any countable choice.
Each element is assigned its least fixing stage and its canonical
collapse value under the inherited wellorder of that stage. -/
theorem wellordered_fixed_cover_small
    {ω V lam A R seq : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal J ω lam)
    (seqfn : M.IsSetFunctionFromTo J seq ω V)
    (awo : M.IsSetCodedWellOrder J R A)
    (coverage : ∀ U, M.mem U A → ∃ n, M.mem n ω ∧ ∃ f,
      M.PairMember J n f seq ∧ Rd_entry_d U U f)
    (small : ∀ n f, M.mem n ω → M.PairMember J n f seq → ∀ S,
      AppFixedLayer (M := M) A f S → ¬ M.CardinalLessOrEqual J lam S) :
    M.CardinalLessOrEqual J A lam := by
  let kp := ZF.modelsKP z
  have wo := hw.isOrdinal kp
  have ol := inf.1.1
  have ωlam : M.MemberSubset ω lam := by
    rcases KP.ordinal_trichotomy_l kp wo ol with eq | wlam | lw
    · exact eq ▸ fun _ h => h
    · exact ol.transitive ω wlam
    · obtain ⟨inc,incf⟩ := ZF.exists_inclusionInjection z J (wo.transitive lam lw)
      have eq := ZF.equinumerous_of_cardinalLessOrEqual z J ⟨inc,incf⟩ inf.2
      exact ((ZF.omega_cardinal_l J z hw).2 lam lw eq).elim
  have leastStage (U : M.Domain) (UA : M.mem U A) : ∃ n f, AppLeastStage (M := M) ω seq U n f := by
    obtain ⟨n,nω,f,nf,fix⟩ := coverage U UA
    obtainₛ N,hN := ⟪m ∈ ω | ∃ g, rd_entry0_sat_l(m,g,seq) ∧ rd_entry0_sat_l(U,U,g)⟫ using J
    obtain ⟨m,mN,min⟩ := wo.least_eq_l z.1 (fun t ht => ((hN t).mp ht).1)
      ⟨n,(hN n).mpr ⟨nω,f,nf,fix⟩⟩
    obtain ⟨mω,g,mg,Ug⟩ := (hN m).mp mN
    refine ⟨m,g,mω,mg,Ug,fun t tm h th Uh => ?_⟩
    have tN := (hN t).mpr ⟨wo.transitive m mω t tm,h,th,Uh⟩
    rcases min t tN with eq | mt
    · exact KP.mem_irrefl_d kp m (eq.symm ▸ tm)
    · exact KP.mem_irrefl_d kp m ((wo.mem mω).transitive t tm m mt)
  have stageEq {U n n' f f' : M.Domain} (h : AppLeastStage (M := M) ω seq U n f)
      (h' : AppLeastStage (M := M) ω seq U n' f') : n=n' ∧ f=f' := by
    rcases wo.compare_eq_l z.1 h.1 h'.1 with eq | lt | gt
    · exact ⟨eq,seqfn.1.2 n' f f' (eq ▸ h.2.1) h'.2.1⟩
    · exact (h'.2.2.2 n lt f h.2.1 h.2.2.1).elim
    · exact (h.2.2.2 n' gt f' h'.2.1 h'.2.2.1).elim
  have labelExists (U : M.Domain) (UA : M.mem U A) :
      ∃ q, AppAntichainLabel J ω lam A R seq U q := by
    obtain ⟨n,f,stage⟩ := leastStage U UA
    obtainₛ S,hS := ⟪T ∈ A | rd_entry0_sat_l(T,T,f)⟫ using J
    have US := (hS U).mpr ⟨UA,stage.2.2.1⟩
    have swo := restricted_wellorder z awo (fun T TS => ((hS T).mp TS).1)
    obtain ⟨η,typ,_⟩ := ZF.wellOrderType_existsUnique z J swo
    have oη := typ.isOrdinal z J swo
    have ηlam : M.mem η lam := by
      rcases KP.ordinal_trichotomy_l kp oη ol with eq | lt | gt
      · obtain ⟨inv,invf⟩ := (typ.equinumerous z J swo).symm z J
        exact (small n f stage.1 stage.2.1 S hS ⟨inv,eq ▸ invf.1⟩).elim
      · exact lt
      · obtain ⟨inc,incf⟩ := ZF.exists_inclusionInjection z J (oη.transitive lam gt)
        obtain ⟨inv,invf⟩ := (typ.equinumerous z J swo).symm z J
        exact (small n f stage.1 stage.2.1 S hS (ZF.exists_compositionInjection z J incf invf.1)).elim
    obtain ⟨g,gf,ran⟩ := typ
    obtain ⟨b,Ub⟩ := (gf.2.1 U).mp US
    have bη := (ran b).mpr ⟨U,Ub⟩
    obtain ⟨q,pair⟩ := (J).total n b
    exact ⟨q,n,f,b,stage,ol.transitive η ηlam b bη,pair,S,hS,
      gf.collapseValue_of_pairMember z J swo US Ub⟩
  have labelUnique {U q q' : M.Domain} (UA : M.mem U A) (h : AppAntichainLabel J ω lam A R seq U q)
      (h' : AppAntichainLabel J ω lam A R seq U q') : q=q' := by
    obtain ⟨n,f,b,st,_,pair,S,hS,cv⟩ := h
    obtain ⟨n',f',b',st',_,pair',S',hS',cv'⟩ := h'
    obtain ⟨en,ef⟩ := stageEq st st'
    subst n'
    subst f'
    have eS := z.1.eq_of_same_members S S' (fun T => (hS T).trans (hS' T).symm)
    subst S'
    have US : M.mem U S := (hS U).mpr ⟨UA,st.2.2.1⟩
    have sw := restricted_wellorder z awo (fun T TS => ((hS T).mp TS).1)
    obtain ⟨a,_,unique⟩ := ZF.wellOrderCollapseValue_existsUnique z J sw U US
    have eb := (unique b cv).trans (unique b' cv').symm
    exact kpair_unique_l M z.1 pair (eb.symm ▸ pair')
  obtainₛ P,hP := ⟪lam × lam⟫ using J
  have labelBound {U q : M.Domain} (h : AppAntichainLabel J ω lam A R seq U q) : M.mem q P := by
    obtain ⟨n,f,b,stage,blam,pair,S,_,_⟩ := h
    exact (hP q).mpr ⟨n,ωlam n stage.1,b,blam,pair⟩
  obtainₛ g,gf,gr := ⟪U ∈ A ↦ q ∈ P | AppAntichainLabel(ω,lam,A,R,seq,U,q)⟫ using J
  have inj : M.IsSetInjectionFromTo J g A P := by
    refine ⟨gf,fun U T q Uq Tq => ?_⟩
    obtain ⟨n,f,b,st,_,pair,S,hS,cv⟩ := ((gr U q).mp Uq).2
    obtain ⟨n',f',b',st',_,pair',S',hS',cv'⟩ := ((gr T q).mp Tq).2
    obtain ⟨en,eb⟩ := kpair_injective_l M pair pair'
    subst n'
    subst b'
    have ef := seqfn.1.2 n f f' st.2.1 st'.2.1
    subst f'
    have eqS := z.1.eq_of_same_members S S' (fun X => (hS X).trans (hS' X).symm)
    subst S'
    have US := (hS U).mpr ⟨gf.input_mem_of_pairMember Uq,st.2.2.1⟩
    have TS := (hS T).mpr ⟨gf.input_mem_of_pairMember Tq,st'.2.2.1⟩
    have sw := restricted_wellorder z awo (fun X XS => ((hS X).mp XS).1)
    obtain ⟨η,typ,_⟩ := ZF.wellOrderType_existsUnique z J sw
    obtain ⟨k,kf,ran⟩ := typ
    obtain ⟨v,Uv⟩ := (kf.2.1 U).mp US
    obtain ⟨w,Tw⟩ := (kf.2.1 T).mp TS
    obtain ⟨a,_,uunique⟩ := ZF.wellOrderCollapseValue_existsUnique z J sw U US
    obtain ⟨a',_,tunique⟩ := ZF.wellOrderCollapseValue_existsUnique z J sw T TS
    have vb := (uunique v (kf.collapseValue_of_pairMember z J sw US Uv)).trans (uunique b cv).symm
    have wb := (tunique w (kf.collapseValue_of_pairMember z J sw TS Tw)).trans (tunique b cv').symm
    exact kf.isSetInjective z J sw U T b (vb ▸ Uv) (wb ▸ Tw)
  obtain ⟨h,hf⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication z J
    ⟨inf.1,Structure.Equinumerous.refl z J lam⟩ hP
      (ZF.infiniteCardinal_selfMultiplication z J hw (ZF.omega_cardinal_l J z hw) inf)
  exact ZF.exists_compositionInjection z J inj hf

#print axioms wellordered_fixed_cover_small

/-- The cardinal bound follows from one genuine bounded application
sequence satisfying the displayed frame. The frame remains the only
construction obligation at the high-rank level. -/
theorem application_antichain_cardinal_bound
    {ω V W θ j seq lam δ c R K r η A rA : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal J ω lam)
    (rw : V_d J θ W) (lim : M.IsLimitOrdinal θ)
    (src : Smem_d J c W R) (lamθ : M.mem lam θ)
    (ordRange : M.IsSetFunctionFromTo J r K η) (ηθ : M.mem η θ)
    (seqW : BoundedApplicationSequence z ω V W θ j seq)
    (frame : ∀ m g, M.mem m ω → M.PairMember J m g seq →
      AppAntichainFrame J ω lam δ θ W c K r g)
    (points : ∀ n m, M.mem n ω → M.mem m ω → M.SuccessorOf m n →
      ∀ f g, M.PairMember J n f seq → M.PairMember J m g seq → AppPointMove (M := M) W f g)
    (anti : KetEmbeddingAntichain J ω δ A) (AW : M.mem A W)
    (allK : ∀ U, M.mem U K ↔ KetWfFilter (M := M) δ U)
    (awo : M.IsSetCodedWellOrder J rA A) :
    M.CardinalLessOrEqual J A lam := by
  have tr := v_transitive_l J rw
  have sub : M.MemberSubset θ W := fun a aθ => ZF.v_ordinal_mem_l J z rw aθ
  have coverage (U : M.Domain) (UA : M.mem U A) :
      ∃ n, M.mem n ω ∧ ∃ f, M.PairMember J n f seq ∧ Rd_entry_d U U f := by
    obtain ⟨wf,ult⟩ := anti.1 U UA
    have UK := (allK U).mpr wf
    obtain ⟨a,aη,Ua⟩ := ordRange.2.2 U UK
    have aθ := lim.1.transitive η ηθ a aη
    obtain ⟨n,nω,f,nf,aa⟩ := application_sequence_eventually_fixes z hw lim.1 sub seqW a aθ
    obtain ⟨G,GW,UG⟩ := (frame n f nω nf).1.1.1.2.2 U (tr A AW U UA)
    have eq := (frame n f nω nf).2.2.2.2 U UK G GW a aθ ult UG Ua aa
    exact ⟨n,nω,f,nf,(z.1.eq_of_same_members U G eq).symm ▸ UG⟩
  exact wellordered_fixed_cover_small z hw inf seqW.graph awo coverage
    (fun n f nω nf S layer =>
      antichain_fixed_layer_small z hw lim.1 inf.1.1 rw lim src lamθ
        seqW frame points anti AW allK nω nf layer)

#print axioms application_antichain_cardinal_bound

noncomputable abbrev ketEmbeddingAntichainFormula : Formula 1 3 :=
  ketEmbeddingAntichain_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)

noncomputable abbrev ketMaximalFormula : Formula 1 2 :=
  ketMaximal_m (.bound 0) (.bound 1)

noncomputable abbrev ketRankDataFormula : Formula 1 4 :=
  ketRankData_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)

noncomputable abbrev appAntichainFrameFormula : Formula 1 9 :=
  appAntichainFrame_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)

/-- The real first-stage frame from one suitable high-rank embedding.
All comparisons use the genuine Ketonen powerset restriction; all
equal-rank ultrafilter fixedness uses proved Goldberg 4.6. -/
theorem application_initial_frame
    {ω α V c R j lam δ θ W cW RW K rel r f P cp Rp e k k' ξ : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (od : M.IsOrdinal δ) (oθ : M.IsOrdinal θ) (sub : M.MemberSubset θ W)
    (ωfix : Rd_entry_d ω ω j) (δfix : Rd_entry_d δ δ j)
    (Kfix : Rd_entry_d K K j) (rfix : Rd_entry_d r r j)
    (lamθ : M.mem lam θ) (kl : M.mem k lam) (k'l : M.mem k' lam)
    (wk : M.mem ω k) (kk' : M.mem k k') (crit : Rd_entry_d k k' j)
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x j)
    (_srcW : Smem_d J cW W RW) (mapf : Smap_d J ω cW cW W W f)
    (readf : ∀ U G, Rd_entry_d U G f ↔ M.mem U W ∧ Rd_entry_d U G j)
    (pow : M.IsPowerSetOf P δ) (srcP : Smem_d J cp P Rp)
    (mapP : Smap_d J ω cp cp P P e)
    (readP : ∀ X Y, Rd_entry_d X Y e ↔ M.mem X P ∧ Rd_entry_d X Y j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ U, (∀ B, M.mem B U → M.MemberSubset B δ) →
      ReducedWellFoundedOn z δ ξ U → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η U)
    (data : KetRankData J δ K rel r)
    (refAnti : Lr_reflect_d ketEmbeddingAntichainFormula V)
    (refMax : Lr_reflect_d ketMaximalFormula V) :
    AppAntichainFrame J ω lam δ θ W cW K r f := by
  have tr := v_transitive_l J rk
  have klθ := oθ.transitive lam lamθ k kl
  have k'θ := oθ.transitive lam lamθ k' k'l
  have pull := ketonen_power_pullback_of_rank z hw rk lim src map δfix pow oξ ξV test readP
  refine ⟨mapf,⟨k,kl,k',k'l,wk,kk',(readf k k').mpr ⟨sub k klθ,crit⟩,
    fun t tk => (readf t t).mpr ⟨sub t (oθ.transitive k klθ t tk),fixed t tk⟩⟩,?_,?_,?_⟩
  · intro A AW B BW AB anti
    have ABj := ((readf A B).mp AB).2
    have move := graph_reflected_transfer z hw tr src map ketEmbeddingAntichainFormula (by decide) refAnti
      (triple M ω δ A) (triple M ω δ B)
      (Fin.cases ωfix (Fin.cases δfix (Fin.cases ABj (fun i => Fin.elim0 i))))
    rw [ketEmbeddingAntichain_sat_l J z.1,ketEmbeddingAntichain_sat_l J z.1] at move
    exact move.mp anti
  · intro U UK G GW UG
    have uj := ((readf U G).mp UG).2
    refine ⟨P,cp,Rp,e,pow,srcP,mapP,pull,fun B BU => ?_⟩
    have Bδ := ((data.1 U).mp UK).1.1 B BU
    have BP := (pow B).mpr Bδ
    obtain ⟨B',_,Be⟩ := mapP.1.1.2.2 B BP
    exact ⟨B',Be,(map.member_l J z hw src src ((readP B B').mp Be).2 uj).mp BU⟩
  · intro U UK G GW a aθ uu UG Ua afix
    have uj := ((readf U G).mp UG).2
    have aj := ((readf a a).mp afix).2
    have GK := (map.member_l J z hw src src uj Kfix).mp UK
    let env (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
    have move := graph_reflected_transfer z hw tr src map ketMaximalFormula (by decide) refMax
      (env δ U) (env δ G) (Fin.cases δfix (Fin.cases uj (fun i => Fin.elim0 i)))
    rw [ketMaximal_sat_l,ketMaximal_sat_l] at move
    have gu := move.mp uu
    have ga := (map.entry_l z hw tr tr src src uj aj rfix).mp Ua
    exact fun x => by
      obtain rfl := ketonen_fixed_of_equal_rank z hw rk lim src map od δfix oξ ξV test data.1
        data.2.1 data.2.2 UK GK uj uu gu Ua ga
      exact Iff.rfl

/-- Propagate the exact frame along the actual internal omega sequence
by one reflected formula and internal induction. -/
theorem application_frame_all_stages
    {ω α V c R j lam δ θ W cW K r seq : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ωfix : Rd_entry_d ω ω j) (lamfix : Rd_entry_d lam lam j)
    (δfix : Rd_entry_d δ δ j) (θfix : Rd_entry_d θ θ j)
    (Wfix : Rd_entry_d W W j) (cfix : Rd_entry_d cW cW j)
    (Kfix : Rd_entry_d K K j) (rfix : Rd_entry_d r r j)
    (ref : Lr_reflect_d appAntichainFrameFormula V)
    (s : BoundedApplicationSequence z ω V W θ j seq)
    (initial : ∀ e f, (∀ x, ¬ M.mem x e) → M.PairMember J e f seq →
      AppAntichainFrame J ω lam δ θ W cW K r f) :
    ∀ n, M.mem n ω → ∀ f, M.PairMember J n f seq → AppAntichainFrame J ω lam δ θ W cW K r f := by
  apply hw.induction
  · obtainₛ D,hD := ⟪n ∈ ω | ∀ f, rd_entry0_sat_l(n,f,seq) → AppAntichainFrame(ω,lam,δ,θ,W,cW,K,r,f)⟫ using J
    exact ⟨D,hD⟩
  · exact fun e he f ef => initial e f he ef
  · intro n nω ih m ms g mg
    obtain ⟨f,_,nf⟩ := s.graph.2.2 n nω
    have fg := s.successor n m f g ms nf mg
    let env (u : M.Domain) : Env M 9 := ⟨Fin.cases ω (Fin.cases lam (Fin.cases δ
      (Fin.cases θ (Fin.cases W (Fin.cases cW (Fin.cases K (Fin.cases r (fun _ => u)))))))),fun _ => ω⟩
    have move := graph_reflected_transfer z hw (v_transitive_l J rk) src map appAntichainFrameFormula (by decide) ref
      (env f) (env g) (Fin.cases ωfix (Fin.cases lamfix (Fin.cases δfix (Fin.cases θfix
        (Fin.cases Wfix (Fin.cases cfix (Fin.cases Kfix (Fin.cases rfix (fun _ => fg)))))))))
    rw [appAntichainFrame_sat_l J z.1,appAntichainFrame_sat_l J z.1] at move
    exact move.mp (ih f nf)

#print axioms application_initial_frame
#print axioms application_frame_all_stages
end Goldberg.Internal
