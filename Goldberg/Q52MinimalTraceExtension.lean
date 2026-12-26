import Goldberg.Q52TraceTailDescent

/-! Minimal fully well-founded ultrafilter extensions of an actual trace.
A local filter table can be extended using one actual wellordered pool;
the limit is again a fully well-founded ultrafilter in the original model.
Thus the local descent can be applied to an ultrafilter rather than only
to the original trace filter. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The existing tagged-rank limit theorem, combined with ultrafilter
two-way decisions. The table of actual rows is already given. -/
theorem ketonen_limit_maximal {X Y W D h U : M.Domain}
    (outer : KetWfFilter (M := M) X W)
    (ult : Maximal_d (ℳ := M) X W) (DW : M.mem D W)
    (rows : ∀ i, M.mem i D → ∃ V, M.PairMember J i V h ∧ KetWfFilter (M := M) Y V)
    (maxRows : ∀ i V, M.mem i D → M.PairMember J i V h →
      Maximal_d (ℳ := M) Y V)
    (hfun : M.IsSetFunction J h)
    (lim : KetLimit (M := M) X Y W h U) :
    Maximal_d (ℳ := M) Y U := by
  let kp := ZF.modelsKP z
  have wf := ketonen_limit_wellfounded z outer DW rows hfun lim
  obtainₛ P,p := ⟪𝒫(X)⟫
  obtainₛ Q,q := ⟪𝒫(Y)⟫
  apply maximal_of_decides_d kp wf.1 wf.2.1
  intro B C bs comp
  obtainₛ A,readA := ⟪i ∈ D | ∃ V, rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫ using J
  obtainₛ E,readE := ⟪i ∈ X | i ∉ A⟫
  rcases maximal_decides_d kp p ult (fun i ia => outer.1.1 D DW i ((readA i).mp ia).1) readE with aw | ew
  · exact .inl ((lim B).mpr ⟨bs,A,aw,fun i ia => ((readA i).mp ia).2⟩)
  · obtain ⟨T,TW,tD,tE⟩ := outer.1.2.2.2 D E DW ew
    refine .inr ((lim C).mpr ⟨fun x xc => ((comp x).mp xc).1,T,TW,?_⟩)
    intro i it
    obtain ⟨V,iv,_⟩ := rows i (tD i it)
    rcases maximal_decides_d kp q (maxRows i V (tD i it) iv) bs comp with bv | cv
    · exact (((readE i).mp (tE i it)).2 ((readA i).mpr ⟨tD i it,V,iv,bv⟩)).elim
    · exact ⟨V,iv,cv⟩

include z in
theorem minimal_fullyWf_ultra_extension {δ F U₀ : M.Domain}
    (od : M.IsOrdinal δ) (wf : KetWfFilter (M := M) δ U₀)
    (ul : Maximal_d (ℳ := M) δ U₀) (ext : M.MemberSubset F U₀) :
    ∃ U K, (∀ T, M.mem T K ↔ KetWfFilter (M := M) δ T) ∧
      KetWfFilter (M := M) δ U ∧ Maximal_d (ℳ := M) δ U ∧ M.MemberSubset F U ∧
      ∀ V, KetWfFilter (M := M) δ V → Maximal_d (ℳ := M) δ V →
        M.MemberSubset F V → ¬ KetLt (M := M) K V U := by
  obtain ⟨K,allK⟩ := ketonen_filter_space z δ
  obtainₛ S,readS := ⟪U ∈ K | maximal_sat_d(δ,U) ∧ F ⊆ U⟫
  obtain ⟨U,us,min⟩ := ketonen_minimal_in_set z od allK
    (fun V vs => ((readS V).mp vs).1) ⟨U₀,(readS U₀).mpr ⟨(allK U₀).mpr wf,ul,ext⟩⟩
  obtain ⟨uk,um,fu⟩ := (readS U).mp us
  exact ⟨U,K,allK,(allK U).mp uk,um,fu,fun V vw vm fv => min V ((readS V).mpr ⟨(allK V).mpr vw,vm,fv⟩)⟩

private set_predicate LeastExtensionRow / leastExtensionRow_m (L r h i U) in M :=
  ⟪U ∈ L ∧ ∃ D, rd_entry0_sat_l(i,D,h) ∧ D ⊆ U ∧
    ∀ V ∈ L, D ⊆ V → (U = V ∨ rd_entry0_sat_l(U,V,r))⟫

/-- Turn an actual lower supported filter table into a single new fully
well-founded ultrafilter extending the same F, and below U in the
strict Ketonen relation. No individual choice of row extensions is used. -/
theorem minimal_extension_blocks_local_table
    {δ F U A h K L r : M.Domain}
    (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V)
    (uwf : KetWfFilter (M := M) δ U) (uult : Maximal_d (ℳ := M) δ U)
    (min : ∀ V, KetWfFilter (M := M) δ V → Maximal_d (ℳ := M) δ V →
      M.MemberSubset F V → ¬ KetLt (M := M) K V U)
    (AU : M.mem A U) (hf : M.IsSetFunction J h)
    (ord : M.IsSetCodedWellOrder J r L)
    (full : ∀ V, M.mem V L → KetWfFilter (M := M) δ V ∧ Maximal_d (ℳ := M) δ V)
    (row : ∀ a, M.mem a A → ∃ D V, M.PairMember J a D h ∧ M.mem V L ∧
      M.MemberSubset D V ∧ M.mem a D)
    (large : ∀ X, M.mem X F → ∃ B, M.mem B U ∧ M.MemberSubset B A ∧
      ∀ a, M.mem a B → ∃ D, M.PairMember J a D h ∧ M.mem X D) : False := by
  obtainₛ (point) k,kf,kr := ⟪a ∈ A ↦ V ∈ L | LeastExtensionRow(L,r,h,a,V)⟫ using J
  case value =>
    intro a aa
    obtain ⟨D,V,ad,vl,dv,_⟩ := row a aa
    obtainₛ S,readS := ⟪T ∈ L | D ⊆ T⟫
    obtain ⟨T,ts,least⟩ := ord.least S (fun p ps => ((readS p).mp ps).1)
      ⟨V,(readS V).mpr ⟨vl,dv⟩⟩
    have tl := ((readS T).mp ts).1
    have dt := ((readS T).mp ts).2
    have mt := fun W wl dw => least W ((readS W).mpr ⟨wl,dw⟩)
    refine ⟨T,tl,⟨tl,D,ad,dt,mt⟩,?_⟩
    intro W w
    obtain ⟨wl,E,ae,ew,mw⟩ := w
    obtain rfl := hf.2 a D E ad ae
    rcases mt W wl ew with eq | tw
    · exact z.1.eq_of_same_members T W eq
    · rcases mw T tl dt with eq | wt
      · exact z.1.eq_of_same_members T W (fun x => (eq x).symm)
      · exact (ord.irrefl tl (ord.trans tl wl tl tw wt)).elim
  obtain ⟨V,lim,vwf⟩ := ketonen_limit_exists z uwf AU (h := k) (fun a aa => by
    obtain ⟨T,tl,at'⟩ := kf.2.2 a aa
    exact ⟨T,at',(full T tl).1⟩) kf.1
  have vult := ketonen_limit_maximal z uwf uult AU
    (fun a aa => by
      obtain ⟨T,tl,at'⟩ := kf.2.2 a aa
      exact ⟨T,at',(full T tl).1⟩)
    (fun a T _ at' => (full T (kf.output_mem_of_pairMember at')).2) kf.1 lim
  have fv : M.MemberSubset F V := by
    intro X XF
    obtain ⟨B,BU,ba,allB⟩ := large X XF
    obtain ⟨a,aB⟩ := uwf.2.1 B BU
    obtain ⟨D,ad,xd⟩ := allB a aB
    obtain ⟨T,tl,at'⟩ := kf.2.2 a (ba a aB)
    obtain ⟨D',ad',dt,_⟩ := ((kr a T).mp at').2.2
    obtain rfl := hf.2 a D D' ad ad'
    refine (lim X).mpr ⟨(full T tl).1.1.1 X (dt X xd),B,BU,?_⟩
    intro i ib
    obtain ⟨D,id',xd⟩ := allB i ib
    obtain ⟨T,_,it⟩ := kf.2.2 i (ba i ib)
    obtain ⟨E,ie,et,_⟩ := ((kr i T).mp it).2.2
    obtain rfl := hf.2 i D E id' ie
    exact ⟨T,it,et X xd⟩
  have kK : M.IsSetFunctionFromTo J k A K := kf.mono_target_l J
    (fun T tl => (allK T).mpr (full T tl).1)
  have lt : KetLt (M := M) K V U := by
    refine ⟨A,k,AU,fn0_of_function_l (ZF.modelsKP z) kK,?_,fun X xv => ((lim X).mp xv).2⟩
    intro a aa T _ at'
    obtain ⟨D,V,ad,_,_,aD⟩ := row a aa
    obtain ⟨E,ae,et,_⟩ := ((kr a T).mp at').2.2
    obtain rfl := hf.2 a D E ad ae
    exact et a aD
  exact min V vwf vult fv lt


section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate MinimalLocalCofRow / minimalLocalCofRow_m[𝒞] (δ f a D) in M using I :=
  ⟪∃ θ, rd_entry0_sat_l(a,θ,f) ∧ Q52LocalCofFilter(δ,a,θ,D)⟫
end

theorem minimal_trace_no_unbounded_lower_regular_map
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F U K A f, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ U →
        Maximal_d (ℳ := M) δ U → M.MemberSubset F U →
        (∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V) →
        (∀ V, KetWfFilter (M := M) δ V → Maximal_d (ℳ := M) δ V →
          M.MemberSubset F V → ¬ KetLt (M := M) K V U) →
        M.mem A U → M.IsSetFunctionFromTo J f A δ →
        (∀ a θ, M.PairMember J a θ f → M.IsRegularCardinal J θ ∧
          ∃ r, M.IsCofinality J r a ∧ M.mem ε r ∧ M.mem θ r) →
        (∀ b, M.mem b δ → ∃ B, M.mem B U ∧ M.MemberSubset B A ∧
          ∀ a θ, M.mem a B → M.PairMember J a θ f → M.mem b θ) → False := by
  obtain ⟨b,ob,lb,ext⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,be,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  have le := oe.transitive b be lam lb
  have we := oe.transitive lam le ω rb.2.1
  refine ⟨ε,oe,le,fun δ F U K A f reg εδ read uwf uult extF allK min AU fn hlocal unbounded => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε εδ ω we
  obtain ⟨L,s,τ,ν,ord,_,_,_,all,extensions⟩ := ext δ ε od wd oe be
  have row (a : M.Domain) (aa : M.mem a A) : ∃ D, MinimalLocalCofRow J δ f a D ∧
      KetWfFilter (M := M) δ D ∧ M.mem a D ∧
      ∃ V, M.mem V L ∧ M.MemberSubset D V := by
    obtain ⟨θ,_,aθ⟩ := fn.2.2 a aa
    obtain ⟨rt,r,cf,er,tr⟩ := hlocal a θ aθ
    obtain ⟨D,dr,df,dp,dc,ad⟩ := local_cofinality_filter_complete z hw oe we asc od
      (uwf.1.1 A AU a aa) cf er rt tr
    obtain ⟨U,ul,du⟩ := extensions D df dp dc
    have dWF : KetWfFilter (M := M) δ D := by
      refine ⟨df,dp,fun ξ oξ => (ketReducedWf_iff z).mpr ?_⟩
      intro S sf ne
      obtain ⟨v,vs,min⟩ := (all U ul).2.2 ξ oξ S sf ne
      exact ⟨v,vs,fun g gs ⟨B,bd,br⟩ => min g gs ⟨B,du B bd,br⟩⟩
    exact ⟨D,⟨θ,aθ,dr⟩,dWF,ad,U,ul,du⟩
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ D ∈ K | MinimalLocalCofRow(δ,f,a,D) ∧ a ∈ D ∧ D ∈ K⟫ using J
  case total =>
    intro a aa
    obtain ⟨D,dr,dw,ad,_⟩ := row a aa
    exact ⟨D,dr,ad,(allK D).mpr dw⟩
  case unique =>
    intro a _ D T hD hT
    obtain ⟨θ,aθ,dr⟩ := hD.1
    obtain ⟨θ',aθ',tr⟩ := hT.1
    obtain rfl := fn.1.2 a θ θ' aθ aθ'
    exact z.1.eq_of_same_members D T (fun X => (dr X).trans (tr X).symm)
  apply minimal_extension_blocks_local_table z allK uwf uult min AU hf.1 ord
    (fun V vl => ⟨⟨(all V vl).1.1,(all V vl).1.2.1,
      fun ξ oξ => (ketReducedWf_iff z).mpr ((all V vl).2.2 ξ oξ)⟩,(all V vl).1⟩)
  · intro a aa
    obtain ⟨D,dr,dw,ad,V,vl,dv⟩ := row a aa
    obtain ⟨E,_,ae⟩ := hf.2.2 a aa
    have de : D = E := by
      obtain ⟨θ,aθ,tr⟩ := dr
      obtain ⟨θ',aθ',er⟩ := ((hr a E).mp ae).2.1
      obtain rfl := fn.1.2 a θ θ' aθ aθ'
      exact z.1.eq_of_same_members D E (fun X => (tr X).trans (er X).symm)
    exact ⟨E,V,ae,vl,de ▸ dv,de ▸ ad⟩
  ·
    intro X XF
    obtain ⟨xd,b,bd,C,cc,base⟩ := read X |>.mp XF
    obtain ⟨B,BF,ba,under⟩ := unbounded b bd
    obtain ⟨J₀,jc,jr⟩ := accumulation_club_of_unbounded_cf z hw wd reg cc.1.1 cc.2
    obtain ⟨clubs,_⟩ := trace_filter_contains z wd reg read
    obtain ⟨H,HF,ha,hJ⟩ := uwf.1.2.2.2 B J₀ BF (extF J₀ (clubs J₀ jc))
    refine ⟨H,HF,fun a aa => ba a (ha a aa),fun a aa => ?_⟩
    obtain ⟨D,_,ah⟩ := hf.2.2 a (ba a (ha a aa))
    obtain ⟨θ,aθ,dr⟩ := ((hr a D).mp ah).2.1
    have bθ := under a θ (ha a aa) aθ
    obtain ⟨ad,acc⟩ := (jr a).mp (hJ a aa)
    obtainₛ T,tT := ⟪x ∈ C | x ∈ a⟫
    have tc : Oc_club_d a T := ⟨⟨fun x xt => ((tT x).mp xt).2,fun v va av => by
      have vc := cc.1.2 v (od.transitive a ad v va) ⟨
        av.1.imp (fun x h => ⟨h.1,((tT x).mp h.2).1⟩),
        fun u uv => (av.2 u uv).imp (fun x h => ⟨h.1,h.2.1,((tT x).mp h.2.2).1⟩)⟩
      exact (tT v).mpr ⟨vc,va⟩⟩,
      fun v va => by
        obtain ⟨x,xa,vx,xc⟩ := acc.2 v va
        exact ⟨x,(tT x).mpr ⟨xc,xa⟩,vx⟩⟩
    exact ⟨D,ah,(dr X).mpr ⟨xd,T,tc,fun x xt cfθ => base x ((tT x).mp xt).1 ⟨θ,bθ,cfθ⟩⟩⟩

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
private set_predicate MinimalLocalTailRow / minimalLocalTailRow_m[𝒞] (δ f a D) in M using I :=
  ⟪∃ θ, rd_entry0_sat_l(a,θ,f) ∧ Q52LocalTailFilter(δ,a,θ,D)⟫
end

theorem minimal_trace_no_unbounded_high_local_sup_map
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ ε, M.IsOrdinal ε ∧ M.mem lam ε ∧
      ∀ δ F U K A f, M.IsRegularCardinal J δ → M.mem ε δ →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ U →
        Maximal_d (ℳ := M) δ U → M.MemberSubset F U →
        (∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V) →
        (∀ V, KetWfFilter (M := M) δ V → Maximal_d (ℳ := M) δ V →
          M.MemberSubset F V → ¬ KetLt (M := M) K V U) →
        M.mem A U → M.IsSetFunctionFromTo J f A δ →
        (∀ a θ, M.PairMember J a θ f →
          ∃ r q, M.IsCofinality J r a ∧ M.mem ε r ∧
            M.IsCofinality J q θ ∧ M.mem ε q ∧
            ∀ b, M.mem b θ → ∃ t, M.IsRegularCardinal J t ∧ M.mem b t ∧ M.mem t r) →
        (∀ b, M.mem b δ → ∃ B, M.mem B U ∧ M.MemberSubset B A ∧
          ∀ a θ, M.mem a B → M.PairMember J a θ f → M.mem b θ) → False := by
  obtain ⟨b,ob,lb,ext⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,be,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  have le := oe.transitive b be lam lb
  have we := oe.transitive lam le ω rb.2.1
  refine ⟨ε,oe,le,fun δ F U K A f reg εδ read uwf uult extF allK min AU fn hlocal unbounded => ?_⟩
  have od := reg.1.1
  have wd := od.transitive ε εδ ω we
  obtain ⟨L,s,τ,ν,ord,_,_,_,all,extensions⟩ := ext δ ε od wd oe be
  have row (a : M.Domain) (aa : M.mem a A) : ∃ D, MinimalLocalTailRow J δ f a D ∧
      KetWfFilter (M := M) δ D ∧ M.mem a D ∧
      ∃ V, M.mem V L ∧ M.MemberSubset D V := by
    obtain ⟨θ,_,aθ⟩ := fn.2.2 a aa
    obtain ⟨r,q,cf,er,cs,eq,attain⟩ := hlocal a θ aθ
    obtain ⟨D,dr,df,dp,dc,ad⟩ := local_tail_filter_complete z hw oe we asc od
      (uwf.1.1 A AU a aa) cf er cs eq attain
    obtain ⟨U,ul,du⟩ := extensions D df dp dc
    have dWF : KetWfFilter (M := M) δ D := by
      refine ⟨df,dp,fun ξ oξ => (ketReducedWf_iff z).mpr ?_⟩
      intro S sf ne
      obtain ⟨v,vs,min⟩ := (all U ul).2.2 ξ oξ S sf ne
      exact ⟨v,vs,fun g gs ⟨B,bd,br⟩ => min g gs ⟨B,du B bd,br⟩⟩
    exact ⟨D,⟨θ,aθ,dr⟩,dWF,ad,U,ul,du⟩
  obtainₛ h,hf,hr := ⟪a ∈ A ↦ D ∈ K | MinimalLocalTailRow(δ,f,a,D) ∧ a ∈ D ∧ D ∈ K⟫ using J
  case total =>
    intro a aa
    obtain ⟨D,dr,dw,ad,_⟩ := row a aa
    exact ⟨D,dr,ad,(allK D).mpr dw⟩
  case unique =>
    intro a _ D T hD hT
    obtain ⟨θ,aθ,dr⟩ := hD.1
    obtain ⟨θ',aθ',tr⟩ := hT.1
    obtain rfl := fn.1.2 a θ θ' aθ aθ'
    exact z.1.eq_of_same_members D T (fun X => (dr X).trans (tr X).symm)
  apply minimal_extension_blocks_local_table z allK uwf uult min AU hf.1 ord
    (fun V vl => ⟨⟨(all V vl).1.1,(all V vl).1.2.1,
      fun ξ oξ => (ketReducedWf_iff z).mpr ((all V vl).2.2 ξ oξ)⟩,(all V vl).1⟩)
  · intro a aa
    obtain ⟨D,dr,dw,ad,V,vl,dv⟩ := row a aa
    obtain ⟨E,_,ae⟩ := hf.2.2 a aa
    have de : D = E := by
      obtain ⟨θ,aθ,tr⟩ := dr
      obtain ⟨θ',aθ',er⟩ := ((hr a E).mp ae).2.1
      obtain rfl := fn.1.2 a θ θ' aθ aθ'
      exact z.1.eq_of_same_members D E (fun X => (tr X).trans (er X).symm)
    exact ⟨E,V,ae,vl,de ▸ dv,de ▸ ad⟩
  ·
    intro X XF
    obtain ⟨xd,b,bd,C,cc,base⟩ := read X |>.mp XF
    obtain ⟨B,BF,ba,under⟩ := unbounded b bd
    obtain ⟨J₀,jc,jr⟩ := accumulation_club_of_unbounded_cf z hw wd reg cc.1.1 cc.2
    obtain ⟨clubs,_⟩ := trace_filter_contains z wd reg read
    obtain ⟨H,HF,ha,hJ⟩ := uwf.1.2.2.2 B J₀ BF (extF J₀ (clubs J₀ jc))
    refine ⟨H,HF,fun a aa => ba a (ha a aa),fun a aa => ?_⟩
    obtain ⟨D,_,ah⟩ := hf.2.2 a (ba a (ha a aa))
    obtain ⟨θ,aθ,dr⟩ := ((hr a D).mp ah).2.1
    have bθ := under a θ (ha a aa) aθ
    obtain ⟨ad,acc⟩ := (jr a).mp (hJ a aa)
    obtainₛ T,tT := ⟪x ∈ C | x ∈ a⟫
    have tc : Oc_club_d a T := ⟨⟨fun x xt => ((tT x).mp xt).2,fun v va av => by
      have vc := cc.1.2 v (od.transitive a ad v va) ⟨
        av.1.imp (fun x h => ⟨h.1,((tT x).mp h.2).1⟩),
        fun u uv => (av.2 u uv).imp (fun x h => ⟨h.1,h.2.1,((tT x).mp h.2.2).1⟩)⟩
      exact (tT v).mpr ⟨vc,va⟩⟩,
      fun v va => by
        obtain ⟨x,xa,vx,xc⟩ := acc.2 v va
        exact ⟨x,(tT x).mpr ⟨xc,xa⟩,vx⟩⟩
    exact ⟨D,ah,(dr X).mpr ⟨xd,b,bθ,T,tc,fun x xt tail => base x ((tT x).mp xt).1 tail⟩⟩

#print axioms ketonen_limit_maximal
#print axioms minimal_fullyWf_ultra_extension
#print axioms minimal_extension_blocks_local_table
#print axioms minimal_trace_no_unbounded_lower_regular_map
#print axioms minimal_trace_no_unbounded_high_local_sup_map
end Goldberg.Internal
