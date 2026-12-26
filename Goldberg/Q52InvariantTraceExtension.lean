import Goldberg.Q52InvariantAdmissible

/-! Least-counterexample reflection removes the fixed-embedding
hypothesis from the invariant trace-filter version of Goldberg 4.14.
The exact original trace definition, both cofinality tails and the
ordinary clubs are preserved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

include z in
private theorem layerLeast_bounded {p : M.Domain → Prop} {a : M.Domain}
    (oa : M.IsOrdinal a) (pa : p a)
    (sep : ∀ u, ∃ S, ∀ x, M.mem x S ↔ M.mem x u ∧ p x) :
    ∃ b, p b ∧ ∀ x, M.mem x b → ¬ p x := by
  obtainₛ u,hu := ⟪succₛ(a)⟫
  have ou := KP.successor_isOrdinal (ZF.modelsKP z) oa hu
  obtain ⟨S,hS⟩ := sep u
  obtain ⟨b,hb,min⟩ := ou.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨a,(hS a).mpr ⟨hu.predecessor_mem,pa⟩⟩
  obtain ⟨bu,pb⟩ := (hS b).mp hb
  refine ⟨b,pb,fun x xb px => ?_⟩
  rcases min x ((hS x).mpr ⟨ou.transitive b bu x xb,px⟩) with eq | bx
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ xb)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((ou.mem bu).transitive x xb b bx)

include z in
private theorem layerMinima_equal {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e | ab | ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

include z in
private theorem layer_pack_parameters (w : M.Domain) (xs : List M.Domain) :
    ∃ p, ∀ H, M.TransitiveSet H → M.mem p H → ∀ x ∈ xs, M.mem x H := by
  induction xs with
  | nil => exact ⟨w,fun _ _ _ _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtainₛ t,ht := ⟪{x,p}⟫
    refine ⟨t,fun H tr tH y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact tr t tH y ((ht y).mpr (.inl rfl))
    · exact hp H tr (tr t tH p ((ht p).mpr (.inr rfl))) y h



theorem least_bad_trace_exists {ω : M.Domain} (h : ∃ l e m d, Q52BadTraceExtension J ω l e m d) :
    ∃ l e m d, Q52LeastBadTraceExtension J ω l e m d := by
  obtain ⟨l₀,e₀,m₀,d₀,h₀⟩ := h
  obtain ⟨l,⟨e₁,m₁,d₁,h₁⟩,ml⟩ := layerLeast_bounded z h₀.1.1.1
    (show ∃ e m d, Q52BadTraceExtension J ω l₀ e m d from ⟨e₀,m₀,d₀,h₀⟩) (fun u => by
      obtainₛ S,hS := ⟪l ∈ u | ∃ e m d, Q52BadTraceExtension(ω,l,e,m,d)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨e,⟨m₂,d₂,h₂⟩,me⟩ := layerLeast_bounded z h₁.1.2.1
    (show ∃ m d, Q52BadTraceExtension J ω l e₁ m d from ⟨m₁,d₁,h₁⟩) (fun u => by
      obtainₛ S,hS := ⟪e ∈ u | ∃ m d, Q52BadTraceExtension(ω,l,e,m,d)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨m,⟨d₃,h₃⟩,mm⟩ := layerLeast_bounded z h₂.1.2.2.2.2.1
    (show ∃ d, Q52BadTraceExtension J ω l e m₂ d from ⟨d₂,h₂⟩) (fun u => by
      obtainₛ S,hS := ⟪m ∈ u | ∃ d, Q52BadTraceExtension(ω,l,e,m,d)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨d,hd,md⟩ := layerLeast_bounded z h₃.2.1 h₃ (fun u => by
    obtainₛ S,hS := ⟪d ∈ u | Q52BadTraceExtension(ω,l,e,m,d)⟫ using J
    exact ⟨S,hS⟩)
  exact ⟨l,e,m,d,hd,ml,me,mm,md⟩

theorem least_bad_trace_unique {ω l e m d L E M' D : M.Domain}
    (h : Q52LeastBadTraceExtension J ω l e m d)
    (t : Q52LeastBadTraceExtension J ω L E M' D) :
    l = L ∧ e = E ∧ m = M' ∧ d = D := by
  obtain ⟨h,ml,me,mm,md⟩ := h
  obtain ⟨t,mL,mE,mM,mD⟩ := t
  obtain rfl := layerMinima_equal z h.1.1.1 t.1.1.1 ⟨e,m,d,h⟩ ⟨E,M',D,t⟩ ml mL
  obtain rfl := layerMinima_equal z h.1.2.1 t.1.2.1 ⟨m,d,h⟩ ⟨M',D,t⟩ me mE
  obtain rfl := layerMinima_equal z h.1.2.2.2.2.1 t.1.2.2.2.2.1 ⟨d,h⟩ ⟨D,t⟩ mm mM
  exact ⟨rfl,rfl,rfl,layerMinima_equal z h.2.1 t.2.1 h t md mD⟩

/-- There is no bad trace extension at any admissible pair of
completeness cutoffs. The proof constructs G, reflects a genuine
higher map fixing the least bad carrier and the definable least
inner rank, obtains its saturation, and selects a common atom.
No unproved filter extension theorem is invoked. -/
theorem no_bad_trace_extension {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ ∃ l e m d, Q52BadTraceExtension J ω l e m d := by
  intro h
  obtain ⟨lam,ε,μ,δ,least⟩ := least_bad_trace_exists z h
  have bad := least.1
  obtain ⟨ad,od,μδ,F,fread,fwf,fc,no⟩ := bad
  obtain ⟨rb,oe,lε,compat,om,εμ,θ,Z,K,PZ,lθ,rZ,zne,kz,collect,pZ,small⟩ := ad
  obtain ⟨α,V,arank⟩ := least_inner_trace_rank_exists z (ω := ω) od
  obtain ⟨lv,rV,ωV,δV,traceRef,ξ,ξV,oξ,test⟩ := arank.1
  obtainₛ P,pP := ⟪𝒫(δ)⟫
  have pv := v_power_mem_l J rV lv δV pP
  have FV := v_subset_mem_l J rV pv (fun A af => (pP A).mpr (fwf.1.1 A af))
  obtain ⟨E,eread⟩ := fixed_rank_map_set_exists z ω V δ
  have maps (j : M.Domain) (je : M.mem j E) :
      ∃ c R, Smem_d J c V R ∧ Smap_d J ω c c V V j ∧ Rd_entry_d δ δ j ∧ Rd_entry_d F F j := by
    obtain ⟨c,R,s,m,d⟩ := (eread j).mp je
    exact ⟨c,R,s,m,d,exact_trace_fixed_reflected z hw rV s m d FV fread ((traceReflects_iff z).mp traceRef)⟩
  have we := oe.transitive lam lε ω rb.2.1
  obtain ⟨G,gread,gf,gp,gc,gcompat⟩ := invariant_image_filter_exists_complete z hw rV lv
    od om oξ ξV ((q52WFTest_iff z).mp test) fwf ((q52OrdComplete_iff z).mp fc)
    pZ (fun ⟨j,ji⟩ => small ⟨j,(co_inj0_iff_l (ZF.modelsKP z)).mpr ji⟩)
    oe we rZ lθ kz maps ((q52CollectorAt_iff z).mp collect)
  let ps : List M.Domain := [lam,ε,μ,δ,α,V,E,Z,G]
  obtain ⟨p,hp⟩ := layer_pack_parameters z ω ps
  let qs : Lr_formula := ⟨4,satFormula,by decide⟩
  let qm : Lr_formula := ⟨3,smemFormula,by decide⟩
  let qr : Lr_formula := ⟨2,rankFormula,by decide⟩
  let qE : Lr_formula := ⟨4,q52FixedMapSetFormula,by decide⟩
  let qG : Lr_formula := ⟨4,q52ImageFilterFormula,by decide⟩
  have badClosed : q52LeastBadTraceFormula.FreeClosed :=
    q52LeastBadTraceExtension_m_freeClosed kpair_convention_l (.bound 0) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) rfl rfl rfl rfl rfl
  let qb : Lr_formula := ⟨5,q52LeastBadTraceFormula,badClosed⟩
  have rankClosed : q52LeastInnerRankFormula.FreeClosed :=
    q52LeastInnerRank_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      rfl rfl rfl rfl
  let qa : Lr_formula := ⟨4,q52LeastInnerRankFormula,rankClosed⟩
  obtain ⟨β,H,rH,lH,pH,ref⟩ := ZF.lr_finite_l J z [qs,qm,qr,qE,qG,qb,qa] p
  have tr := v_transitive_l J rH
  have loc := hp H tr pH
  have lamH : M.mem lam H := loc lam (by simp [ps])
  have eH : M.mem ε H := loc ε (by simp [ps])
  have mH : M.mem μ H := loc μ (by simp [ps])
  have dH : M.mem δ H := loc δ (by simp [ps])
  have aH : M.mem α H := loc α (by simp [ps])
  have VH : M.mem V H := loc V (by simp [ps])
  have EH : M.mem E H := loc E (by simp [ps])
  have ZH : M.mem Z H := loc Z (by simp [ps])
  have GH : M.mem G H := loc G (by simp [ps])
  have lb := ZF.v_ordinal_height_l z rH rb.1 lamH
  obtain ⟨c,R,i,k,k',src,map,ωk,kl,crit,moved,ok,fixed⟩ := rb.2.2 ω rb.2.1 β H lb rH
  have klim := critical_limit z hw tr src map ok ⟨ω,ωk⟩ crit moved fixed
  have ωe := fixed ω ωk
  obtain ⟨lam',_,le⟩ := map.1.1.2.2 lam lamH
  obtain ⟨ε',_,ee⟩ := map.1.1.2.2 ε eH
  obtain ⟨μ',_,me⟩ := map.1.1.2.2 μ mH
  obtain ⟨δ',_,de⟩ := map.1.1.2.2 δ dH
  let env (l e m d : M.Domain) : Env M 5 :=
    ⟨Fin.cases ω (Fin.cases l (Fin.cases e (Fin.cases m (fun _ => d)))),fun _ => ω⟩
  have move := graph_reflected_transfer z hw tr src map q52LeastBadTraceFormula badClosed (ref qb (by simp))
    (env lam ε μ δ) (env lam' ε' μ' δ')
    (Fin.cases ωe (Fin.cases le (Fin.cases ee (Fin.cases me (fun _ => de)))))
  rw [q52LeastBadTraceExtension_sat_l J z.1,q52LeastBadTraceExtension_sat_l J z.1] at move
  obtain ⟨_,_,_,eqδ⟩ := least_bad_trace_unique z least (move.mp least)
  have dfix : Rd_entry_d δ δ i := eqδ.symm ▸ de
  obtain ⟨α',_,ae⟩ := map.1.1.2.2 α aH
  obtain ⟨V',_,ve⟩ := map.1.1.2.2 V VH
  have amove := graph_reflected_transfer z hw tr src map q52LeastInnerRankFormula rankClosed (ref qa (by simp))
    (quadruple M ω δ α V) (quadruple M ω δ α' V')
    (Fin.cases ωe (Fin.cases dfix (Fin.cases ae (Fin.cases ve (fun i => Fin.elim0 i)))))
  rw [q52LeastInnerRank_sat_l J z.1,q52LeastInnerRank_sat_l J z.1] at amove
  obtain ⟨eqa,_⟩ := least_inner_trace_rank_unique z arank (amove.mp arank)
  have afix : Rd_entry_d α α i := eqa.symm ▸ ae
  have sat := invariant_image_filter_derived_saturation z hw rV lv ωV δV rH lH
    (ZF.v_ordinal_height_l z rH lv.1 aH) src map crit moved klim ωk fixed afix dfix EH ZH GH
    (zne.imp fun x h => h.1) eread gread (ref qs (by simp)) (ref qm (by simp))
    (ref qr (by simp)) (ref qE (by simp)) (ref qG (by simp))
  have fε : OrdComplete z ε F := fun γ f γε ff => (q52OrdComplete_iff z).mp fc γ f
    (om.transitive ε εμ γ γε) ff
  obtain ⟨U,uw,uu,uc,fu,_⟩ := compat δ k F G od
    (od.transitive μ μδ ω (om.transitive ε εμ ω we)) kl fwf.1 ((q52OrdComplete_iff z).mpr fε)
    gf gp ((q52OrdComplete_iff z).mpr gc) ((q52SaturationCode_iff z).mpr sat) gcompat
  exact no ⟨U,uw,uu,uc,fu⟩

#print axioms no_bad_trace_extension

/-- Admissible completeness cutoffs exist above every prescribed
ordinal. First choose the verified saturated-compatibility bound,
then one wellordered-collection bound, then a source rank containing
the collecting set, and finally an almost-supercompact μ above its
powerset Hartogs number. -/
theorem invariant_admissible_unbounded_of_rankBerkeley
    {ω lam target : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (ot : M.IsOrdinal target) :
    ∃ ε μ, M.mem target ε ∧ Q52InvariantAdmissible J ω lam ε μ ∧
      AlmostSupercompactLimit z ω μ ∧
      (∀ δ F, M.IsRegularCardinal J δ → M.mem μ δ →
        IsFilter_d (ℳ := M) δ F → Proper_d F →
        Q52ExactTraceFilter J δ F → KetWfFilter (M := M) δ F) := by
  obtain ⟨b₀,ob₀,lb₀,compatible⟩ := saturated_compatible_filters_extension_of_rankBerkeley z hw rb
  obtainₛ B,pB := ⟪{target,b₀}⟫
  obtain ⟨ε,oe,lε,upper⟩ := ordinal_member_bound z rb.1 B
  have te := upper target ((pB target).mpr (.inl rfl)) ot
  have b₀e := upper b₀ ((pB b₀).mpr (.inr rfl)) ob₀
  have comp := q52CompatibleAt_of_verified z oe (fun δ k F G od wd kl ff fc gf gp gc sat compat =>
    compatible δ ε k F G od wd oe b₀e kl ff fc gf gp gc sat compat)
  obtain ⟨η,A,K,_,_,eη,lη,rA,pK,_,collect⟩ := wellordered_collection_of_rankBerkeley z hw rb oe
  obtain ⟨θ,ηθ,rθ⟩ := unbounded_regulars_of_rankBerkeley z hw rb η lη.1
  have lθ := rθ.isLimitOrdinal
  obtain ⟨Z,rZ⟩ := ZF.v_exists_l J z rθ.1.1
  have az := ZF.v_mem_l J z rA rZ ηθ
  have kz : M.MemberSubset K Z := fun T tk => v_subset_mem_l J rZ az ((pK T).mp tk)
  have wε := oe.transitive lam lε ω rb.2.1
  have wθ := lθ.1.transitive η ηθ ω (lη.1.transitive ε eη ω wε)
  have zne : ∃ x, M.mem x Z ∧ ¬ False := ⟨ω,ZF.v_ordinal_mem_l J z rZ wθ,id⟩
  obtainₛ PZ,pZ := ⟪𝒫(Z)⟫
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber z J PZ
  obtain ⟨b₁,ob₁,_,full⟩ := trace_filter_full_extension_of_rankBerkeley z hw rb
  obtainₛ C,cC := ⟪{h,b₁}⟫
  obtain ⟨c,oc,εc,up⟩ := ordinal_member_bound z oe C
  have hc := up h ((cC h).mpr (.inl rfl)) hh.1
  have b₁c := up b₁ ((cC b₁).mpr (.inr rfl)) ob₁
  obtain ⟨μ,cμ,om,asc⟩ := asc_unbounded_of_ordinary z hw rb oc
  have εμ := om.transitive c cμ ε εc
  have hμ := om.transitive c cμ h hc
  have no : ¬ ∃ g, Co_inj0_d μ PZ g := by
    rintro ⟨g,gi⟩
    obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection z J (om.transitive h hμ)
    exact hh.not_cardinalLessOrEqual (ZF.modelsKP z)
      (ZF.exists_compositionInjection z J fi ((co_inj0_iff_l (ZF.modelsKP z)).mp gi))
  have collection : Q52CollectorAt (M := M) ε K :=
    (q52CollectorAt_iff z).mpr (fun H f ff pos => by
      obtain ⟨S,inj,hit,_⟩ := collect H f ff pos
      exact ⟨S,inj,hit⟩)
  refine ⟨ε,μ,te,⟨rb,oe,lε,comp,om,εμ,θ,Z,K,PZ,lθ,rZ,zne,kz,collection,pZ,no⟩,asc,?_⟩
  intro δ F reg μδ fil proper read
  have b₁δ := reg.1.1.transitive μ μδ b₁ (om.transitive c cμ b₁ b₁c)
  obtain ⟨U,ν,_,u,_,wf,fu,_,_⟩ := full δ F reg b₁δ fil proper read
  refine ⟨fil,proper,fun ξ oξ => (ketReducedWf_iff z).mpr ?_⟩
  intro S sf ne
  obtain ⟨f,fs,min⟩ := wf ξ oξ S sf ne
  exact ⟨f,fs,fun g gs ⟨A,af,ar⟩ => min g gs ⟨A,fu A af,ar⟩⟩

/-- The invariant trace-specific strengthening of 4.14: for any
requested completeness bound there are uniform higher cutoffs so
every sufficiently high regular ordinal with a proper exact trace
filter has an actual fully well-founded extension of at least that
completeness, on the same carrier, preserving all ordinary clubs
and all cofinality tails. No weak Mahlo or normality is asserted. -/
theorem trace_arbitrarily_high_complete_extension_of_rankBerkeley
    {ω lam target : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (ot : M.IsOrdinal target) :
    ∃ ε μ, M.IsOrdinal ε ∧ M.IsOrdinal μ ∧ M.mem target ε ∧ M.mem lam ε ∧ M.mem ε μ ∧
      ∀ δ F, M.IsRegularCardinal J δ → M.mem μ δ →
        IsFilter_d (ℳ := M) δ F → Proper_d F → Q52ExactTraceFilter J δ F →
        ∃ U, Maximal_d (ℳ := M) δ U ∧ OrdComplete z ε U ∧
          (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U) ∧
          M.MemberSubset F U ∧ (∀ C, Oc_club_d δ C → M.mem C U) ∧
          ∀ b, M.mem b δ → ∃ T, M.mem T U ∧
            ∀ a, M.mem a T ↔ M.mem a δ ∧ Q52TraceTail J b a := by
  obtain ⟨ε,μ,te,ad,asc,full⟩ := invariant_admissible_unbounded_of_rankBerkeley z hw rb ot
  have oe := ad.2.1
  have lε := ad.2.2.1
  have om := ad.2.2.2.2.1
  have εμ := ad.2.2.2.2.2.1
  have wμ := om.transitive ε εμ ω (oe.transitive lam lε ω rb.2.1)
  refine ⟨ε,μ,oe,om,te,lε,εμ,fun δ F reg μδ fil proper read => ?_⟩
  have wf := full δ F reg μδ fil proper read
  have cμ := trace_filter_complete_at_asc z hw om wμ asc reg μδ read
  have existsU : ∃ U, KetWfFilter (M := M) δ U ∧ KetMaximal (M := M) δ U ∧
      Q52OrdComplete (M := M) ε U ∧ M.MemberSubset F U := by
    apply Classical.byContradiction
    intro no
    exact no_bad_trace_extension z hw ⟨lam,ε,μ,δ,ad,reg.1.1,μδ,F,read,wf,
      (q52OrdComplete_iff z).mpr cμ,no⟩
  obtain ⟨U,uw,u,uc,fu⟩ := existsU
  obtain ⟨clubs,tails⟩ := trace_filter_contains z (reg.1.1.transitive μ μδ ω wμ) reg read
  exact ⟨U,u,(q52OrdComplete_iff z).mp uc,fun ξ oξ => (ketReducedWf_iff z).mp (uw.2.2 ξ oξ),
    fu,fun C cc => fu C (clubs C cc),fun b bd => by
      obtain ⟨T,tf,tr⟩ := tails b bd
      exact ⟨T,fu T tf,tr⟩⟩

#print axioms invariant_admissible_unbounded_of_rankBerkeley
#print axioms trace_arbitrarily_high_complete_extension_of_rankBerkeley
end Goldberg.Internal
