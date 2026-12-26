import Goldberg.Q52EmbeddingAntichains

/-! Goldberg 4.7(2), removing the fixed-parameter hypotheses on the
actual bounded application sequence. The least counterexample tuple
is fixed by a high reflecting rank-Berkeley embedding. Canonical
Ketonen rank data and a bounded limit rank containing the entire
ultrafilter space are fixed by uniqueness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

theorem ordinary_rankBerkeley_infinite_cardinal {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    M.IsInfiniteCardinal J ω lam := by
  refine ⟨⟨rb.1,fun γ γl eq => ?_⟩,ZF.exists_inclusionInjection z J (rb.1.transitive ω rb.2.1)⟩
  obtain ⟨α,V,hv,lim,lV,_,_,_⟩ := limit_rank_for_parameters z
    (A:=lam) (ρ:=lam) (lam:=lam) (ζ:=lam)
  have la := ZF.v_ordinal_height_l z hv rb.1 lV
  obtain ⟨c,R,j,k,k',src,map,γk,kl,crit,moved,ok,fixed⟩ := rb.2.2 γ γl α V la hv
  have cf := critical_regular z hw hv lim src map ok ⟨γ,γk⟩ crit moved fixed
  have kcard := (cf.isRegularCardinal z J).isCardinal
  obtain ⟨g,gg⟩ := eq.symm z J
  obtain ⟨inc,incf⟩ := ZF.exists_inclusionInjection z J (rb.1.transitive k kl)
  obtain ⟨inc',inc'f⟩ := ZF.exists_inclusionInjection z J (ok.transitive γ γk)
  have eq' := ZF.equinumerous_of_cardinalLessOrEqual z J ⟨inc',inc'f⟩
    (ZF.exists_compositionInjection z J incf gg.1)
  exact kcard.2 γ γk eq'

set_predicate AppHeight / appHeight_m (lam δ η θ) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(θ) ∧ lam ∈ θ ∧ δ ∈ θ ∧ η ∈ θ ∧
    ∀ t ∈ θ, ¬ (Formula.satisfies_isLimitOrdinal_iff(t) ∧ lam ∈ t ∧ δ ∈ t ∧ η ∈ t)⟫

include z in
theorem appHeight_exists {lam δ η : M.Domain} (ol : M.IsOrdinal lam) (od : M.IsOrdinal δ)
    (oη : M.IsOrdinal η) : ∃ θ, AppHeight (M := M) lam δ η θ := by
  obtain ⟨α,V,hv,lim,lV,dV,eV,_⟩ := limit_rank_for_parameters z
    (A:=lam) (ρ:=δ) (lam:=η) (ζ:=η)
  have la := ZF.v_ordinal_height_l z hv ol lV
  have da := ZF.v_ordinal_height_l z hv od dV
  have ea := ZF.v_ordinal_height_l z hv oη eV
  obtainₛ u,hu := ⟪succₛ(α)⟫
  have ou := KP.successor_isOrdinal (ZF.modelsKP z) lim.1 hu
  obtainₛ D,hD := ⟪t ∈ u | Formula.satisfies_isLimitOrdinal_iff(t) ∧
    lam ∈ t ∧ δ ∈ t ∧ η ∈ t⟫ using J
  obtain ⟨θ,θD,min⟩ := ou.least_eq_l z.1 (fun t ht => ((hD t).mp ht).1)
    ⟨α,(hD α).mpr ⟨hu.predecessor_mem,lim,la,da,ea⟩⟩
  obtain ⟨θu,θl,lθ,dθ,eθ⟩ := (hD θ).mp θD
  refine ⟨θ,θl,lθ,dθ,eθ,fun t tθ h => ?_⟩
  have tD := (hD t).mpr ⟨ou.transitive θ θu t tθ,h⟩
  rcases min t tD with eq | θt
  · exact KP.mem_irrefl_d (ZF.modelsKP z) θ (eq.symm ▸ tθ)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) θ (θl.1.transitive t tθ θ θt)

include z in
theorem appHeight_unique {lam δ η θ θ' : M.Domain}
    (a : AppHeight (M := M) lam δ η θ) (b : AppHeight (M := M) lam δ η θ') : θ=θ' := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) a.1.1 b.1.1 with eq | lt | gt
  · exact eq
  · exact (b.2.2.2.2 θ lt ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩).elim
  · exact (a.2.2.2.2 θ' gt ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1⟩).elim

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate AppAntiBad / appAntiBad_m[𝒞] (ω lam δ) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ Formula.satisfies_isOrdinal_iff(δ) ∧
    ∃ A R, KetEmbeddingAntichain(ω,δ,A) ∧
      Formula.satisfies_isSetCodedWellOrder_iff(R,A) ∧
      ¬ Formula.satisfies_cardinalLessOrEqual_iff(A,lam)⟫

set_predicate AppLeastAntiBad / appLeastAntiBad_m[𝒞] (ω lam δ) in M using I :=
  ⟪AppAntiBad(ω,lam,δ) ∧
    (∀ l ∈ lam, ¬ ∃ d, AppAntiBad(ω,l,d)) ∧ ∀ d ∈ δ, ¬ AppAntiBad(ω,lam,d)⟫

set_predicate AppRankRange / appRankRange_m[𝒞] (η r) in M using I :=
  ⟪Formula.satisfies_isRange_iff(η,r)⟫
end

include z in
private theorem antiLeast_bounded {p : M.Domain → Prop} {a : M.Domain}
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

theorem appLeastAntiBad_exists {ω : M.Domain} (h : ∃ l d, AppAntiBad J ω l d) :
    ∃ l d, AppLeastAntiBad J ω l d := by
  obtain ⟨l₀,d₀,h₀⟩ := h
  obtain ⟨l,⟨d₁,h₁⟩,ml⟩ := antiLeast_bounded z h₀.1.1
    (show ∃ d, AppAntiBad J ω l₀ d from ⟨d₀,h₀⟩) (fun u => by
      obtainₛ S,hS := ⟪l ∈ u | ∃ d, AppAntiBad(ω,l,d)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨d,h₂,md⟩ := antiLeast_bounded z h₁.2.1 h₁ (fun u => by
    obtainₛ S,hS := ⟪d ∈ u | AppAntiBad(ω,l,d)⟫ using J
    exact ⟨S,hS⟩)
  exact ⟨l,d,h₂,ml,md⟩

include z in
theorem appLeastAntiBad_unique {ω l d L D : M.Domain}
    (h : AppLeastAntiBad J ω l d) (t : AppLeastAntiBad J ω L D) : l=L ∧ d=D := by
  have eqL : l=L := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) h.1.1.1 t.1.1.1 with eq | lt | gt
    · exact eq
    · exact (t.2.1 l lt ⟨d,h.1⟩).elim
    · exact (h.2.1 L gt ⟨D,t.1⟩).elim
  subst L
  have eqD : d=D := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) h.1.2.1 t.1.2.1 with eq | lt | gt
    · exact eq
    · exact (t.2.2 d lt h.1).elim
    · exact (h.2.2 D gt t.1).elim
  exact ⟨rfl,eqD⟩

include z in
private theorem anti_pack (w : M.Domain) (xs : List M.Domain) :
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

noncomputable abbrev appLeastAntiBadFormula : Formula 1 3 :=
  appLeastAntiBad_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
noncomputable abbrev appHeightFormula : Formula 1 4 :=
  appHeight_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
noncomputable abbrev appRankRangeFormula : Formula 1 2 :=
  appRankRange_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)

#print axioms ordinary_rankBerkeley_infinite_cardinal
#print axioms appHeight_exists
#print axioms appLeastAntiBad_exists

/-- Restrict a high reflected self-map to a named fixed set,
constructing the actual fixed membership-model code and graph. -/
theorem app_fixed_set_restriction
    {ω α V c R j X C : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ωfix : Rd_entry_d ω ω j) (Xfix : Rd_entry_d X X j)
    (xne : ∃ x, M.mem x X) (codes : Scode_d J ω C)
    (codefix : ∀ a, M.mem a C → Rd_entry_d a a j)
    (rs : Lr_reflect_d satFormula V) (rm : Lr_reflect_d smemFormula V) :
    ∃ cX RX f, Smem_d J cX X RX ∧ Smap_d J ω cX cX X X f ∧
      Rd_entry_d cX cX j ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Rd_entry_d x y j := by
  have tr := v_transitive_l J hv
  obtain ⟨cX,RX,cV,RV,sx⟩ := smem_inside_limit z hv lim
    (map.1.1.input_mem_of_pairMember Xfix) xne
  obtain ⟨cY,_,ce⟩ := map.1.1.2.2 cX cV
  obtain ⟨RY,_,re⟩ := map.1.1.2.2 RX RV
  have move := graph_reflected_transfer z hw tr src map smemFormula (by decide) rm
    (triple M cX X RX) (triple M cY X RY)
    (Fin.cases ce (Fin.cases Xfix (Fin.cases re (fun i => Fin.elim0 i))))
  rw [smem_sat_l J,smem_sat_l J] at move
  obtain ⟨eqc,eqr⟩ := smem_unique_l J z.1 (move.mp sx) sx
  have cfix : Rd_entry_d cX cX j := eqc ▸ ce
  obtain ⟨f,fmap,read⟩ := restrict_of_reflected_satisfaction z hw hv lim src map
    ωfix Xfix cfix codes codefix rs
  exact ⟨cX,RX,f,sx,fmap,cfix,read⟩

/-- No actual least counterexample to Goldberg 4.7(2) exists.
The only initial parameters treated as fixed are the least ordinal
tuple defining the obstruction; the entire rank frame is proved
fixed by absolute uniqueness, then propagated by native recursion. -/
theorem no_embedding_antichain_bad {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ ∃ lam δ, AppAntiBad J ω lam δ := by
  intro bad
  obtain ⟨lam,δ,least⟩ := appLeastAntiBad_exists z bad
  obtain ⟨rb,od,A,rA,anti,awo,no⟩ := least.1
  have inf := ordinary_rankBerkeley_infinite_cardinal z hw rb
  obtain ⟨K,rel,η,r,allK,read,wf,oη,rf,onto,wr⟩ := ketonen_rank_graph z od
  have data : KetRankData J δ K rel r := ⟨allK,read,wr⟩
  have ran : AppRankRange J η r := fun a => ⟨fun aη => by
    obtain ⟨U,_,Ua⟩ := onto a aη
    exact ⟨U,Ua⟩,fun ⟨U,Ua⟩ => rf.output_mem_of_pairMember Ua⟩
  obtain ⟨θ,ht⟩ := appHeight_exists z rb.1 od oη
  obtain ⟨θl,lθ,dθ,eθ,hmin⟩ := ht
  have ht' : AppHeight (M := M) lam δ η θ := ⟨θl,lθ,dθ,eθ,hmin⟩
  obtain ⟨W,rw⟩ := ZF.v_exists_l J z θl.1
  have δW := ZF.v_ordinal_mem_l J z rw dθ
  have ωW := ZF.v_ordinal_mem_l J z rw (θl.1.transitive lam lθ ω rb.2.1)
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  have PW := v_power_mem_l J rw θl δW pow
  obtainₛ PP,hPP := ⟪𝒫(P)⟫
  have PPW := v_power_mem_l J rw θl PW hPP
  have KPsub : M.MemberSubset K PP := fun U UK =>
    (hPP U).mpr (fun B BU => (pow B).mpr (((allK U).mp UK).1.1 B BU))
  have KW := v_subset_mem_l J rw PPW KPsub
  have AW := v_subset_mem_l J rw KW (fun U UA => (allK U).mpr (anti.1 U UA).1)
  obtain ⟨ξ,oξ,_,test⟩ := uniform_reduced_wellfounded_test_bound z od
  let ps : List M.Domain := [lam,δ,A,rA,K,rel,η,r,θ,W,P,ξ]
  obtain ⟨p,hp⟩ := anti_pack z ω ps
  let qs : Lr_formula := ⟨4,satFormula,by decide⟩
  let qm : Lr_formula := ⟨3,smemFormula,by decide⟩
  let qr : Lr_formula := ⟨2,rankFormula,by decide⟩
  let qb : Lr_formula := ⟨3,appLeastAntiBadFormula,by decide⟩
  let qd : Lr_formula := ⟨4,ketRankDataFormula,by decide⟩
  let qg : Lr_formula := ⟨2,appRankRangeFormula,by decide⟩
  let qt : Lr_formula := ⟨4,appHeightFormula,by decide⟩
  let qa : Lr_formula := ⟨3,ketEmbeddingAntichainFormula,by decide⟩
  let qu : Lr_formula := ⟨2,ketMaximalFormula,by decide⟩
  let qf : Lr_formula := ⟨9,appAntichainFrameFormula,by decide⟩
  obtain ⟨α,V,hv,lim,pV,ref⟩ := ZF.lr_finite_l J z [qs,qm,qr,qb,qd,qg,qt,qa,qu,qf] p
  have tr := v_transitive_l J hv
  have loc := hp V tr pV
  have lamV : M.mem lam V := loc lam (by simp [ps])
  have δV : M.mem δ V := loc δ (by simp [ps])
  have KV : M.mem K V := loc K (by simp [ps])
  have relV : M.mem rel V := loc rel (by simp [ps])
  have ηV : M.mem η V := loc η (by simp [ps])
  have rV : M.mem r V := loc r (by simp [ps])
  have θV : M.mem θ V := loc θ (by simp [ps])
  have WV : M.mem W V := loc W (by simp [ps])
  have PV : M.mem P V := loc P (by simp [ps])
  have ξV : M.mem ξ V := loc ξ (by simp [ps])
  have la := ZF.v_ordinal_height_l z hv rb.1 lamV
  obtain ⟨c,R,j,k,k',src,map,wk,kl,crit,moved,ok,fixed⟩ := rb.2.2 ω rb.2.1 α V la hv
  have ωfix := fixed ω wk
  obtain ⟨l',_,le⟩ := map.1.1.2.2 lam lamV
  obtain ⟨d',_,de⟩ := map.1.1.2.2 δ δV
  have preserveBad := graph_reflected_transfer z hw tr src map appLeastAntiBadFormula (by decide) (ref qb (by simp))
    (triple M ω lam δ) (triple M ω l' d')
    (Fin.cases ωfix (Fin.cases le (Fin.cases de (fun i => Fin.elim0 i))))
  rw [appLeastAntiBad_sat_l J z.1,appLeastAntiBad_sat_l J z.1] at preserveBad
  obtain ⟨el,ed⟩ := appLeastAntiBad_unique z least (preserveBad.mp least)
  have lamfix : Rd_entry_d lam lam j := el.symm ▸ le
  have δfix : Rd_entry_d δ δ j := ed.symm ▸ de
  have k'l : M.mem k' lam := (map.member_l J z hw src src crit lamfix).mp kl
  obtain ⟨K',_,Ke⟩ := map.1.1.2.2 K KV
  obtain ⟨rel',_,re⟩ := map.1.1.2.2 rel relV
  obtain ⟨r',_,Re⟩ := map.1.1.2.2 r rV
  have preserveData := graph_reflected_transfer z hw tr src map ketRankDataFormula (by decide) (ref qd (by simp))
    (quadruple M δ K rel r) (quadruple M δ K' rel' r')
    (Fin.cases δfix (Fin.cases Ke (Fin.cases re (Fin.cases Re (fun i => Fin.elim0 i)))))
  rw [ketRankData_sat_l J z.1,ketRankData_sat_l J z.1] at preserveData
  obtain ⟨eK,er⟩ := ketonen_rank_data_unique z od data (preserveData.mp data)
  have Kfix : Rd_entry_d K K j := eK.symm ▸ Ke
  have rfix : Rd_entry_d r r j := er.symm ▸ Re
  obtain ⟨η',_,ηe⟩ := map.1.1.2.2 η ηV
  let env₂ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have preserveRange := graph_reflected_transfer z hw tr src map appRankRangeFormula (by decide) (ref qg (by simp))
    (env₂ η r) (env₂ η' r) (Fin.cases ηe (Fin.cases rfix (fun i => Fin.elim0 i)))
  rw [appRankRange_sat_l J,appRankRange_sat_l J] at preserveRange
  have eqη := z.1.eq_of_same_members η η' (fun a => (ran a).trans (((preserveRange.mp ran) a).symm))
  have ηfix : Rd_entry_d η η j := eqη.symm ▸ ηe
  obtain ⟨θ',_,θe⟩ := map.1.1.2.2 θ θV
  have preserveHeight := graph_reflected_transfer z hw tr src map appHeightFormula (by decide) (ref qt (by simp))
    (quadruple M lam δ η θ) (quadruple M lam δ η θ')
    (Fin.cases lamfix (Fin.cases δfix (Fin.cases ηfix (Fin.cases θe (fun i => Fin.elim0 i)))))
  rw [appHeight_sat_l,appHeight_sat_l] at preserveHeight
  have θfix : Rd_entry_d θ θ j := (appHeight_unique z ht' (preserveHeight.mp ht')).symm ▸ θe
  obtain ⟨W',_,We⟩ := map.1.1.2.2 W WV
  have preserveRank := graph_reflected_transfer z hw tr src map rankFormula (by decide) (ref qr (by simp))
    (env₂ θ W) (env₂ θ W') (Fin.cases θfix (Fin.cases We (fun i => Fin.elim0 i)))
  rw [v_sat_l J z.1,v_sat_l J z.1] at preserveRank
  have Wfix : Rd_entry_d W W j := (ZF.v_unique_l J z (preserveRank.mp rw) rw) ▸ We
  obtain ⟨P',_,Pe⟩ := map.1.1.2.2 P PV
  have pRelative : ∀ X, M.mem X P ↔ M.mem X V ∧ M.MemberSubset X δ := fun X => (pow X).trans
    ⟨fun h => ⟨v_subset_mem_l J hv δV h,h⟩,And.right⟩
  have pImage := map.power_l z hw tr tr src src δfix Pe pRelative
  have pow' : M.IsPowerSetOf P' δ := fun X => (pImage X).trans
    ⟨And.right,fun h => ⟨v_subset_mem_l J hv δV h,h⟩⟩
  have Pfix : Rd_entry_d P P j := (z.1.eq_of_same_members P' P (fun X => (pow' X).trans (pow X).symm)) ▸ Pe
  have klim := critical_limit z hw tr src map ok ⟨ω,wk⟩ crit moved fixed
  obtain ⟨C,code,codefix⟩ := formula_codes_fixed z hw hv lim src map crit klim wk fixed
  obtain ⟨cW,RW,f₀,srcW,map₀,cWfix,read₀⟩ := app_fixed_set_restriction z hw hv lim src map ωfix Wfix
    ⟨ω,ωW⟩ code codefix (ref qs (by simp)) (ref qm (by simp))
  obtain ⟨cp,Rp,e,srcP,mapP,_,readP⟩ := app_fixed_set_restriction z hw hv lim src map ωfix Pfix
    ⟨δ,(pow δ).mpr (fun _ h => h)⟩ code codefix (ref qs (by simp)) (ref qm (by simp))
  have sub : M.MemberSubset θ W := fun x xt => ZF.v_ordinal_mem_l J z rw xt
  obtain ⟨seq,seqW⟩ := bounded_application_sequence z hw hv lim src map Wfix θl.1 θfix sub
  have initial (s f : M.Domain) (empty : ∀ x, ¬ M.mem x s) (sf : M.PairMember J s f seq) :
      AppAntichainFrame J ω lam δ θ W cW K r f := by
    have fn := fn0_function_l (ZF.modelsKP z) (seqW.good s (hw.empty_mem_l z.1 empty) f sf).1
    have eq := Structure.IsSetRelation.eq_of_pairMember_iff z.1 fn.1.1 map₀.1.1.1.1 (fun x y => by
      refine ⟨fun xy => (read₀ x y).mpr ⟨fn.input_mem_of_pairMember xy,
        (seqW.first s f empty sf x y (fn.input_mem_of_pairMember xy)).mp xy⟩,?_⟩
      intro xy
      obtain ⟨xW,xyj⟩ := (read₀ x y).mp xy
      exact (seqW.first s f empty sf x y xW).mpr xyj)
    exact eq.symm ▸ application_initial_frame z hw hv lim src map od θl.1 sub ωfix δfix Kfix rfix
      lθ kl k'l wk moved crit fixed srcW map₀ read₀ pow srcP mapP readP oξ ξV test data
      (ref qa (by simp)) (ref qu (by simp))
  have allFrame := application_frame_all_stages z hw hv src map ωfix lamfix δfix θfix Wfix cWfix Kfix rfix
    (ref qf (by simp)) seqW initial
  have points := application_sequence_pointmove z hw hv src map Wfix seqW
  exact no (application_antichain_cardinal_bound z hw inf rw θl srcW lθ rf eθ seqW
    (fun m g mω mg => allFrame m mω g mg)
    (fun n m nω mω ns f g nf mg => points n nω m mω ns f g nf mg)
    anti AW allK awo)

/-- Goldberg Theorem 4.7(2), actual internal cardinal bound for every
wellordered antichain in the precise embedding order. -/
theorem ketonen_embedding_antichain_bound
    {ω lam δ A R : M.Domain} (hw : M.IsOmega ω)
    (rb : OrdinaryRankBerkeley J ω lam) (od : M.IsOrdinal δ)
    (anti : KetEmbeddingAntichain J ω δ A) (awo : M.IsSetCodedWellOrder J R A) :
    M.CardinalLessOrEqual J A lam := by
  apply Classical.byContradiction
  intro no
  exact no_embedding_antichain_bad z hw ⟨lam,δ,rb,od,A,R,anti,awo,no⟩

#print axioms no_embedding_antichain_bad
#print axioms ketonen_embedding_antichain_bound
end Goldberg.Internal
