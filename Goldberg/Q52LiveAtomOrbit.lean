import Goldberg.Q52SparseNormalStratum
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
set_predicate SparseLiveOrbit / sparseLiveOrbit_m[𝒞] (ω b) in M using I :=
  ⟪∃ S g, (∃ i, i ∈ S) ∧ (∀ x y w, rd_entry0_sat_l(x,y,g) → rd_entry0_sat_l(x,w,g) → y = w) ∧ ∀ x ∈ S,
    b ∈ x ∧ StratumSparseMeasured(ω,x) ∧
    ∃ y ∈ S, rd_entry0_sat_l(x,y,g) ∧ x ∈ y ∧
    ∃ X U, StratumAtomPiece(x,y,X) ∧ X ∈ U ∧ Oc_slice_d(y,X,U) ∧
      StratumSeedUltra(y,U) ∧ StratumSeedWeak(y,U)⟫
set_predicate LiveOrbitBadPair / liveOrbitBadPair_m[𝒞] (ω lam b) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ Formula.satisfies_isOrdinal_iff(b) ∧
     StratumColorSupply(lam,b) ∧ ¬ SparseLiveOrbit(ω,b)⟫
set_predicate LiveOrbitLeastBad / liveOrbitLeastBad_m[𝒞] (ω lam b) in M using I :=
  ⟪LiveOrbitBadPair(ω,lam,b) ∧ (∀ l ∈ lam, ¬ ∃ t, LiveOrbitBadPair(ω,l,t)) ∧
    ∀ t ∈ b, ¬ LiveOrbitBadPair(ω,lam,t)⟫
set_predicate LiveOrbitIndexData / liveOrbitIndexData_m[𝒞] (ω lam b d K) in M using I :=
  ⟪Formula.satisfies_isRegularCardinal_iff(d) ∧ lam ∈ d ∧
    Formula.satisfies_isOrdinal_iff(K) ∧ ∃ H, SparseHomogeneousCarrier(ω,lam,b,d,K,H)⟫
set_predicate LiveOrbitLeastIndices / liveOrbitLeastIndices_m[𝒞] (ω lam b d K) in M using I :=
  ⟪LiveOrbitIndexData(ω,lam,b,d,K) ∧
    (∀ e ∈ d, ¬ ∃ L, LiveOrbitIndexData(ω,lam,b,e,L)) ∧
    ∀ L ∈ K, ¬ LiveOrbitIndexData(ω,lam,b,d,L)⟫
set_predicate LiveOrbitCounterCarrier / liveOrbitCounterCarrier_m[𝒞] (H) in M using I :=
  ⟪∃ ω lam b d K, Formula.satisfies_isOmega_iff(ω) ∧ LiveOrbitLeastBad(ω,lam,b) ∧
    LiveOrbitLeastIndices(ω,lam,b,d,K) ∧ SparseHomogeneousCarrier(ω,lam,b,d,K,H)⟫
end EndSyntax

include z in
private theorem live_min_ord {p : M.Domain → Prop} {a : M.Domain}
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
private theorem live_min_unique {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e|ab|ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

private theorem live_min_bad_exists {ω l b : M.Domain} (bad : LiveOrbitBadPair J ω l b) :
    ∃ L B, LiveOrbitLeastBad J ω L B := by
  obtain ⟨L,⟨b₁,lb⟩,mL⟩ := live_min_ord z bad.1.1 (show ∃ B, LiveOrbitBadPair J ω l B from ⟨b,bad⟩)
    (fun u => by obtainₛ S,sr := ⟪t ∈ u | ∃ B, LiveOrbitBadPair(ω,t,B)⟫ using J; exact ⟨S,sr⟩)
  obtain ⟨B,bb,mB⟩ := live_min_ord z lb.2.1 lb
    (fun u => by obtainₛ S,sr := ⟪t ∈ u | LiveOrbitBadPair(ω,L,t)⟫ using J; exact ⟨S,sr⟩)
  exact ⟨L,B,bb,mL,mB⟩

private theorem live_min_index_exists {ω l b d K : M.Domain} (some : LiveOrbitIndexData J ω l b d K) :
    ∃ D T, LiveOrbitLeastIndices J ω l b D T := by
  obtain ⟨D,⟨k₁,dk⟩,mD⟩ := live_min_ord z some.1.1.1
    (show ∃ k, LiveOrbitIndexData J ω l b d k from ⟨K,some⟩)
    (fun u => by obtainₛ S,sr := ⟪e ∈ u | ∃ k, LiveOrbitIndexData(ω,l,b,e,k)⟫ using J; exact ⟨S,sr⟩)
  obtain ⟨T,kk,mT⟩ := live_min_ord z dk.2.2.1 dk
    (fun u => by obtainₛ S,sr := ⟪k ∈ u | LiveOrbitIndexData(ω,l,b,D,k)⟫ using J; exact ⟨S,sr⟩)
  exact ⟨D,T,kk,mD,mT⟩

private theorem live_counter_carrier_unique {H G : M.Domain}
    (h : LiveOrbitCounterCarrier J H) (g : LiveOrbitCounterCarrier J G) : H = G := by
  obtain ⟨ω,l₀,b,d,K,hw,⟨bad,ml,mb⟩,⟨idx,md,mk⟩,carrier⟩ := h
  obtain ⟨ω',Λ,B,D,T,hw',⟨bad',ml',mb'⟩,⟨idx',md',mk'⟩,carrier'⟩ := g
  obtain rfl := Structure.IsOmega.eq_l z.1 hw hw'
  obtain rfl := live_min_unique z bad.1.1 bad'.1.1 ⟨b,bad⟩ ⟨B,bad'⟩ ml ml'
  obtain rfl := live_min_unique z bad.2.1 bad'.2.1 bad bad' mb mb'
  obtain rfl := live_min_unique z idx.1.1.1 idx'.1.1.1 ⟨K,idx⟩ ⟨T,idx'⟩ md md'
  obtain rfl := live_min_unique z idx.2.2.1 idx'.2.2.1 idx idx' mk mk'
  exact sparse_homogeneous_carrier_unique z hw bad.1 bad.2.1 idx.2.2.1 idx.1 bad.2.2.1 carrier carrier'


/-- A single set of moved ordinals and its actual rank map. Unlike a collection
of unbounded existential assertions, EVERY x in this same nonempty set has a
strictly larger successor in it, carrying a weakly-normal atom of cofinality x.
It is an ascending orbit, not an infinite sequence descending in the Ketonen order. -/
theorem rankBerkeley_live_sparse_atom_orbit {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    SparseLiveOrbit J ω b := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨t,ot,_,cc⟩ := stratum_cover_color_below_rankBerkeley z hw rb
  obtainₛ T,tr := ⟪{t,t}⟫
  obtain ⟨B,oB,bB,upper⟩ := ordinal_member_bound z ob T
  have tB := upper t ((tr t).mpr (.inl rfl)) ot
  have supply : StratumColorSupply J lam B := fun μ rm bm γ rg gm => by
    obtain ⟨v,hv,_⟩ := cc μ rm (rm.1.1.transitive B bm t tB) γ rg gm
    exact ⟨v,hv⟩
  have fail' (h : SparseLiveOrbit J ω B) : False := by
    obtain ⟨A,g,ne,fn,mem⟩ := h
    exact fail ⟨A,g,ne,fn,fun x xA => ⟨(mem x xA).2.1.1.1.1.transitive B (mem x xA).1 b bB,(mem x xA).2⟩⟩
  obtain ⟨l,p,hmin⟩ := live_min_bad_exists z (show LiveOrbitBadPair J ω lam B from ⟨rb,oB,supply,fail'⟩)
  obtain ⟨r,lr,rr⟩ := unbounded_regulars_of_rankBerkeley z hw hmin.1.1 l hmin.1.1.1
  obtain ⟨k₀,ok,er⟩ := sparse_homogeneous_carrier_exists z hw hmin.1.1 hmin.1.2.1 rr lr hmin.1.2.2.1
  obtainₛ K,sK := ⟪succₛ(k₀)⟫
  have oK := KP.successor_isOrdinal (ZF.modelsKP z) ok sK
  obtain ⟨H,cH⟩ := er K oK sK.predecessor_mem
  obtain ⟨d,Q,hidx⟩ := live_min_index_exists z (show LiveOrbitIndexData J ω l p r K from ⟨rr,lr,oK,H,cH⟩)
  obtain ⟨_,ld,oQ,H',cH'⟩ := hidx.1
  have key : LiveOrbitCounterCarrier J H' := ⟨ω,l,p,d,Q,hw,hmin,hidx,cH'⟩
  let φ : Formula 1 1 := liveOrbitCounterCarrier_m (𝒞 := kpair_convention_l) (.bound 0)
  have closed : φ.FreeClosed := by exact liveOrbitCounterCarrier_m_freeClosed kpair_convention_l (.bound 0 : Term 1) rfl
  have test S : Formula.satisfies (stratumUnary S) φ ↔ LiveOrbitCounterCarrier J S := by
    change Formula.satisfies _ (liveOrbitCounterCarrier_m (𝒞 := kpair_convention_l) (.bound 0)) ↔ _
    exact liveOrbitCounterCarrier_sat_l J z.1 _ _
  obtain ⟨big,members,v,vl,color⟩ := sparse_homogeneous_carrier_properties z oQ hidx.1.1 hmin.1.2.2.1 cH'
  obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection z J (hidx.1.1.1.1.transitive l ld)
  obtain ⟨F,fi⟩ := ZF.exists_compositionInjection z J ui big.choose_spec
  obtain ⟨α,V,c,R,g,k,k',_,rk,lim,src,map,vk,kl,ek,jump,fixed,eH⟩ :=
    rankBerkeley_fixes_canonical_mark z hw hmin.1.1 vl hmin.1.1.1 φ closed ((test H').mpr key)
      (fun G hp => live_counter_carrier_unique z ((test G).mp hp) key)
  have tv := v_transitive_l J rk
  have HV := map.1.1.input_mem_of_pairMember eH
  have image x (xH : M.mem x H') : ∃ y, M.mem y H' ∧ Rd_entry_d x y g := by
    obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (tv H' HV x xH)
    exact ⟨y,(map.member_l J z hw src src xy eH).mp xH,xy⟩
  obtainₛ S,sr := ⟪x ∈ H' | ∃ y ∈ H', x ∈ y ∧ rd_entry0_sat_l(x,y,g)⟫
  obtain ⟨x₀,x₀H,dis⟩ := selfmap_moves_member_of_fixed_large_carrier z hw rk lim src map
    hmin.1.1.1 kl ek jump fixed eH fi
  obtain ⟨y₀,y₀H,e₀⟩ := image x₀ x₀H
  have init : M.mem x₀ y₀ := by
    have ox := (members x₀ x₀H).2.1.1.1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ox (members y₀ y₀H).2.1.1.1 with eq|up|dn
    · exact (dis (eq.symm ▸ e₀)).elim
    · exact up
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) y₀ (map.ordinal_le_l z hw tv tv src src e₀ ox y₀ dn)).elim
  apply hmin.1.2.2.2
  refine ⟨S,g,⟨x₀,(sr x₀).mpr ⟨x₀H,y₀,y₀H,init,e₀⟩⟩,(fun i a d ia id' v => (map.1.1.1.2 i a d ia id') ▸ Iff.rfl),fun x xS => ?_⟩
  obtain ⟨xH,y,yH,xy,ex⟩ := (sr x).mp xS
  obtain ⟨w,wH,ey⟩ := image y yH
  have yw := (map.member_l J z hw src src ex ey).mp xy
  have yS := (sr y).mpr ⟨yH,w,wH,yw,ey⟩
  obtain ⟨θ,U,θw,cf,memU,ul,clubs,weak⟩ := regular_image_weakly_normal_seed z hw rk lim rk src src map
    (members y yH).2.1 (members w wH).2.1 ey yw
  obtain ⟨Z,zu,hit⟩ := seed_contains_exact_cofinality_of_image z hw rk lim rk lim src src map ey ex
    θw cf (members x xH).2.1.1.1 rfl memU
  have cp := exact_seed_complete_at_critical_point z hw rk lim src map ey θw (hmin.1.1.1.mem kl) fixed memU
  obtain ⟨C,f,P,cc,pow,ff,cv,good⟩ := stratum_cover_color_rows z (color x y xH yH xy)
  obtain ⟨B,bu,bc,bz⟩ := ul.1.2.2.2 C Z (clubs C cc) zu
  obtain ⟨i,X,iv,ix,xu⟩ := complete_ultra_selects_actual_cover z ul cp vk pow ff bu
    (fun a ab => cv a (bc a ab) ((hit a).mp (bz a ab)).2)
  have ax := (good i X iv ix).resolve_right (fun empty => by
    obtain ⟨a,ax⟩ := ul.2.1 X xu; exact empty a ax)
  exact ⟨(members x xH).1,(members x xH).2,y,yS,ex,xy,X,U,ax,xu,
    ordinary_club_extension_equals_atom ul.1 ul.2.1 clubs xu ax.2.2,ul,weak⟩

#print axioms rankBerkeley_live_sparse_atom_orbit

/-- Every weakly-normal slice on the same sparse μ upgrades, regardless of
the cofinality on which that slice happens to be supported. Only a measured
anchor x above the well-foundedness threshold and below μ is required. -/
theorem sparse_normalize_any_weak_slice {ω t x μ A U : M.Domain} (hw : M.IsOmega ω)
    (tx : M.mem t x) (xm : M.mem x μ) (rx : M.IsRegularCardinal J x)
    (mx : ∃ D, StratumNormalMeasure J x D) (sp : StratumSparseMeasured J ω μ)
    (full : ∀ κ V, M.mem t κ → M.IsOrdinal κ → IsFilter_d (ℳ := M) κ V → Proper_d V →
      OrdComplete z κ V → ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z κ ξ V)
    (ul : Maximal_d (ℳ := M) μ U) (wn : StratumSeedWeak J μ U) (sl : Oc_slice_d μ A U) :
    StratumNormalMeasure J μ U ∧ OrdComplete z μ U := by
  obtain ⟨rm,_,η,oe,we,em,asc,gap⟩ := sp
  have xe : M.mem x η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rx.1.1 oe with eq|up|dn
    · exact (gap x xm rx mx (eq ▸ fun _ i => i)).elim
    · exact up
    · exact (gap x xm rx mx (rx.1.1.transitive η dn)).elim
  have te := oe.transitive x xe t tx
  obtain ⟨F,fil,_,read,complete⟩ := ordinaryClubFilter_exists_and_complete z hw oe we
    (fun i α V B ih he hV lim aV => asc i ih α V B he hV lim aV) rm em
  have ce := atom_extension_complete z (B := A) fil complete (F := F) (U := U) (fun B => (sl B).trans
    ⟨fun ⟨bm,C,cc,inc⟩ => ⟨bm,C,(read C).mpr ⟨cc.1.1,C,cc,fun _ p => p⟩,fun a ac ax => inc a ax ac⟩,
     fun ⟨bm,G,gF,inc⟩ => by obtain ⟨_,C,cc,cg⟩ := (read G).mp gF
                             exact ⟨bm,C,cc,fun a ax ac => inc a (cg a ac) ax⟩⟩)
  have cm : OrdComplete z μ U := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨κ,V,km,ek,inf,_,_,vu,vc,free⟩ :=
      ordinal_incomplete_ultra_has_proper_degree z we oe rm.1.1 ul ce fail
    have wk := full κ V (ek t te) inf.1.1 vu.1 vu.2.1 vc κ inf.1.1
    obtain ⟨rk,D,du,dn,dc⟩ := wellfounded_measurable_normal_measure z hw inf vu vc free wk
    exact gap κ km rk ⟨D,du.1,du.2.1,du.2.2,dn,dc⟩ ek
  exact ⟨⟨ul.1,ul.2.1,ul.2.2,full_complete_weak_normal_is_normal z ul cm wn,
    fun C cc => (sl C).mpr ⟨cc.1.1,C,cc,fun _ _ h => h⟩⟩,cm⟩

/-- A single model-owned, nonempty, successor-closed, ascending live family;
every consecutive edge has a genuine normal club atom on its target of
exactly its source's cofinality. It is not a descending Ketonen sequence. -/
theorem rankBerkeley_successor_closed_normal_atom_orbit {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ S g, (∃ i, M.mem i S) ∧
      (∀ x y w, Rd_entry_d x y g → Rd_entry_d x w g → y = w) ∧
      ∀ x, M.mem x S → M.mem b x ∧ StratumSparseMeasured J ω x ∧
        ∃ y, M.mem y S ∧ Rd_entry_d x y g ∧ M.mem x y ∧
          ∃ X U, StratumAtomPiece J x y X ∧ M.mem X U ∧ Oc_slice_d y X U ∧
            StratumNormalMeasure J y U ∧ OrdComplete z y U := by
  obtain ⟨t,ot,_,full⟩ := eventual_full_filter_wellfounded_of_rankBerkeley z hw rb
  obtainₛ T,tr := ⟪{b,b}⟫
  obtain ⟨p,op,tp,up⟩ := ordinal_member_bound z ot T
  have bp := up b ((tr b).mpr (.inl rfl)) ob
  obtain ⟨S,g,ne,fn,all⟩ := rankBerkeley_live_sparse_atom_orbit z hw rb op
  refine ⟨S,g,ne,(fun i a d ia id' => z.1.eq_of_same_members a d (fn i a d ia id')),fun x xS => ?_⟩
  obtain ⟨px,spx,y,yS,xy,xlt,X,U,ax,xu,sl,ul,wn⟩ := all x xS
  exact ⟨spx.1.1.1.transitive p px b bp,spx,y,yS,xy,xlt,X,U,ax,xu,sl,
    sparse_normalize_any_weak_slice z hw (spx.1.1.1.transitive p px t tp) xlt spx.1 spx.2.1
      (all y yS).2.1 full ul wn sl⟩

#print axioms rankBerkeley_successor_closed_normal_atom_orbit

end Goldberg.Internal
