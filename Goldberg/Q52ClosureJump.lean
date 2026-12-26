import Goldberg.MahloEmbedding
import Goldberg.AscCover

/-! The first ordinal moved above a fixed marker. Rank Berkeley supplies
the actual graph between two limit ranks; no hypothesis of a high critical
point, or of an a priori jump above the marker, is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Both the graph and the first ordinal it moves above the fixed marker b
are obtained from the rank Berkeley hypothesis. It is not claimed here that
this ordinal is regular. -/
theorem first_closure_jump_above_of_rankBerkeley {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ α β V W c d R T g μ μ', V_d J α V ∧ M.IsLimitOrdinal α ∧
      V_d J β W ∧ M.IsLimitOrdinal β ∧ Smem_d J c V R ∧ Smem_d J d W T ∧
      Smap_d J ω c d V W g ∧ Rd_entry_d b b g ∧ M.mem b μ ∧
      M.IsLimitOrdinal μ ∧ Rd_entry_d μ μ' g ∧ M.mem μ μ' ∧
      (∀ a, M.mem b a → M.mem a μ → Rd_entry_d a a g) ∧
      (∀ a u, M.mem a μ → Rd_entry_d a u g → M.mem u μ) := by
  classical
  obtain ⟨η,bη,oη,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  obtain ⟨β,W,hW,lW,ηW,_,_,_⟩ :=
    limit_rank_for_parameters z (A := η) (ρ := η) (lam := η) (ζ := η)
  have ηβ := ZF.v_ordinal_height_l z hW oη ηW
  obtain ⟨α,V,c,d,R,T,g,m,αη,hV,lV,src,dst,map,eb,em⟩ :=
    asc b β W η bη ηβ hW lW ηW
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have pre := bd (KP.ord0_m (.bound 0 : Term 1)) (KP.ord0_delta_l ..) (by decide)
    (⟨fun _ => m,fun _ => m⟩ : Env M 1) (⟨fun _ => η,fun _ => η⟩ : Env M 1) (fun _ => em)
  rw [KP.ord0_sat_l (ZF.modelsKP z),KP.ord0_sat_l (ZF.modelsKP z)] at pre
  have om : M.IsOrdinal m := pre.mpr oη
  have mV := map.1.1.input_mem_of_pairMember em
  have mη := oη.transitive α αη m (ZF.v_ordinal_height_l z hV om mV)
  have bm := (map.member_l J z hw src dst eb em).mpr bη
  have nonm : ¬ Rd_entry_d m m g := fun e => KP.mem_irrefl_d (ZF.modelsKP z) m
    ((map.1.1.1.2 m η m em e) ▸ mη)
  obtainₛ S,hS := ⟪succₛ(m)⟫
  have oS := KP.successor_isOrdinal (ZF.modelsKP z) om hS
  obtainₛ A,hA := ⟪a ∈ S | b ∈ a ∧ ¬ rd_entry0_sat_l(a,a,g)⟫
  obtain ⟨μ,μA,minimum⟩ := oS.least_eq_l z.1 (fun a ha => ((hA a).mp ha).1)
    ⟨m,(hA m).mpr ⟨hS.predecessor_mem,bm,nonm⟩⟩
  obtain ⟨μS,bμ,nonμ⟩ := (hA μ).mp μA
  have oμ := oS.mem μS
  have μV : M.mem μ V := ((hS μ).mp μS).elim (fun hm => tv m mV μ hm) (fun eq => (z.1.eq_of_same_members μ m eq).symm ▸ mV)
  obtain ⟨μ',_,eμ⟩ := map.1.1.2.2 μ μV
  have oμ' := map.ordinal_l z hw tv tw src dst eμ oμ
  have jump : M.mem μ μ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oμ oμ' with eq | lt | gt
    · exact (nonμ (eq.symm ▸ eμ)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ'
        (map.ordinal_le_l z hw tv tw src dst eμ oμ μ' gt)).elim
  have fix (a : M.Domain) (ba : M.mem b a) (aμ : M.mem a μ) : Rd_entry_d a a g := by
    apply Classical.byContradiction
    intro notfix
    have aA := (hA a).mpr ⟨oS.transitive μ μS a aμ,ba,notfix⟩
    rcases minimum a aA with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (eq.symm ▸ aμ)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (oμ.transitive a aμ μ lt)
  have closure (a u : M.Domain) (aμ : M.mem a μ) (eu : Rd_entry_d a u g) : M.mem u μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (oμ.mem aμ) ob with eq | lt | gt
    · subst a; exact (map.1.1.1.2 b u b eu eb).symm ▸ bμ
    · exact oμ.transitive b bμ u ((map.member_l J z hw src dst eu eb).mp lt)
    · exact (map.1.1.1.2 a u a eu (fix a gt aμ)).symm ▸ aμ
  refine ⟨α,β,V,W,c,d,R,T,g,μ,μ',hV,lV,hW,lW,src,dst,map,eb,bμ,?_,eμ,jump,fix,closure⟩
  refine ⟨oμ,⟨b,bμ⟩,fun a aμ => ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (oμ.mem aμ) ob with eq | ab | ba
  · subst a
    obtainₛ t,ht := ⟪succₛ(b)⟫
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z)
      (KP.successor_isOrdinal (ZF.modelsKP z) ob ht) oμ with eq | lt | gt
    · subst t
      have h := bd (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (KP.succ0_delta_l ..) (by decide)
        (⟨Fin.cases μ (fun _ => b),fun _ => b⟩ : Env M 2)
        (⟨Fin.cases μ' (fun _ => b),fun _ => b⟩ : Env M 2) (Fin.cases eμ (fun _ => eb))
      rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at h
      exact (nonμ ((Structure.SuccessorOf.eq z.1 (h.mp ht) ht) ▸ eμ)).elim
    · exact ⟨t,lt,ht.predecessor_mem⟩
    · rcases (ht μ).mp gt with mb | mb
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (oμ.transitive b bμ μ mb)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) b ((z.1.eq_of_same_members μ b mb) ▸ bμ)).elim
  · exact ⟨b,bμ,ab⟩
  · obtainₛ t,ht := ⟪succₛ(a)⟫
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z)
      (KP.successor_isOrdinal (ZF.modelsKP z) (oμ.mem aμ) ht) oμ with eq | lt | gt
    · subst t
      have h := bd (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (KP.succ0_delta_l ..) (by decide)
        (⟨Fin.cases μ (fun _ => a),fun _ => a⟩ : Env M 2)
        (⟨Fin.cases μ' (fun _ => a),fun _ => a⟩ : Env M 2) (Fin.cases eμ (fun _ => fix a ba aμ))
      rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at h
      exact (nonμ ((Structure.SuccessorOf.eq z.1 (h.mp ht) ht) ▸ eμ)).elim
    · exact ⟨t,lt,ht.predecessor_mem⟩
    · rcases (ht μ).mp gt with ma | ma
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (oμ.transitive a aμ μ ma)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) a ((z.1.eq_of_same_members μ a ma) ▸ aμ)).elim

#print axioms first_closure_jump_above_of_rankBerkeley

private set_predicate StrictImageCof / strictImageCof_m (a k f) in M satisfies strictImageCof_sat :=
  ⟪shortCofinalMap_sat(a,k,f) ∧ ∀ i ∈ k, ∀ j ∈ k, ∀ x ∈ a, ∀ y ∈ a,
    i ∈ j → rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → x ∈ y⟫

private theorem strictImageCof_delta {n : Nat} (a k f : Term n) :
    Formula.IsDelta0 (strictImageCof_m a k f) :=
  .conj (shortCofinalMap_delta ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.mem ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..))))))))

/-- A closed jump at a singular limit forces a literal discontinuity
at its *internal cofinality*: one ordinal below the image of the cofinality
strictly bounds every image of an ordinal below that cofinality.
There is no assumption on the critical point. -/
theorem singular_closure_jump_discontinuous_at_cofinality
    {ω μ ν α β V W c d R T g k : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (lim : M.IsLimitOrdinal μ) (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν)
    (closure : ∀ a u, M.mem a μ → Rd_entry_d a u g → M.mem u μ)
    (cf : M.IsCofinality J k μ) (kμ : M.mem k μ) :
    ∃ k' i', Rd_entry_d k k' g ∧ M.mem k k' ∧ M.mem i' k' ∧
      ∀ i u, M.mem i k → Rd_entry_d i u g → M.mem u i' := by
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  obtain ⟨k',_,ek⟩ := map.1.1.2.2 k (tv μ μV k kμ)
  obtain ⟨f,co⟩ := cf.hasCofinalSequence
  have fn := co.isSetFunctionFromTo
  obtain ⟨B,ran,un⟩ := co.isLimit.2.2
  have fV : M.mem f V := v_relation_mem_l J hV lV μV (fun p hp => by
    obtain ⟨i,x,pr⟩ := fn.1.1 p hp
    have ix : M.PairMember J i x f := ⟨p,pr,hp⟩
    exact ⟨i,lim.1.transitive k kμ i (fn.input_mem_of_pairMember ix),x,fn.output_mem_of_pairMember ix,pr⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have sc : StrictImageCof (M := M) μ k f := by
    refine ⟨⟨kμ,fn0_of_function_l (ZF.modelsKP z) fn,?_⟩,?_⟩
    · intro b bμ
      obtain ⟨x,hx,bx⟩ := (un b).mp bμ
      obtain ⟨i,ix⟩ := (ran x).mp hx
      exact ⟨i,fn.input_mem_of_pairMember ix,x,fn.output_mem_of_pairMember ix,ix,bx⟩
    · exact fun i hi j hj x _ y _ ij ix jy => co.isIncreasing.2 i hi j hj ij x y ix jy
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have law := bd (strictImageCof_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (strictImageCof_delta ..) (by decide)
    (triple M μ k f) (triple M ν k' f') (Fin.cases eμ (Fin.cases ek (Fin.cases ef (fun i => Fin.elim0 i))))
  rw [strictImageCof_sat z.1,strictImageCof_sat z.1] at law
  obtain ⟨fco,inc⟩ := law.mp sc
  have fn' := fn0_function_l (ZF.modelsKP z) fco.2.1
  obtain ⟨i',hik,v,hv,iv,μv⟩ := fco.2.2 μ jump
  have ok' := map.ordinal_l z hw tv tw src dst ek cf.1.1
  have cut (i u : M.Domain) (hi : M.mem i k) (ei : Rd_entry_d i u g) : M.mem u i' := by
    have hu := (map.member_l J z hw src dst ei ek).mp hi
    obtain ⟨x,hx,ix⟩ := fn.2.2 i hi
    obtain ⟨y,_,ey⟩ := map.1.1.2.2 x (tv μ μV x hx)
    have uy := (map.entry_l z hw tv tw src dst ei ey ef).mp ix
    have hy := fn'.output_mem_of_pairMember uy
    have yμ := closure x y hx ey
    rcases ok'.compare_eq_l z.1 hu hik with eq | lt | gt
    · subst u
      have eq' := fn'.1.2 i' y v uy iv
      exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (lim.1.transitive y yμ μ (eq'.symm ▸ μv))).elim
    · exact lt
    · have vy := inc i' hik u hu v hv y hy gt iv uy
      exact (KP.mem_irrefl_d (ZF.modelsKP z) μ
        (lim.1.transitive y yμ μ ((lim.1.mem yμ).transitive v vy μ μv))).elim
  have kk' : M.mem k k' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cf.1.1 ok' with eq | lt | gt
    · have h : M.mem i' k := eq.symm ▸ hik
      obtain ⟨u,_,eu⟩ := map.1.1.2.2 i' (tv μ μV i' (lim.1.transitive k kμ i' h))
      exact (KP.mem_irrefl_d (ZF.modelsKP z) u
        (map.ordinal_le_l z hw tv tw src dst eu (cf.1.1.mem h) u (cut i' u h eu))).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) k'
        (map.ordinal_le_l z hw tv tw src dst ek cf.1.1 k' gt)).elim
  exact ⟨k',i',ek,kk',hik,cut⟩

/-- An unconditional rank-Berkeley dichotomy. If the first newly moved
limit above λ is not weakly Mahlo, its cofinality is a moved regular
strictly below λ, and the same graph has a strict cofinal-image bound there.
The existence of this singular alternative is not ruled out. -/
theorem question52_or_first_jump_of_moved_small_cofinality
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    Question52 z ω lam ∨
      ∃ α β V W c d R T g μ μ' k k' i',
        V_d J α V ∧ M.IsLimitOrdinal α ∧ V_d J β W ∧ M.IsLimitOrdinal β ∧
        Smem_d J c V R ∧ Smem_d J d W T ∧ Smap_d J ω c d V W g ∧
        Rd_entry_d lam lam g ∧ M.mem lam μ ∧ M.IsLimitOrdinal μ ∧
        Rd_entry_d μ μ' g ∧ M.mem μ μ' ∧
        (∀ a, M.mem lam a → M.mem a μ → Rd_entry_d a a g) ∧
        (∀ a u, M.mem a μ → Rd_entry_d a u g → M.mem u μ) ∧
        M.IsCofinality J k μ ∧ M.IsRegularCardinal J k ∧ M.mem k lam ∧
        Rd_entry_d k k' g ∧ M.mem k k' ∧ M.mem i' k' ∧
        ∀ i u, M.mem i k → Rd_entry_d i u g → M.mem u i' := by
  obtain ⟨α,β,V,W,c,d,R,T,g,μ,μ',hV,lV,hW,lW,src,dst,map,el,lμ,lim,eμ,jump,fix,closure⟩ :=
    first_closure_jump_above_of_rankBerkeley z hw rb rb.1
  obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z lim
  rcases cf.minimal (lim.hasCofinalOrdinalSequence_self z J) with eq | kμ
  · exact .inl ⟨μ,lμ,weaklyMahlo_of_regular_closure_jump z hw
      (lim.1.transitive lam lμ ω rb.2.1) (eq ▸ cf) hV lV hW lW src dst map eμ jump closure⟩
  · obtain ⟨k',i',ek,kk',hik,cut⟩ :=
      singular_closure_jump_discontinuous_at_cofinality z hw hV lV hW src dst map lim eμ jump closure cf kμ
    have notfixed (e : Rd_entry_d k k g) : False :=
      KP.mem_irrefl_d (ZF.modelsKP z) k ((map.1.1.1.2 k k' k ek e) ▸ kk')
    have kl : M.mem k lam := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cf.1.1 rb.1 with eq | lt | gt
      · exact (notfixed (eq.symm ▸ el)).elim
      · exact lt
      · exact (notfixed (fix k gt kμ)).elim
    exact .inr ⟨α,β,V,W,c,d,R,T,g,μ,μ',k,k',i',hV,lV,hW,lW,src,dst,map,el,lμ,lim,
      eμ,jump,fix,closure,cf,cf.isRegularCardinal z J,kl,ek,kk',hik,cut⟩

#print axioms singular_closure_jump_discontinuous_at_cofinality
#print axioms question52_or_first_jump_of_moved_small_cofinality

end Goldberg.Internal
