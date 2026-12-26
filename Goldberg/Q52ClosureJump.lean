import Goldberg.MahloEmbedding
import Goldberg.AscCover
import Goldberg.Q52Alternative
import Goldberg.MarkedRank
import YesMetaZFC.SetTheory.Ord.CardinalTail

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


/-- No first jump over a fixed ordinal can be regular if the same graph
has a critical point below that jump. A genuinely high regular closure
jump with a low critical point therefore requires some *earlier* movement
above the marker. The argument uses the actual internal increasing
enumeration of the regular ordinal with the bounded initial segment removed. -/
theorem regular_jump_not_first_above_fixed_marker_of_lower_crit
    {ω μ ν b k k' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (reg : M.IsRegularCardinal J μ) (eμ : Rd_entry_d μ ν g)
    (bμ : M.mem b μ) (eb : Rd_entry_d b b g)
    (kμ : M.mem k μ) (ek : Rd_entry_d k k' g) (kk' : M.mem k k')
    (fix : ∀ i, M.mem i k → Rd_entry_d i i g) :
    ∃ x, M.mem b x ∧ M.mem x μ ∧ ¬ Rd_entry_d x x g := by
  apply Classical.byContradiction
  intro nope
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have oμ := reg.1.1
  have ob := oμ.mem bμ
  have oν := map.ordinal_l z hw tv tw src dst eμ oμ
  have imgμ := map.ordinal_le_l z hw tv tw src dst eμ oμ
  have fx (x : M.Domain) (bx : b = x ∨ M.mem b x) (xμ : M.mem x μ) : Rd_entry_d x x g := by
    rcases bx with eq | lt
    · exact eq ▸ eb
    · exact Classical.byContradiction (fun nf => nope ⟨x,lt,xμ,nf⟩)
  obtainₛ S,hS := ⟪succₛ(μ)⟫
  have oS := KP.successor_isOrdinal (ZF.modelsKP z) oμ hS
  have sub := oS.transitive μ hS.predecessor_mem
  obtain ⟨e,h,edgeμ⟩ := ot_cardinal_tail_l J z reg bμ hS
  obtainₛ f,hf := ⟪e ↾ μ⟫ using J
  have fn₀ := hf.isSetFunctionFromTo h.inject.1 sub
  have fn : M.IsSetFunctionFromTo J f μ μ := ⟨fn₀.1,fn₀.2.1,fun i hi => by
    obtain ⟨x,_,ix⟩ := fn₀.2.2 i hi
    exact ⟨x,(h.order i μ x μ ((hf.2 i x).mp ix).2 edgeμ).mp hi,ix⟩⟩
  have μV := map.1.1.input_mem_of_pairMember eμ
  have fV : M.mem f V := v_relation_mem_l J hV lV μV (fun p hp => by
    obtain ⟨i,x,pr⟩ := fn.1.1 p hp
    have ix : M.PairMember J i x f := ⟨p,pr,hp⟩
    exact ⟨i,fn.input_mem_of_pairMember ix,x,fn.output_mem_of_pairMember ix,pr⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have room : TailRoom (M := M) b μ μ f := by
    refine ⟨(KP.ord0_iff_l (ZF.modelsKP z)).mpr oμ,fn0_of_function_l (ZF.modelsKP z) fn,?_,?_⟩
    · intro i _ x hx ix
      rcases ((h.range x).mp ⟨i,((hf.2 i x).mp ix).2⟩).2 with eq | lt
      · exact eq ▸ fun _ p => p
      · exact (oμ.mem hx).transitive b lt
    · exact fun i _ j _ x _ y _ ij ix jy =>
        (h.order i j x y ((hf.2 i x).mp ix).2 ((hf.2 j y).mp jy).2).mp ij
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  let ρ (a t : M.Domain) : Env M 4 :=
    ⟨Fin.cases b (Fin.cases a (Fin.cases a (fun _ => t))),fun _ => b⟩
  have transfer := bd (tailRoom_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3))
    (tailRoom_bdd ..) (by decide) (ρ μ f) (ρ ν f')
    (Fin.cases eb (Fin.cases eμ (Fin.cases eμ (Fin.cases ef (fun i => Fin.elim0 i)))))
  rw [tailRoom_sat z.1,tailRoom_sat z.1] at transfer
  have room' := transfer.mp room
  have fn' := fn0_function_l (ZF.modelsKP z) room'.2.1
  obtain ⟨x,xμ,kx⟩ := fn.2.2 k kμ
  have ex := fx x ((h.range x).mp ⟨k,((hf.2 k x).mp kx).2⟩).2 xμ
  have k'x := (map.entry_l z hw tv tw src dst ek ex ef).mp kx
  have kν := imgμ k kμ
  have k'ν := (map.member_l J z hw src dst ek eμ).mp kμ
  obtain ⟨y,yν,ky⟩ := fn'.2.2 k kν
  have yx := room'.2.2.2 k kν k' k'ν y yν x (imgμ x xμ) kk' ky k'x
  have yμ := oμ.transitive x xμ y yx
  have by' : b = y ∨ M.mem b y := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ob (oν.mem yν) with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) y (room'.2.2.1 k kν y yν ky y gt)).elim
  obtain ⟨i,iy⟩ := (h.range y).mpr ⟨sub y yμ,by'⟩
  have ik := (h.order i k y x iy ((hf.2 k x).mp kx).2).mpr yx
  have iμ := oμ.transitive k kμ i ik
  have iy' := (map.entry_l z hw tv tw src dst (fix i ik) (fx y by' yμ) ef).mp
    ((hf.2 i y).mpr ⟨iμ,iy⟩)
  exact KP.mem_irrefl_d (ZF.modelsKP z) y
    (room'.2.2.2 i (imgμ i iμ) k kν y yν y yν ik iy' ky)

#print axioms regular_jump_not_first_above_fixed_marker_of_lower_crit


/-- Ordinary rank Berkeley gives one uniform small source-height bound
for *all* high regular target ordinals, including a prescribed target
inside a prescribed limit rank. This is not a closure assertion. -/
theorem rankBerkeley_uniform_small_sources_of_prescribed_regular
    {ω lam b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) :
    ∃ η, M.mem b η ∧ M.IsOrdinal η ∧ ∀ ν β W, M.MemberSubset η ν →
      M.IsRegularCardinal J ν → V_d J β W → M.IsLimitOrdinal β → M.mem ν W →
      ∃ α V c d R T g μ, M.mem α η ∧ V_d J α V ∧ M.IsLimitOrdinal α ∧
        Smem_d J c V R ∧ Smem_d J d W T ∧ Smap_d J ω c d V W g ∧
        Rd_entry_d b b g ∧ M.mem b μ ∧ M.mem μ α ∧ M.IsRegularCardinal J μ ∧
        Rd_entry_d μ ν g := by
  obtain ⟨η,bη,oη,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  refine ⟨η,bη,oη,fun ν β W hsub rν hW lW νW => ?_⟩
  have νβ := ZF.v_ordinal_height_l z hW rν.1.1 νW
  have ηβ := ordinal_down_l (ZF.modelsKP z) oη lW.1 hsub νβ
  obtain ⟨α,V,c,d,R,T,g,μ,αη,hV,lV,src,dst,map,eb,eμ⟩ :=
    asc b β W ν bη ηβ hW lW νW
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨μ,μV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨ν,νW⟩⟩
  let ρ : Env (rt_model_l V vn) 1 := ⟨fun _ => ⟨μ,μV⟩,fun _ => ⟨μ,μV⟩⟩
  let τ : Env (rt_model_l W wn) 1 := ⟨fun _ => ⟨ν,νW⟩,fun _ => ⟨ν,νW⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (altRegular_m (.bound 0)) (by decide) ρ τ (fun _ => eμ)
  rw [altRegular_sat_l (rt_model_ext_l z.1 tv vn),altRegular_sat_l (rt_model_ext_l z.1 tw wn)] at transfer
  have rμ := (altRegular_limitRank_iff z hV lV vn ⟨μ,μV⟩).mp
    (transfer.mpr ((altRegular_limitRank_iff z hW lW wn ⟨ν,νW⟩).mpr rν))
  exact ⟨α,V,c,d,R,T,g,μ,αη,hV,lV,src,dst,map,eb,
    (map.member_l J z hw src dst eb eμ).mpr (hsub b bη),
    ZF.v_ordinal_height_l z hV rμ.1.1 μV,rμ,eμ⟩

/-- At a moved regular μ above a fixed marker, either μ is weakly Mahlo
or there is a *single* strict bound below μ on the images before the
least earlier crossing. The crossing itself is a limit above the marker.
The displayed bound uses the model-internal restriction of the actual graph,
not a choice of ordinal values outside the model. -/
theorem moved_regular_or_first_bounded_image_gap
    {ω μ ν b α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (wμ : M.mem ω μ) (reg : M.IsRegularCardinal J μ)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν) (bμ : M.mem b μ) (eb : Rd_entry_d b b g) :
    WeaklyMahlo z ω μ ∨
      ∃ a a' v, M.mem b a ∧ M.mem a μ ∧ M.IsLimitOrdinal a ∧ Rd_entry_d a a' g ∧
        (μ = a' ∨ M.mem μ a') ∧ M.mem v μ ∧
        ∀ p u, M.mem p a → Rd_entry_d p u g → M.mem u v := by
  classical
  have oμ := reg.1.1
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  obtainₛ A,hA := ⟪a ∈ μ | ∃ u, rd_entry0_sat_l(a,u,g) ∧ ¬ u ∈ μ⟫
  by_cases ne : ∃ a, M.mem a A
  · obtain ⟨a,aA,least⟩ := oμ.least_eq_l z.1 (fun p hp => ((hA p).mp hp).1) ne
    obtain ⟨aμ,a',ea,high⟩ := (hA a).mp aA
    have oa := oμ.mem aμ
    have oa' := map.ordinal_l z hw tv tw src dst ea oa
    have ba : M.mem b a := by
      rcases oμ.compare_eq_l z.1 bμ aμ with eq | lt | gt
      · subst a
        exact (high ((map.1.1.1.2 b a' b ea eb).symm ▸ bμ)).elim
      · exact lt
      · exact (high (oμ.transitive b bμ a' ((map.member_l J z hw src dst ea eb).mp gt))).elim
    have upper (p u : M.Domain) (pa : M.mem p a) (eu : Rd_entry_d p u g) : M.mem u μ := by
      apply Classical.byContradiction
      intro big
      have pA := (hA p).mpr ⟨oμ.transitive a aμ p pa,u,eu,big⟩
      rcases least p pA with eq | gt
      · exact KP.mem_irrefl_d (ZF.modelsKP z) a (eq.symm ▸ pa)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) a (oa.transitive p pa a gt)
    obtainₛ f,hf := ⟪g ↾ a⟫ using J
    have aV := tv μ μV a aμ
    have fn₀ := hf.isSetFunctionFromTo map.1.1 (tv a aV)
    have fn : M.IsSetFunctionFromTo J f a μ := ⟨fn₀.1,fn₀.2.1,fun p pa => by
      obtain ⟨u,_,pu⟩ := fn₀.2.2 p pa
      exact ⟨u,upper p u pa ((hf.2 p u).mp pu).2,pu⟩⟩
    obtain ⟨v,vμ,bounded⟩ := ZF.ord_range_bound_l J z reg aμ
      (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
    have ge : μ = a' ∨ M.mem μ a' := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oμ oa' with eq | lt | gt
      · exact .inl eq
      · exact .inr lt
      · exact (high gt).elim
    refine .inr ⟨a,a',v,ba,aμ,⟨oa,⟨b,ba⟩,?_⟩,ea,ge,vμ,fun p u pa eu =>
      bounded.output_mem_of_pairMember ((hf.2 p u).mpr ⟨pa,eu⟩)⟩
    intro p pa
    obtainₛ s,hs := ⟪succₛ(p)⟫
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (KP.successor_isOrdinal (ZF.modelsKP z) (oa.mem pa) hs) oa
      with eq | lt | gt
    · subst s
      obtain ⟨u,_,ep⟩ := map.1.1.2.2 p (tv a aV p pa)
      have uμ := upper p u pa ep
      have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
      have move := bd (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (KP.succ0_delta_l ..) (by decide)
        (⟨Fin.cases a (fun _ => p),fun _ => p⟩ : Env M 2)
        (⟨Fin.cases a' (fun _ => u),fun _ => u⟩ : Env M 2) (Fin.cases ea (fun _ => ep))
      rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at move
      have succ := move.mp hs
      obtain ⟨t,tμ,ut⟩ := reg.isLimitOrdinal.2.2 u uμ
      have ta' : M.mem t a' := ge.elim (fun eq => eq ▸ tμ) (fun gt => oa'.transitive μ gt t tμ)
      rcases (succ t).mp ta' with tu | tu
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) t ((oμ.mem tμ).transitive u ut t tu)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) u ((z.1.eq_of_same_members t u tu) ▸ ut)).elim
    · exact ⟨s,lt,hs.predecessor_mem⟩
    · rcases (hs a).mp gt with ap | ap
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) a (oa.transitive p pa a ap)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) p ((z.1.eq_of_same_members a p ap) ▸ pa)).elim
  · exact .inl (weaklyMahlo_of_regular_closure_jump z hw wμ reg hV lV hW lW src dst map eμ jump
      (fun a u aμ eu => Classical.byContradiction (fun big => ne ⟨a,(hA a).mpr ⟨aμ,u,eu,big⟩⟩)))

#print axioms rankBerkeley_uniform_small_sources_of_prescribed_regular
#print axioms moved_regular_or_first_bounded_image_gap


open YesMetaZFC.SetTheory.Ideal

/-- The canonical seed θ = sup(j″μ) is an internal limit ordinal in jμ,
of cofinality *exactly* μ, and lies in every image club on μ. Thus declaring
this seed regular would be equivalent to the missing closure, not a way to
remove that hypothesis. -/
theorem regular_image_supremum_seed
    {ω μ ν α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (rν : M.IsRegularCardinal J ν)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν) :
    ∃ θ, M.mem θ ν ∧ M.IsCofinality J μ θ ∧
      (∀ x, M.mem x θ ↔ ∃ i u, M.mem i μ ∧ Rd_entry_d i u g ∧ M.mem x u) ∧
      (∀ C C', Oc_club_d μ C → Rd_entry_d C C' g → M.mem θ C') ∧
      (M.IsRegularCardinal J θ ↔ θ = μ) ∧
      (θ = μ ↔ ∀ i u, M.mem i μ → Rd_entry_d i u g → M.mem u μ) := by
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  obtainₛ f,hf := ⟪g ↾ μ⟫ using J
  have fn₀ := hf.isSetFunctionFromTo map.1.1 (tv μ μV)
  have fn : M.IsSetFunctionFromTo J f μ ν := ⟨fn₀.1,fn₀.2.1,fun i hi => by
    obtain ⟨u,_,iu⟩ := fn₀.2.2 i hi
    exact ⟨u,(map.member_l J z hw src dst ((hf.2 i u).mp iu).2 eμ).mp hi,iu⟩⟩
  obtainₛ B,hB := ⟪ranₛ(f)⟫ using J
  obtainₛ θ,hθ := ⟪⋃B⟫
  have oθ := Structure.IsOrdinal.of_union (ZF.modelsKP z) hθ (fun u hu => by
    obtain ⟨i,iu⟩ := (hB u).mp hu
    exact rν.1.1.mem (fn.output_mem_of_pairMember iu))
  have cut (x : M.Domain) : M.mem x θ ↔ ∃ i u, M.mem i μ ∧ Rd_entry_d i u g ∧ M.mem x u := by
    constructor
    · intro hx
      obtain ⟨u,hu,xu⟩ := (hθ x).mp hx
      obtain ⟨i,iu⟩ := (hB u).mp hu
      exact ⟨i,u,fn.input_mem_of_pairMember iu,((hf.2 i u).mp iu).2,xu⟩
    · rintro ⟨i,u,hi,eu,xu⟩
      exact (hθ x).mpr ⟨u,(hB u).mpr ⟨i,(hf.2 i u).mpr ⟨hi,eu⟩⟩,xu⟩
  have below (i u : M.Domain) (hi : M.mem i μ) (eu : Rd_entry_d i u g) : M.mem u θ := by
    obtain ⟨k,hk,ik⟩ := rμ.isLimitOrdinal.2.2 i hi
    obtain ⟨v,_,ev⟩ := map.1.1.2.2 k (tv μ μV k hk)
    exact (cut u).mpr ⟨k,v,hk,ev,(map.member_l J z hw src dst eu ev).mp ik⟩
  obtain ⟨v,vν,bnd⟩ := ZF.ord_range_bound_l J z rν jump
    (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
  have θν := ordinal_down_l (ZF.modelsKP z) oθ rν.1.1 (fun x hx => by
    obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
    exact (rν.1.1.mem vν).transitive u
      (bnd.output_mem_of_pairMember ((hf.2 i u).mpr ⟨hi,eu⟩)) x xu) vν
  have μθ (i : M.Domain) (hi : M.mem i μ) : M.mem i θ := by
    obtain ⟨k,hk,ik⟩ := rμ.isLimitOrdinal.2.2 i hi
    obtain ⟨u,_,eu⟩ := map.1.1.2.2 k (tv μ μV k hk)
    exact (cut i).mpr ⟨k,u,hk,eu,map.ordinal_le_l z hw tv tw src dst eu (rμ.1.1.mem hk) i ik⟩
  have lθ : M.IsLimitOrdinal θ := ⟨oθ,rμ.isLimitOrdinal.2.1.imp (fun i hi => μθ i hi),
    fun x hx => by
      obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
      exact ⟨u,below i u hi eu,xu⟩⟩
  have val : M.IsOrdinalValuedSequence J f μ := ⟨⟨rμ.1.1,fn.1,fn.2.1⟩,fun _ _ u iu =>
    rν.1.1.mem (fn.output_mem_of_pairMember iu)⟩
  have inc : M.IsCofinalNondecreasingOrdinalSequence J f μ θ :=
    ⟨lθ,⟨val,fun i _ k _ ik u v iu kv => .inr
      ((map.member_l J z hw src dst ((hf.2 i u).mp iu).2 ((hf.2 k v).mp kv).2).mp ik)⟩,
      ⟨oθ,val,B,hB,hθ⟩,fun i hi u iu => below i u hi ((hf.2 i u).mp iu).2⟩
  obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z lθ
  have cfθ : M.IsCofinality J μ θ := (inc.cofinality_eq_lengthCofinality z J rμ cf).symm ▸ cf
  refine ⟨θ,θν,cfθ,cut,?_,?_,?_⟩
  · intro C C' club eC
    have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
    have t := bd (oc_club_m (.bound 0 : Term 2) (.bound 1)) (oc_club_delta_l ..) (by decide)
      (⟨Fin.cases μ (fun _ => C),fun _ => μ⟩ : Env M 2)
      (⟨Fin.cases ν (fun _ => C'),fun _ => ν⟩ : Env M 2) (Fin.cases eμ (fun _ => eC))
    rw [oc_club_sat_l,oc_club_sat_l] at t
    apply (t.mp club).mem_of_limit_subset_l lθ θν
    intro x hx
    obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
    obtain ⟨k,kC,ik⟩ := club.2 i hi
    have hk := club.1.1 k kC
    obtain ⟨v,_,ev⟩ := map.1.1.2.2 k (tv μ μV k hk)
    have vt := below k v hk ev
    exact ⟨v,vt,(oθ.mem vt).transitive u ((map.member_l J z hw src dst eu ev).mp ik) x xu,
      (map.member_l J z hw src dst ev eC).mp kC⟩
  · refine ⟨fun reg => ?_,fun eq => eq.symm ▸ rμ⟩
    exact (inc.cofinality_eq_lengthCofinality z J rμ reg).symm
  · refine ⟨fun eq i u hi eu => eq ▸ below i u hi eu,fun closed => ?_⟩
    apply z.1.eq_of_same_members
    intro x
    refine ⟨fun hx => ?_,μθ x⟩
    obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
    exact rμ.1.1.transitive u (closed i u hi eu) x xu

#print axioms regular_image_supremum_seed

end Goldberg.Internal
