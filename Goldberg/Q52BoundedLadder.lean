import Goldberg.Q52OmegaClubCoding
import Goldberg.FixedSamples
import Goldberg.Q52ClubMaster
import Goldberg.Q52FixedStratum
import Goldberg.Q52StratumParameters

/-! A moved ordinal in a fixed omega-club yields a countable-cofinality
fixed point with a final interval containing no fixed ordinals. This
gives an obstruction to short ladders that are genuinely fixed by the
same rank map, not merely an existence claim about some ladder. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Internal iteration of the ordinal restriction of the actual rank
graph. Every iterate is moved and belongs to the fixed omega-club.
The supremum of its range is fixed, and no fixed point lies between the
starting ordinal (inclusive) and that supremum (exclusive). -/
theorem fixed_club_moved_orbit_gap {ω δ ρ V c R g C a a' : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (ed : Rd_entry_d δ δ g) (ec : Rd_entry_d C C g)
    (club : OmegaClub J ω δ C) (ac : M.mem a C)
    (ea : Rd_entry_d a a' g) (move : M.mem a a') :
    ∃ b, M.mem b C ∧ M.IsCofinality J ω b ∧ Rd_entry_d b b g ∧ M.mem a b ∧
      ∀ t, M.mem t b → (t = a ∨ M.mem a t) → ¬ Rd_entry_d t t g := by
  let kp := ZF.modelsKP z
  let tr := v_transitive_l J rk
  have dv := map.1.1.input_mem_of_pairMember ed
  have od := reg.1.1
  obtain ⟨r,_,fr,rd⟩ := graph_restriction_mem_rank z rk lim dv dv (tr δ dv)
    (fn0_of_function_l kp map.1.1)
    (graph_maps_members (graphDelta0_of_smap z hw tr tr src src map) ed)
  obtain ⟨f,ff,start,next⟩ := ZFC.iterate_l J z hw (fn0_function_l kp fr) (club.1 a ac)
  have link i k x y (s : M.SuccessorOf k i) (ix : M.PairMember J i x f)
      (ky : M.PairMember J k y f) : Rd_entry_d x y g :=
    ((rd x y).mp (next i k x y s ix ky)).2
  have good : ∀ n, M.mem n ω → ∀ x, M.PairMember J n x f →
      M.mem x C ∧ ∀ y, Rd_entry_d x y g → M.mem x y := by
    apply hw.induction
    · obtainₛ D,hD := ⟪n ∈ ω | ∀ x, rd_entry0_sat_l(n,x,f) →
          x ∈ C ∧ ∀ y, rd_entry0_sat_l(x,y,g) → x ∈ y⟫ using J
      exact ⟨D,hD⟩
    · intro e empty x ex
      have eq := ff.1.2 e x a ex (start e empty)
      subst x
      exact ⟨ac,fun y e' => (map.1.1.1.2 a a' y ea e') ▸ move⟩
    · intro i iω ih k suc y ky
      obtain ⟨x,_,ix⟩ := ff.2.2 i iω
      have xy := link i k x y suc ix ky
      obtain ⟨xc,moved⟩ := ih x ix
      exact ⟨(map.member_l J z hw src src xy ec).mp xc,
        fun v yv => (map.member_l J z hw src src xy yv).mp (moved y xy)⟩
  have strictStep i k x y (s : M.SuccessorOf k i) (ix : M.PairMember J i x f)
      (ky : M.PairMember J k y f) : M.mem x y :=
    (good i (ff.input_mem_of_pairMember ix) x ix).2 y (link i k x y s ix ky)
  have inc : ∀ j, M.mem j ω → ∀ i, M.mem i j → ∀ x y,
      M.PairMember J i x f → M.PairMember J j y f → M.mem x y := by
    apply hw.induction
    · obtainₛ D,hD := ⟪j ∈ ω | ∀ i ∈ j, ∀ x y,
        Formula.satisfies_orderedPairMem_iff(i,x,f) →
        Formula.satisfies_orderedPairMem_iff(j,y,f) → x ∈ y⟫ using J
      exact ⟨D,hD⟩
    · intro e empty i hi
      exact (empty i hi).elim
    · intro j hj ih k suc i hi x y ix ky
      obtain ⟨t,ht,jt⟩ := ff.2.2 j hj
      have ty := strictStep j k t y suc jt ky
      rcases (suc i).mp hi with ij | same
      · exact (od.mem (ff.output_mem_of_pairMember ky)).transitive t ty x (ih i ij x t ix jt)
      · have eq := z.1.eq_of_same_members i j same
        subst i
        exact ff.1.2 j x t ix jt ▸ ty
  have strict : MasterStrictMap z f ω δ :=
    ⟨ff,fun i j x y ij ix jy => inc j (ff.input_mem_of_pairMember jy) i ij x y ix jy⟩
  have oreg : M.IsRegularCardinal J ω := by
    let lw := hw.isLimitOrdinal kp
    exact (ZF.cf_omega_countable_l J z hw).mpr
      ⟨ω,⟨lw,fun _ h => h,fun n => ⟨fun nω => lw.2.2 n nω,
        fun ⟨i,iw,ni⟩ => lw.1.transitive i iw n ni⟩⟩,
        ZF.exists_inclusionInjection z J (show M.MemberSubset ω ω from fun _ h => h)⟩
  obtain ⟨b,bd,cf,_,cut,below⟩ := master_range_sup z oreg reg wd strict
  have bc : M.mem b C := club.2.2 b bd cf.hasCofinalSequence (fun t tb => by
    obtain ⟨i,x,iw,ix,tx⟩ := (cut t).mp tb
    exact ⟨x,below i x ix,tx,(good i iw x ix).1⟩)
  obtainₛ A,ar := ⟪ranₛ(f)⟫ using J
  have union : M.IsUnionOf b A := fun t => by
    rw [cut t]
    constructor
    · rintro ⟨i,x,_,ix,tx⟩
      exact ⟨x,(ar x).mpr ⟨i,ix⟩,tx⟩
    · rintro ⟨x,xA,tx⟩
      obtain ⟨i,ix⟩ := (ar x).mp xA
      exact ⟨i,x,ff.input_mem_of_pairMember ix,ix,tx⟩
  have be := smap_fixes_countable_union z hw wd od rk lim src map ed bd ff ar union
    (fun x y xA xy => by
      obtain ⟨i,ix⟩ := (ar x).mp xA
      obtain ⟨k,suc,kw⟩ := hw.1.2 i (ff.input_mem_of_pairMember ix)
      obtain ⟨v,_,kv⟩ := ff.2.2 k kw
      have xv := link i k x v suc ix kv
      have eq := map.1.1.1.2 x y v xy xv
      intro u uy
      exact (od.mem bd).transitive v (below k v kv) u (eq ▸ uy))
  obtain ⟨zero,ze,zw⟩ := hw.1.1
  have ab := below zero a (start zero ze)
  refine ⟨b,bc,cf,be,ab,fun t tb hAt tf => ?_⟩
  have at' : M.mem a t := by
    rcases hAt with eq | at'
    · subst t
      exact (KP.mem_irrefl_d kp a ((map.1.1.1.2 a a' a ea tf) ▸ move)).elim
    · exact at'
  have belowT : ∀ n, M.mem n ω → ∀ x, M.PairMember J n x f → M.mem x t := by
    apply hw.induction
    · obtainₛ D,hD := ⟪n ∈ ω | ∀ x, rd_entry0_sat_l(n,x,f) → x ∈ t⟫ using J
      exact ⟨D,hD⟩
    · intro e empty x ex
      exact (ff.1.2 e x a ex (start e empty)).symm ▸ at'
    · intro i iw ih k suc y ky
      obtain ⟨x,_,ix⟩ := ff.2.2 i iw
      exact (map.member_l J z hw src src (link i k x y suc ix ky) tf).mp (ih x ix)
  obtain ⟨i,x,iw,ix,tx⟩ := (cut t).mp tb
  exact KP.mem_irrefl_d kp t ((od.mem (od.transitive b bd t tb)).transitive x (belowT i iw x ix) t tx)

/-- A club fixed as a set cannot be fixed pointwise by the actual
rank map when its regular carrier contains the critical point. -/
theorem fixed_omegaClub_has_moved_member {ω δ ρ V c R g C k k' : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (ed : Rd_entry_d δ δ g) (ec : Rd_entry_d C C g)
    (club : OmegaClub J ω δ C) (kd : M.mem k δ)
    (ek : Rd_entry_d k k' g) (move : M.mem k k')
    (fixed : ∀ i, M.mem i k → Rd_entry_d i i g) :
    ∃ a a', M.mem a C ∧ Rd_entry_d a a' g ∧ M.mem a a' := by
  let kp := ZF.modelsKP z
  let tr := v_transitive_l J rk
  have dv := map.1.1.input_mem_of_pairMember ed
  have od := reg.1.1
  apply Classical.byContradiction
  intro no
  have fixC : ∀ a, M.mem a C → Rd_entry_d a a g := by
    intro a ac
    obtain ⟨a',_,ea⟩ := map.1.1.2.2 a (tr C (map.1.1.input_mem_of_pairMember ec) a ac)
    rcases od.compare_eq_l z.1 (club.1 a ac) (club.1 a' ((map.member_l J z hw src src ea ec).mp ac)) with eq | ab | ba
    · exact eq.symm ▸ ea
    · exact (no ⟨a,a',ac,ea,ab⟩).elim
    · exact (KP.mem_irrefl_d kp a' (map.ordinal_le_l z hw tr tr src src ea (od.mem (club.1 a ac)) a' ba)).elim
  obtain ⟨f,fb⟩ := omegaClub_equinumerous z reg club
  have ff := fb.1.1
  have fV := v_relation_mem_l J rk lim dv (F := f) (fun p hp => by
    obtain ⟨a,b,pair⟩ := ff.1.1 p hp
    have ab : M.PairMember J a b f := ⟨p,pair,hp⟩
    exact ⟨a,club.1 a (ff.input_mem_of_pairMember ab),b,ff.output_mem_of_pairMember ab,pair⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have full := graphFull_of_smap_surjection z tr map
    (graphDelta0_of_smap z hw tr tr src src map) ec ed ef (fn0_of_function_l kp ff) fb.2
    (fun x hx => ⟨x,hx,fixC x hx⟩)
  obtain ⟨t,td,tk⟩ := full k kd
  rcases od.compare_eq_l z.1 td kd with eq | lt | gt
  · subst t
    have e := map.1.1.1.2 k k' k ek tk
    exact KP.mem_irrefl_d kp k (e ▸ move)
  · have e := map.1.1.1.2 t t k (fixed t lt) tk
    exact KP.mem_irrefl_d kp k (e ▸ lt)
  · exact KP.mem_irrefl_d kp k (map.ordinal_le_l z hw tr tr src src tk (od.mem td) k gt)

/-- An ordinal subset fixed as a set and covered pointwise by the graph's
image is fixed memberwise. The least counterexample is chosen internally. -/
theorem full_fixed_ordinal_subset_pointwise {ω δ ρ V c R g S : M.Domain}
    (hw : M.IsOmega ω) (od : M.IsOrdinal δ)
    (rk : V_d J ρ V) (src : Smem_d J c V R)
    (map : Smap_d J ω c c V V g)
    (sub : M.MemberSubset S δ) (_ss : Rd_entry_d S S g)
    (full : GraphFull (M := M) S S g) :
    ∀ t, M.mem t S → Rd_entry_d t t g := by
  let kp := ZF.modelsKP z
  let tr := v_transitive_l J rk
  intro t tS
  apply Classical.byContradiction
  intro bad
  obtainₛ B,hB := ⟪x ∈ S | ¬ rd_entry0_sat_l(x,x,g)⟫ using J
  obtain ⟨a,aB,least⟩ := od.least_eq_l z.1 (fun x hx => sub x ((hB x).mp hx).1)
    ⟨t,(hB t).mpr ⟨tS,bad⟩⟩
  obtain ⟨x,xS,xa⟩ := full a ((hB a).mp aB).1
  have xs := sub x xS
  have as' := sub a ((hB a).mp aB).1
  rcases od.compare_eq_l z.1 xs as' with eq | lt | gt
  · exact ((hB a).mp aB).2 (eq ▸ xa)
  · have nx : ¬ M.mem x B := fun xB => by
      rcases least x xB with eq | ge
      · exact KP.mem_irrefl_d kp a (eq ▸ lt)
      · exact KP.mem_irrefl_d kp a ((od.mem as').transitive x lt a ge)
    have xx : Rd_entry_d x x g := Classical.byContradiction
      (fun nx' => nx ((hB x).mpr ⟨xS,nx'⟩))
    have e := map.1.1.1.2 x x a xx xa
    exact KP.mem_irrefl_d kp a (e ▸ lt)
  · exact KP.mem_irrefl_d kp a (map.ordinal_le_l z hw tr tr src src xa (od.mem xs) a gt)

/-- No actual short-ladder graph can be fixed by the very same
rank embedding that fixes the regular carrier and omega-club domain.
The graph's rows need only be covered by an actual ordinal smaller
than the critical point. The crucial parameter fixation is explicit. -/
theorem no_fixed_bounded_ladders {ω δ ρ V c R g C L k k' : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (ed : Rd_entry_d δ δ g) (ec : Rd_entry_d C C g) (eL : Rd_entry_d L L g)
    (club : OmegaClub J ω δ C) (kd : M.mem k δ)
    (ek : Rd_entry_d k k' g) (move : M.mem k k')
    (fixed : ∀ i, M.mem i k → Rd_entry_d i i g)
    (functional : ∀ b S T, M.PairMember J b S L → M.PairMember J b T L → S = T)
    (rows : ∀ b, M.mem b C → M.IsCofinality J ω b →
      ∃ S τ f, M.PairMember J b S L ∧ M.IsCofinalSubset S b ∧ M.mem τ k ∧
        M.IsSetFunctionFromTo J f τ S ∧ M.IsSetSurjectiveOnto J f τ S) : False := by
  let kp := ZF.modelsKP z
  let tr := v_transitive_l J rk
  have dv := map.1.1.input_mem_of_pairMember ed
  have od := reg.1.1
  obtain ⟨a,a',ac,ea,moved⟩ :=
    fixed_omegaClub_has_moved_member z hw reg rk lim src map ed ec club kd ek move fixed
  obtain ⟨b,bc,cf,eb,ab,gap⟩ :=
    fixed_club_moved_orbit_gap z hw wd reg rk lim src map ed ec club ac ea moved
  obtain ⟨S,τ,f,bS,co,τk,ff,onto⟩ := rows b bc cf
  have sδ := fun x xS => od.transitive b (club.1 b bc) x (co.2.1 x xS)
  have sV := v_subset_mem_l J rk dv sδ
  obtain ⟨S',_,eS⟩ := map.1.1.2.2 S sV
  have bS' := (map.entry_l z hw tr tr src src eb eS eL).mp bS
  obtain rfl := functional b S' S bS' bS
  have τδ := od.transitive k kd τ τk
  have fV := v_relation_mem_l J rk lim dv (F := f) (fun p hp => by
    obtain ⟨i,x,pair⟩ := ff.1.1 p hp
    have ix : M.PairMember J i x f := ⟨p,pair,hp⟩
    exact ⟨i,od.transitive τ τδ i (ff.input_mem_of_pairMember ix),
      x,sδ x (ff.output_mem_of_pairMember ix),pair⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have all := graphFull_of_smap_surjection z tr map
    (graphDelta0_of_smap z hw tr tr src src map) (fixed τ τk) eS ef
    (fn0_of_function_l kp ff) onto
    (fun i iτ => ⟨i,iτ,fixed i ((od.mem kd).transitive τ τk i iτ)⟩)
  obtain ⟨t,tS,at'⟩ := (co.2.2 a).mp ab
  exact gap t (co.2.1 t tS) (.inr at')
    (full_fixed_ordinal_subset_pointwise z hw od rk src map sδ eS all t tS)

/-- A single parameter-free definition of the triple (carrier, club,
short-ladder graph) suffices: all three are fixed in one genuine
finite-reflection rank. This explicitly avoids inferring fixation of
an arbitrary set of ordinals from ordinary rank Berkeley. -/
theorem no_canonical_bounded_ladders {ω lam δ τ C L : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ld : M.MemberSubset lam δ) (reg : M.IsRegularCardinal J δ)
    (τl : M.mem τ lam) (club : OmegaClub J ω δ C)
    (φ : Formula 1 3) (closed : φ.FreeClosed)
    (read : Formula.satisfies (triple M δ C L) φ)
    (unique : ∀ δ' C' L', Formula.satisfies (triple M δ' C' L') φ →
      δ' = δ ∧ C' = C ∧ L' = L)
    (functional : ∀ b S T, M.PairMember J b S L → M.PairMember J b T L → S = T)
    (rows : ∀ b, M.mem b C → M.IsCofinality J ω b →
      ∃ S ν f, M.PairMember J b S L ∧ M.IsCofinalSubset S b ∧ M.MemberSubset ν τ ∧
        M.IsOrdinal ν ∧ M.IsSetFunctionFromTo J f ν S ∧ M.IsSetSurjectiveOnto J f ν S) :
    False := by
  obtainₛ A,hA := ⟪{δ,C}⟫
  obtainₛ B,hB := ⟪{L,lam}⟫
  obtainₛ p,hp := ⟪{A,B}⟫
  let code : Lr_formula := ⟨3,φ,closed⟩
  obtain ⟨α,V,rk,lim,pV,reflect⟩ := ZF.lr_finite_l J z [code] p
  have tr := v_transitive_l J rk
  have AV := tr p pV A ((hp A).mpr (.inl rfl))
  have BV := tr p pV B ((hp B).mpr (.inr rfl))
  have dV := tr A AV δ ((hA δ).mpr (.inl rfl))
  have CV := tr A AV C ((hA C).mpr (.inr rfl))
  have LV := tr B BV L ((hB L).mpr (.inl rfl))
  have lα := ZF.v_ordinal_height_l z rk rb.1 (tr B BV lam ((hB lam).mpr (.inr rfl)))
  obtain ⟨c,R,g,k,k',src,map,τk,kl,ek,move,ok,fixed⟩ := rb.2.2 τ τl α V lα rk
  obtain ⟨δ',_,ed⟩ := map.1.1.2.2 δ dV
  obtain ⟨C',_,ec⟩ := map.1.1.2.2 C CV
  obtain ⟨L',_,eL⟩ := map.1.1.2.2 L LV
  have transfer := graph_reflected_transfer z hw tr src map φ closed (reflect code (by simp))
    (triple M δ C L) (triple M δ' C' L')
    (Fin.cases ed (Fin.cases ec (Fin.cases eL (fun i => Fin.elim0 i))))
  obtain ⟨rfl,rfl,rfl⟩ := unique δ' C' L' (transfer.mp read)
  refine no_fixed_bounded_ladders z hw (ld ω rb.2.1) reg rk lim src map ed ec eL
    club (ld k kl) ek move fixed functional (fun b bc cf => ?_)
  obtain ⟨S,ν,f,bS,co,sub,on,ff,onto⟩ := rows b bc cf
  exact ⟨S,ν,f,bS,co,ordinal_down_l (ZF.modelsKP z) on ok sub τk,ff,onto⟩

#print axioms no_canonical_bounded_ladders
#print axioms fixed_club_moved_orbit_gap
#print axioms fixed_omegaClub_has_moved_member
#print axioms full_fixed_ordinal_subset_pointwise
#print axioms no_fixed_bounded_ladders
end Goldberg.Internal
