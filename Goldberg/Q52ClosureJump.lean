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
end Goldberg.Internal
