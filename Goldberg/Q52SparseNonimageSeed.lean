import Goldberg.Q52SharpSpectrum
import Goldberg.Q52MahloOrderType
import Goldberg.Q52RegularStructure
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section Syntax
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SparsePrefixSup / sparsePrefixSup_m[𝒞] (f t a) in M using I :=
  ⟪∀ x, x ∈ a ↔ ∃ i ∈ t, ∃ y, rd_entry0_sat_l(i,y,f) ∧ x ∈ y⟫
set_predicate HasSparseLimitPrefix / hasSparseLimitPrefix_m[𝒞] (f d a) in M using I :=
  ⟪∃ t ∈ d, Formula.satisfies_isLimitOrdinal_iff(t) ∧ SparsePrefixSup(f,t,a)⟫
set_predicate SingularSeedSucc / singularSeedSucc_m[𝒞] (a b) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(a) ∧ Formula.satisfies_isCardinal_iff(b) ∧ a ∈ b ∧
    ∀ c, Formula.satisfies_isCardinal_iff(c) → a ∈ c → b = c ∨ b ∈ c⟫
set_predicate HasSingularSeedPred / hasSingularSeedPred_m[𝒞] (b) in M using I :=
  ⟪∃ a ∈ b, SingularSeedSucc(a,b)⟫
set_predicate LeastSeedRB / leastSeedRB_m[𝒞] (ω l) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,l) ∧ ∀l' ∈ l, ¬ OrdinaryRankBerkeley(ω,l')⟫
end Syntax

include z in
private theorem singularSeedSucc_iff {a b : M.Domain} :
    SingularSeedSucc J a b ↔ M.IsCardinal J a ∧ M.IsCardinalSuccessor J b a := by
  constructor
  · rintro ⟨cb,ca,ab,h⟩
    exact ⟨cb,ca,ab,fun c hc ac => (h c hc ac).elim
      (fun e => .inl (z.1.eq_of_same_members b c e)) Or.inr⟩
  · rintro ⟨cb,ca,ab,h⟩
    exact ⟨cb,ca,ab,fun c hc ac => (h c hc ac).elim
      (fun e => .inl (fun x => e ▸ Iff.rfl)) Or.inr⟩

private theorem sparse_limit_prefix_sup
    {ω b d f t : M.Domain} (od : M.IsOrdinal d)
    (td : M.mem t d) (lt : M.IsLimitOrdinal t)
    (sb : SparseBlock J ω b d f) :
    ∃ a, SparsePrefixSup (M := M) f t a ∧ M.IsLimitOrdinal a ∧
      M.mem b a ∧ AlmostSupercompactLimit z ω a ∧
      (∀ i x, M.mem i t → M.PairMember J i x f → M.mem x a) ∧
      ∃ g, M.IsCofinalNondecreasingOrdinalSequence J g t a := by
  obtain ⟨good,inc⟩ := sparse_block_outputs z sb
  obtainₛ R,rr := ⟪f ↾ t⟫ using J
  obtain ⟨D,rd⟩ := ZF.exists_range_of_setFunction z J sb.1.2.1 sb.1.2.2
  have ff : M.IsSetFunctionFromTo J f d D :=
    ⟨sb.1.2.1,sb.1.2.2,fun i id => by
      obtain ⟨x,ix⟩ := (sb.1.2.2 i).mp id
      exact ⟨x,(rd x).mpr ⟨i,ix⟩,ix⟩⟩
  have rf := rr.isSetFunctionFromTo ff (od.transitive t td)
  obtainₛ B,hB := ⟪ranₛ(R)⟫ using J
  obtainₛ a,ha := ⟪⋃B⟫
  have oa := Structure.IsOrdinal.of_union (ZF.modelsKP z) ha (fun y hy => by
    obtain ⟨i,iy⟩ := (hB y).mp hy
    exact (good i y ((rr.2 i y).mp iy).2).2.1.1.1)
  have cut : SparsePrefixSup (M := M) f t a := fun x => by
    constructor
    · intro xa
      obtain ⟨y,yB,xy⟩ := (ha x).mp xa
      obtain ⟨i,iy⟩ := (hB y).mp yB
      exact ⟨i,rf.input_mem_of_pairMember iy,y,((rr.2 i y).mp iy).2,xy⟩
    · rintro ⟨i,it,y,iy,xy⟩
      exact (ha x).mpr ⟨y,(hB y).mpr ⟨i,(rr.2 i y).mpr ⟨it,iy⟩⟩,xy⟩
  have below i x (it : M.mem i t) (ix : M.PairMember J i x f) : M.mem x a := by
    obtain ⟨j,jt,ij⟩ := lt.2.2 i it
    obtain ⟨y,_,jy⟩ := ff.2.2 j (od.transitive t td j jt)
    exact (cut x).mpr ⟨j,jt,y,jy,inc i j x y ix jy ij⟩
  obtain ⟨i,it⟩ := lt.2.1
  obtain ⟨x,_,ix⟩ := ff.2.2 i (od.transitive t td i it)
  have ba := (cut b).mpr ⟨i,it,x,ix,(good i x ix).1⟩
  have la : M.IsLimitOrdinal a := ⟨oa,⟨b,ba⟩,fun x xa => by
    obtain ⟨i,it,y,iy,xy⟩ := (cut x).mp xa
    exact ⟨y,below i y it iy,xy⟩⟩
  have asc : AlmostSupercompactLimit z ω a := by
    intro ξ ρ V A ξa aρ hV lim AV
    obtain ⟨i,it,x,ix,ξx⟩ := (cut ξ).mp ξa
    obtain ⟨j,jt,ij⟩ := lt.2.2 i it
    obtain ⟨y,_,jy⟩ := ff.2.2 j (od.transitive t td j jt)
    obtain ⟨ry,nmy,η,oη,wη,ley,ascη,gap⟩ := (good j y jy).2
    have xy := inc i j x y ix jy ij
    have xη : M.mem x η := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (good i x ix).2.1.1.1 oη with eq | lt' | gt
      · exact (gap x xy (good i x ix).2.1 (good i x ix).2.2.1 (eq ▸ fun _ h => h)).elim
      · exact lt'
      · exact (gap x xy (good i x ix).2.1 (good i x ix).2.2.1
          ((good i x ix).2.1.1.1.transitive η gt)).elim
    have ηa : M.mem η a := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oη (good j y jy).2.1.1.1 with eq | lt' | gt
      · exact eq.symm ▸ below j y jt jy
      · exact oa.transitive y (below j y jt jy) η lt'
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) y (ley y gt)).elim
    obtain ⟨β,U,c,d,R,T,g,B,βη,rest⟩ := ascη ξ (oη.transitive x xη ξ ξx) ρ V A
      (lim.1.transitive a aρ η ηa) hV lim AV
    exact ⟨β,U,c,d,R,T,g,B,oa.transitive η ηa β βη,rest⟩
  have val : M.IsOrdinalValuedSequence J R t :=
    ⟨⟨lt.1,rf.1,rf.2.1⟩,fun i _ y iy => (good i y ((rr.2 i y).mp iy).2).2.1.1.1⟩
  have cof : M.IsCofinalNondecreasingOrdinalSequence J R t a :=
    ⟨la,⟨val,fun i _ j _ ij x y ix jy => .inr
      (inc i j x y ((rr.2 i x).mp ix).2 ((rr.2 j y).mp jy).2 ij)⟩,
      ⟨oa,val,B,hB,ha⟩,fun i it y iy => below i y it ((rr.2 i y).mp iy).2⟩
  exact ⟨a,cut,la,ba,asc,below,R,cof⟩
end Goldberg.Internal

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private noncomputable abbrev leastRbSeedFormula : Lr_formula :=
  ⟨2,leastSeedRB_m kpair_convention_l (.bound 0) (.bound 1),
    leastSeedRB_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) rfl rfl⟩
private noncomputable abbrev sparseSeedBlockFormula : Lr_formula :=
  ⟨4,sparseBlock_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3),
    sparseBlock_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) rfl rfl rfl rfl⟩
private noncomputable abbrev prefixSeedFormula : Lr_formula :=
  ⟨3,sparsePrefixSup_m (.bound 0) (.bound 1) (.bound 2),by decide⟩
private noncomputable abbrev limitSeedFormula : Lr_formula :=
  ⟨3,hasSparseLimitPrefix_m (.bound 0) (.bound 1) (.bound 2),by decide⟩
private noncomputable abbrev succSeedFormula : Lr_formula :=
  ⟨2,singularSeedSucc_m kpair_convention_l (.bound 0) (.bound 1),by decide⟩
private noncomputable abbrev predSeedFormula : Lr_formula :=
  ⟨1,hasSingularSeedPred_m kpair_convention_l (.bound 0),by decide⟩

include z in
private theorem packSeedParameters (w : M.Domain) (xs : List M.Domain) :
    ∃ p, ∀ V, M.TransitiveSet V → M.mem p V → ∀ x ∈ xs, M.mem x V := by
  induction xs with
  | nil => exact ⟨w,fun _ _ _ _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtainₛ t,ht := ⟪{x,p}⟫
    refine ⟨t,fun V tr tV y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact tr t tV y ((ht y).mpr (.inl rfl))
    · exact hp V tr (tr t tV p ((ht p).mpr (.inr rfl))) y h

private theorem least_seed_rb_exists {ω l : M.Domain} (rb : OrdinaryRankBerkeley J ω l) :
    ∃ k, LeastSeedRB J ω k := by
  obtainₛ s,hs := ⟪succₛ(l)⟫
  have os := KP.successor_isOrdinal (ZF.modelsKP z) rb.1 hs
  obtainₛ D,hd := ⟪a ∈ s | OrdinaryRankBerkeley(ω,a)⟫ using J
  obtain ⟨k,kD,min⟩ := os.least_eq_l z.1 (fun x hx => ((hd x).mp hx).1)
    ⟨l,(hd l).mpr ⟨hs.predecessor_mem,rb⟩⟩
  refine ⟨k,((hd k).mp kD).2,fun r rk h => ?_⟩
  have kS := ((hd k).mp kD).1
  rcases min r ((hd r).mpr ⟨os.transitive k kS r rk,h⟩) with eq | lt
  · exact KP.mem_irrefl_d (ZF.modelsKP z) k (eq ▸ rk)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) k ((os.mem kS).transitive r rk k lt)

include z in
private theorem seed_rb_limit {ω l : M.Domain} (rb : OrdinaryRankBerkeley J ω l) :
    M.IsLimitOrdinal l := by
  refine ⟨rb.1,⟨ω,rb.2.1⟩,fun i il => ?_⟩
  obtainₛ s,hs := ⟪succₛ(l)⟫
  obtain ⟨V,hV⟩ := ZF.v_exists_l J z (KP.successor_isOrdinal (ZF.modelsKP z) rb.1 hs)
  obtain ⟨c,R,g,k,k',src,map,ik,kl,crit,moved,ok,fix⟩ := rb.2.2 i il s V hs.predecessor_mem hV
  exact ⟨k,kl,ik⟩

private theorem seed_succ_moves {ω ρ V c R j x x' s s' : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J ρ V) (src : Smem_d J c V R)
    (map : Smap_d J ω c c V V j) (ex : Rd_entry_d x x' j) (es : Rd_entry_d s s' j)
    (ss : M.SuccessorOf s x) : M.SuccessorOf s' x' := by
  let tr := v_transitive_l J hV
  have transfer := smap_delta_l J z hw tr tr src src map
    (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (by decide) (KP.succ0_delta_l ..)
    ⟨Fin.cases s (fun _ => x),fun _ => x⟩
    ⟨Fin.cases s' (fun _ => x'),fun _ => x'⟩ (Fin.cases es (fun _ => ex))
  rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at transfer
  exact transfer.mp ss

/-- A genuine fixed sparse block long enough to contain the images of
its high regular rows. Reflection is applied only to finitely many
specified formulas; there is no reflected truth predicate for V. -/
private theorem fixed_sparse_seed_block
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ l d f ρ V c R j κ κ',
      LeastSeedRB J ω l ∧ SparseBlock J ω l d f ∧
      M.IsOrdinal d ∧ M.mem l d ∧ V_d J ρ V ∧ M.IsLimitOrdinal ρ ∧
      Smem_d J c V R ∧ Smap_d J ω c c V V j ∧
      Rd_entry_d d d j ∧ Rd_entry_d f f j ∧ Rd_entry_d κ κ' j ∧
      M.mem κ κ' ∧ M.mem ω κ ∧ M.mem κ l ∧ M.IsOrdinal κ ∧
      (∀ x, M.mem x κ → Rd_entry_d x x j) ∧
      (∀ k, M.mem k l → ∀ x, M.PairMember J k x f → M.mem x d) ∧
      Lr_reflect_d prefixSeedFormula.snd.val V ∧
      Lr_reflect_d limitSeedFormula.snd.val V ∧
      Lr_reflect_d succSeedFormula.snd.val V ∧
      Lr_reflect_d predSeedFormula.snd.val V := by
  obtain ⟨l,lr⟩ := least_seed_rb_exists z rb
  have rl := lr.1
  have ol := rl.1
  obtainₛ s,hs := ⟪succₛ(l)⟫
  have os := KP.successor_isOrdinal (ZF.modelsKP z) ol hs
  obtain ⟨f₀,b₀,u₀⟩ := sparse_block_exists_unique z hw rl ol os
  obtain ⟨_,inc₀⟩ := sparse_block_outputs z b₀
  obtain ⟨d,ldedge⟩ := (b₀.1.2.2 l).mp hs.predecessor_mem
  have ld := ((sparse_block_outputs z b₀).1 l d ldedge).1
  have od := ((sparse_block_outputs z b₀).1 l d ldedge).2.1.1.1
  obtain ⟨f1,B1,U1⟩ := sparse_block_exists_unique z hw rl ol od
  -- Relate the two independently canonical initial enumerations.
  have sd : M.MemberSubset s d := by
    intro x xs
    rcases (hs x).mp xs with xl | xe
    · exact od.transitive l ld x xl
    · exact (z.1.eq_of_same_members x l xe).symm ▸ ld
  obtainₛ f',fr := ⟪f1 ↾ s⟫ using J

  have b'' : SparseBlock J ω l s f' := by
    have rf : M.IsSequenceOfLength J f' s := ⟨os,⟨fr.1,fun i a c ia ic =>
      B1.1.2.1.2 i a c ((fr.2 i a).mp ia).2 ((fr.2 i c).mp ic).2⟩,
      fun i => ⟨fun is => by
        obtain ⟨x,ix⟩ := (B1.1.2.2 i).mp (sd i is)
        exact ⟨x,(fr.2 i x).mpr ⟨is,ix⟩⟩,
      fun ⟨x,ix⟩ => ((fr.2 i x).mp ix).1⟩⟩
    refine ⟨rf,fun i is r ir => ?_⟩
    obtain ⟨h,hr,step⟩ := B1.2 i (sd i is) r ((fr.2 i r).mp ir).2
    exact ⟨h,fr.trans hr (os.transitive i is),step⟩
  have eqf := u₀ f' b''
  have small k (kl : M.mem k l) x (kx : M.PairMember J k x f1) : M.mem x d := by
    have ks := (hs k).mpr (.inl kl)
    have kx₀ : M.PairMember J k x f₀ := eqf ▸ (fr.2 k x).mpr ⟨ks,kx⟩
    exact inc₀ k l x d kx₀ ldedge kl
  let ps : List M.Domain := [ω,l,s,d,f₀,f1]
  obtain ⟨p,hp⟩ := packSeedParameters z ω ps
  let fs : List Lr_formula := [leastRbSeedFormula,sparseSeedBlockFormula,prefixSeedFormula,limitSeedFormula,
    succSeedFormula,predSeedFormula]
  obtain ⟨ρ,V,hV,lim,pV,refl⟩ := ZF.lr_finite_l J z fs p
  let tr := v_transitive_l J hV
  have lV := hp V tr pV l (by simp [ps])
  have sV := hp V tr pV s (by simp [ps])
  have dV := hp V tr pV d (by simp [ps])
  have f0V := hp V tr pV f₀ (by simp [ps])
  have f1V := hp V tr pV f1 (by simp [ps])
  have lρ := ZF.v_ordinal_height_l z hV ol lV
  obtain ⟨c,R,j,κ,κ',src,map,wκ,κl,crit,moved,ok,fix⟩ :=
    rl.2.2 ω rl.2.1 ρ V lρ hV
  obtain ⟨l',_,el⟩ := map.1.1.2.2 l lV
  have lrmove := graph_reflected_transfer z hw tr src map leastRbSeedFormula.snd.val
    leastRbSeedFormula.snd.property (refl leastRbSeedFormula (by simp [fs]))
    (⟨Fin.cases ω (fun _ => l),fun _ => l⟩ : Env M 2)
    (⟨Fin.cases ω (fun _ => l'),fun _ => l'⟩ : Env M 2)
    (Fin.cases (fix ω wκ) (fun _ => el))
  change Formula.satisfies _ (leastSeedRB_m kpair_convention_l (.bound 0) (.bound 1)) ↔
    Formula.satisfies _ (leastSeedRB_m kpair_convention_l (.bound 0) (.bound 1)) at lrmove
  rw [leastSeedRB_sat_l J z.1,leastSeedRB_sat_l J z.1] at lrmove
  have lr' := lrmove.mp lr
  have eqll : l = l' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ol lr'.1.1 with eq | lt | gt
    · exact eq
    · exact (lr'.2 l lt rl).elim
    · exact (lr.2 l' gt lr'.1).elim
  subst l'
  obtain ⟨s',_,es⟩ := map.1.1.2.2 s sV
  have eqss := Structure.SuccessorOf.eq z.1 (seed_succ_moves z hw hV src map el es hs) hs
  subst s'
  obtain ⟨f0',_,ef0⟩ := map.1.1.2.2 f₀ f0V
  have spmove := graph_reflected_transfer z hw tr src map sparseSeedBlockFormula.snd.val
    sparseSeedBlockFormula.snd.property (refl sparseSeedBlockFormula (by simp [fs]))
    (quadruple M ω l s f₀) (quadruple M ω l s f0')
    (Fin.cases (fix ω wκ) (Fin.cases el (Fin.cases es (Fin.cases ef0 (fun i => Fin.elim0 i)))))
  change Formula.satisfies _ (sparseBlock_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ↔
    Formula.satisfies _ (sparseBlock_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) at spmove
  rw [sparseBlock_sat_l J z.1,sparseBlock_sat_l J z.1] at spmove
  have eqf0 := u₀ f0' (spmove.mp b₀)
  subst f0'
  obtain ⟨d',_,ed⟩ := map.1.1.2.2 d dV
  have ld' := (map.entry_l z hw tr tr src src el ed ef0).mp ldedge
  have eqdd := b₀.1.2.1.2 l d d' ldedge ld'
  subst d'
  obtain ⟨f1',_,ef1⟩ := map.1.1.2.2 f1 f1V
  have m1 := graph_reflected_transfer z hw tr src map sparseSeedBlockFormula.snd.val
    sparseSeedBlockFormula.snd.property (refl sparseSeedBlockFormula (by simp [fs]))
    (quadruple M ω l d f1) (quadruple M ω l d f1')
    (Fin.cases (fix ω wκ) (Fin.cases el (Fin.cases ed (Fin.cases ef1 (fun i => Fin.elim0 i)))))
  change Formula.satisfies _ (sparseBlock_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ↔
    Formula.satisfies _ (sparseBlock_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) at m1
  rw [sparseBlock_sat_l J z.1,sparseBlock_sat_l J z.1] at m1
  have eqf1 := U1 f1' (m1.mp B1)
  subst f1'
  exact ⟨l,d,f1,ρ,V,c,R,j,κ,κ',lr,B1,od,ld,hV,lim,src,map,ed,ef1,crit,moved,wκ,κl,ok,fix,small,
    refl prefixSeedFormula (by simp [fs]),refl limitSeedFormula (by simp [fs]),
    refl succSeedFormula (by simp [fs]),refl predSeedFormula (by simp [fs])⟩

#print axioms fixed_sparse_seed_block

include z in
private theorem sparsePrefix_unique {f t a b : M.Domain}
    (ha : SparsePrefixSup (M := M) f t a) (hb : SparsePrefixSup (M := M) f t b) : a = b :=
  z.1.eq_of_same_members a b (fun x => (ha x).trans (hb x).symm)

private theorem sparsePrefix_strict
    {ω b d f i j a a' : M.Domain} (od : M.IsOrdinal d)
    (sb : SparseBlock J ω b d f) (id : M.mem i d) (jd : M.mem j d)
    (ij : M.mem i j) (lj : M.IsLimitOrdinal j)
    (ha : SparsePrefixSup (M := M) f i a) (oa : M.IsOrdinal a)
    (ha' : SparsePrefixSup (M := M) f j a') :
    M.mem a a' := by
  obtain ⟨good,inc⟩ := sparse_block_outputs z sb
  obtain ⟨x,ix⟩ := (sb.1.2.2 i).mp id
  have ox := (good i x ix).2.1.1.1
  have ax : M.MemberSubset a x := fun u ua => by
    obtain ⟨k,ki,y,ky,uy⟩ := (ha u).mp ua
    exact ox.transitive y (inc k i y x ky ix ki) u uy
  obtain ⟨k,kj,ik⟩ := lj.2.2 i ij
  obtain ⟨y,ky⟩ := (sb.1.2.2 k).mp (od.transitive j jd k kj)
  exact (ha' a).mpr ⟨k,kj,y,ky,ordinal_down_l (ZF.modelsKP z) oa
    (good k y ky).2.1.1.1 ax (inc i k x y ix ky ik)⟩

private theorem sparsePrefix_eq_index_of_equal
    {ω b d f i j a : M.Domain} (od : M.IsOrdinal d) (sb : SparseBlock J ω b d f)
    (id : M.mem i d) (jd : M.mem j d) (li : M.IsLimitOrdinal i) (lj : M.IsLimitOrdinal j)
    (oa : M.IsOrdinal a) (ha : SparsePrefixSup (M := M) f i a)
    (hb : SparsePrefixSup (M := M) f j a) : i = j := by
  rcases od.compare_eq_l z.1 id jd with eq | ij | ji
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) a
      (sparsePrefix_strict z od sb id jd ij lj ha oa hb)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) a
      (sparsePrefix_strict z od sb jd id ji li hb oa ha)).elim

private theorem row_value_mem {V f i a : M.Domain} (tr : M.TransitiveSet V)
    (fV : M.mem f V) (ia : M.PairMember J i a f) : M.mem a V := by
  obtain ⟨p,⟨s,t,hs,ht,hp⟩,pf⟩ := ia
  exact tr t (tr p (tr f fV p pf) t ((hp t).mpr (.inr rfl))) a ((ht a).mpr (.inr rfl))

private theorem prefix_bound_at_row {ω b d f t a x : M.Domain}
    (sb : SparseBlock J ω b d f) (ha : SparsePrefixSup (M := M) f t a)
    (tx : M.PairMember J t x f) : M.MemberSubset a x := by
  obtain ⟨good,inc⟩ := sparse_block_outputs z sb
  intro u ua
  obtain ⟨i,it,y,iy,uy⟩ := (ha u).mp ua
  exact (good t x tx).2.1.1.1.transitive y (inc i t y x iy tx it) u uy

/-- A nonimage ground regular seed occurs above the image of all earlier
ordinals of a singular ASC limit. The least crossing provided by this
specific construction is itself singular, not a weakly inaccessible.
All ranks, sequences and graphs are those of the internal model. -/
theorem sparse_asc_nonimage_successor_singular_first_crossing
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ l γ a η μ ρ V c R j κ κ' a',
      LeastSeedRB J ω l ∧ M.mem l γ ∧ M.IsRegularCardinal J γ ∧
      M.mem γ a ∧ M.mem a η ∧ M.IsSingularCardinal J a ∧ M.IsCofinality J γ a ∧
      M.IsSingularCardinal J η ∧ M.IsCofinality J γ η ∧ AlmostSupercompactLimit z ω η ∧
      M.IsCardinalSuccessor J μ η ∧ M.IsRegularCardinal J μ ∧
      V_d J ρ V ∧ M.IsLimitOrdinal ρ ∧ Smem_d J c V R ∧ Smap_d J ω c c V V j ∧
      Rd_entry_d κ κ' j ∧ M.mem κ κ' ∧ M.mem ω κ ∧ M.mem κ l ∧ M.IsOrdinal κ ∧
      (∀ x, M.mem x κ → Rd_entry_d x x j) ∧
      (∀ x, ¬ Rd_entry_d x η j) ∧ (∀ x, ¬ Rd_entry_d x μ j) ∧
      Rd_entry_d a a' j ∧ M.mem μ a' ∧
      (∀ x, M.mem x η ↔ ∃ i u, M.mem i a ∧ Rd_entry_d i u j ∧ M.mem x u) ∧
      ∀ i u, M.mem i a → Rd_entry_d i u j → M.mem u η := by
  obtain ⟨l,d,f,ρ,V,c,R,j,k,k',lr,sb,od,ld,hV,lim,src,map,ed,ef,crit,moved,wk,kl,ok,fix,small,
    prefR,limR,succR,predR⟩ := fixed_sparse_seed_block z hw rb
  let tr := v_transitive_l J hV
  let dV := map.1.1.input_mem_of_pairMember ed
  let fV := map.1.1.input_mem_of_pairMember ef
  obtain ⟨good,inc⟩ := sparse_block_outputs z sb
  have oκ' := map.ordinal_l z hw tr tr src src crit ok
  have lk := seed_rb_limit z lr.1
  obtainₛ k1,hk1 := ⟪succₛ(k)⟫
  have ok1 := KP.successor_isOrdinal (ZF.modelsKP z) ok hk1
  have k1l : M.mem k1 l := by
    obtain ⟨v,vl,kv⟩ := lk.2.2 k kl
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ok1 (lk.1.mem vl) with eq | lt | gt
    · exact eq.symm ▸ vl
    · exact lk.1.transitive v vl k1 lt
    · rcases (hk1 v).mp gt with vk | eq
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) k (ok.transitive v vk k kv)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) k ((z.1.eq_of_same_members v k eq) ▸ kv)).elim
  have kl' := critical_limit z hw tr src map ok ⟨ω,wk⟩ crit moved fix
  have lk' := (map.limit_l z hw tr tr src src crit).mp kl'
  have k1k' : M.mem k1 k' := by
    obtain ⟨v,vk',kv⟩ := lk'.2.2 k moved
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ok1 (oκ'.mem vk') with eq | lt | gt
    · exact eq.symm ▸ vk'
    · exact oκ'.transitive v vk' k1 lt
    · rcases (hk1 v).mp gt with vk | eq
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) k (ok.transitive v vk k kv)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) k ((z.1.eq_of_same_members v k eq) ▸ kv)).elim
  have kd := od.transitive l ld k kl
  have k1d := od.transitive l ld k1 k1l
  have k'd := (map.member_l J z hw src src crit ed).mp kd
  obtain ⟨g,kg⟩ := (sb.1.2.2 k).mp kd
  obtain ⟨γ,k1γ⟩ := (sb.1.2.2 k1).mp k1d
  have rg := (good k g kg).2.1
  have rγ := (good k1 γ k1γ).2.1
  have gl := (good k g kg).1
  have lγ := (good k1 γ k1γ).1
  have gd := small k kl g kg
  have γd := small k1 k1l γ k1γ
  have gγ := inc k k1 g γ kg k1γ hk1.predecessor_mem
  obtain ⟨g',_,eg⟩ := map.1.1.2.2 g (tr d dV g gd)
  obtain ⟨γ',_,eγ⟩ := map.1.1.2.2 γ (tr d dV γ γd)
  have k'g' := (map.entry_l z hw tr tr src src crit eg ef).mp kg
  have γg' := inc k1 k' γ g' k1γ k'g' k1k'
  have g'γ' := (map.member_l J z hw src src eg eγ).mp gγ
  have γγ' := (map.ordinal_l z hw tr tr src src eγ rγ.1.1).transitive g' g'γ' γ γg'
  have rγ' := (reg_iff_of_limit_rank_map z hw hV lim hV lim src src map eγ).mp rγ
  have γ'd := (map.member_l J z hw src src eγ ed).mp γd
  obtain ⟨t,tγ',cft,cut,_,_,_⟩ := regular_image_supremum_seed z hw hV hV src src map rγ rγ' eγ γγ'
  have γt := (cut γ).mpr ⟨g,g',gγ,eg,γg'⟩
  have td := od.transitive γ' γ'd t tγ'
  have lt := cft.hasCofinalSequence.choose_spec.isLimitOrdinal
  obtain ⟨a,ha,la,_,asca,ab,ga,ca⟩ := sparse_limit_prefix_sup z od γd rγ.isLimitOrdinal sb
  obtain ⟨η,hη,le,_,asce,eb,ge,ce⟩ := sparse_limit_prefix_sup z od td lt sb
  obtain ⟨a',ha',la',_,asca',apb,_,_⟩ := sparse_limit_prefix_sup z od γ'd rγ'.isLimitOrdinal sb
  have ae := sparsePrefix_strict z od sb γd td γt lt ha la.1 hη
  have ea' := sparsePrefix_strict z od sb td γ'd tγ' rγ'.isLimitOrdinal hη le.1 ha'

  have k1γ' := rγ.1.1.transitive l lγ k1 k1l
  obtain ⟨i,iγ,k1i⟩ := rγ.isLimitOrdinal.2.2 k1 k1γ'
  obtain ⟨x,ix⟩ := (sb.1.2.2 i).mp (od.transitive γ γd i iγ)
  have gammaa : M.mem γ a := la.1.transitive x (ab i x iγ ix) γ (inc k1 i γ x k1γ ix k1i)
  have gameta := le.1.transitive a ae γ gammaa
  obtain ⟨ka,cfa⟩ := ZF.cofinality_exists_l J z la
  have cfa' : M.IsCofinality J γ a := (ca.cofinality_eq_lengthCofinality z J rγ cfa).symm ▸ cfa
  obtain ⟨ke,cfe⟩ := ZF.cofinality_exists_l J z le
  have cfe' : M.IsCofinality J γ η := (ce.cofinality_eq_lengthCofinality z J cft cfe).symm ▸ cfe
  have carda := (asc_marker_is_limit_cardinal_of_rankBerkeley z hw lr.1 la.1 asca).1
  have carde := (asc_marker_is_limit_cardinal_of_rankBerkeley z hw lr.1 le.1 asce).1
  have singa : M.IsSingularCardinal J a := ⟨carda,γ,gammaa,cfa'⟩
  have singe : M.IsSingularCardinal J η := ⟨carde,γ,gameta,cfe'⟩
  have we := le.1.transitive γ gameta ω (rγ.1.1.transitive l lγ ω lr.1.2.1)
  have infe : M.IsInfiniteCardinal J ω η := ⟨carde,ZF.exists_inclusionInjection z J (le.1.transitive ω we)⟩
  obtain ⟨μ,sc,_⟩ := ZF.cardinalSuccessor_existsUnique z J le.1
  have notreg : ¬ M.IsRegularCardinal J η := by
    intro rr
    exact KP.mem_irrefl_d (ZF.modelsKP z) η ((cfe'.eq rr) ▸ gameta)
  have rm := (asc_regular_or_successor_regular z hw we infe asce sc).resolve_left notreg
  obtain ⟨y,ty⟩ := (sb.1.2.2 t).mp td
  have ry := (good t y ty).2.1
  have ey : M.mem η y := by
    have sub := prefix_bound_at_row z sb hη ty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) le.1 ry.1.1 with eq | lt' | gt
    · exact (notreg (eq.symm ▸ ry)).elim
    · exact lt'
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) y (sub y gt)).elim
  have μy := sc.2.2 y ry.1 ey
  have μa' : M.mem μ a' := by
    have ya' := apb t y tγ' ty
    exact μy.elim (fun eq => eq.symm ▸ ya') (fun lt' => la'.1.transitive y ya' μ lt')
  have yV := row_value_mem z tr fV ty
  have ηV := tr y yV η ey
  have aV := tr η ηV a ae
  have μV : M.mem μ V := μy.elim (fun eq => eq.symm ▸ yV) (fun lt' => tr y yV μ lt')
  have prefixMove {u u' q q' : M.Domain}
      (eu : Rd_entry_d u u' j) (eq : Rd_entry_d q q' j) :
      SparsePrefixSup (M := M) f u q ↔ SparsePrefixSup (M := M) f u' q' := by
    have trf := graph_reflected_transfer z hw tr src map prefixSeedFormula.snd.val
      prefixSeedFormula.snd.property prefR (triple M f u q) (triple M f u' q')
      (Fin.cases ef (Fin.cases eu (Fin.cases eq (fun i => Fin.elim0 i))))
    change Formula.satisfies _ (sparsePrefixSup_m (.bound 0) (.bound 1) (.bound 2)) ↔
      Formula.satisfies _ (sparsePrefixSup_m (.bound 0) (.bound 1) (.bound 2)) at trf
    rw [sparsePrefixSup_sat_l z.1,sparsePrefixSup_sat_l z.1] at trf
    exact trf
  obtain ⟨aj,_,eaj⟩ := map.1.1.2.2 a aV
  have hAJ := (prefixMove eγ eaj).mp ha
  have eQa := sparsePrefix_unique z hAJ ha'
  subst aj
  have nott : ∀ x, ¬ Rd_entry_d x t j := by
    intro x ex
    have xγ := (map.member_l J z hw src src ex eγ).mpr tγ'
    obtain ⟨y,yγ,xy⟩ := rγ.isLimitOrdinal.2.2 x xγ
    obtain ⟨v,_,ev⟩ := map.1.1.2.2 y (tr d dV y (od.transitive γ γd y yγ))
    exact KP.mem_irrefl_d (ZF.modelsKP z) t ((cut t).mpr ⟨y,v,yγ,ev,
      (map.member_l J z hw src src ex ev).mp xy⟩)
  have notη : ∀ x, ¬ Rd_entry_d x η j := by
    intro x ex
    have lm := graph_reflected_transfer z hw tr src map limitSeedFormula.snd.val
      limitSeedFormula.snd.property limR (triple M f d x) (triple M f d η)
      (Fin.cases ef (Fin.cases ed (Fin.cases ex (fun i => Fin.elim0 i))))
    change Formula.satisfies _ (hasSparseLimitPrefix_m (.bound 0) (.bound 1) (.bound 2)) ↔
      Formula.satisfies _ (hasSparseLimitPrefix_m (.bound 0) (.bound 1) (.bound 2)) at lm
    rw [hasSparseLimitPrefix_sat_l z.1,hasSparseLimitPrefix_sat_l z.1] at lm
    obtain ⟨u,ud,lu,hx⟩ := lm.mpr ⟨t,td,lt,hη⟩
    obtain ⟨u',_,eu⟩ := map.1.1.2.2 u (tr d dV u ud)
    have u'd := (map.member_l J z hw src src eu ed).mp ud
    have lu' := (map.limit_l z hw tr tr src src eu).mp lu
    have hx' := (prefixMove eu ex).mp hx
    have ut := sparsePrefix_eq_index_of_equal z od sb u'd td lu' lt le.1 hx' hη
    exact nott u (ut ▸ eu)
  have notμ : ∀ x, ¬ Rd_entry_d x μ j := by
    intro x ex
    have pm := graph_reflected_transfer z hw tr src map predSeedFormula.snd.val
      predSeedFormula.snd.property predR
      (⟨fun _ => x,fun _ => x⟩ : Env M 1) (⟨fun _ => μ,fun _ => μ⟩ : Env M 1)
      (fun _ => ex)
    change Formula.satisfies _ (hasSingularSeedPred_m kpair_convention_l (.bound 0)) ↔
      Formula.satisfies _ (hasSingularSeedPred_m kpair_convention_l (.bound 0)) at pm
    rw [hasSingularSeedPred_sat_l J z.1,hasSingularSeedPred_sat_l J z.1] at pm
    obtain ⟨u,ux,su⟩ := pm.mpr ⟨η,sc.2.1,(singularSeedSucc_iff z).mpr ⟨carde,sc⟩⟩
    obtain ⟨u',_,eu⟩ := map.1.1.2.2 u (tr x (map.1.1.input_mem_of_pairMember ex) u ux)
    have sm := graph_reflected_transfer z hw tr src map succSeedFormula.snd.val
      succSeedFormula.snd.property succR
      (⟨Fin.cases u (fun _ => x),fun _ => x⟩ : Env M 2)
      (⟨Fin.cases u' (fun _ => μ),fun _ => μ⟩ : Env M 2)
      (Fin.cases eu (fun _ => ex))
    change Formula.satisfies _ (singularSeedSucc_m kpair_convention_l (.bound 0) (.bound 1)) ↔
      Formula.satisfies _ (singularSeedSucc_m kpair_convention_l (.bound 0) (.bound 1)) at sm
    rw [singularSeedSucc_sat_l J z.1,singularSeedSucc_sat_l J z.1] at sm
    have su'' : SingularSeedSucc J u' μ := sm.mp su
    obtain ⟨cu,su'⟩ := (singularSeedSucc_iff z).mp su''
    have ue : u' = η := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cu.1 carde.1 with eq | lt' | gt
      · exact eq
      · rcases su'.2.2 η carde lt' with e | h
        · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (e ▸ sc.2.1)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (rm.1.1.transitive η sc.2.1 μ h)).elim
      · rcases sc.2.2 u' cu gt with e | h
        · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (e ▸ su'.2.1)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (rm.1.1.transitive u' su'.2.1 μ h)).elim
    exact notη u (ue ▸ eu)
  have bounded i u (ia : M.mem i a) (iu : Rd_entry_d i u j) : M.mem u η := by
    obtain ⟨v,vγ,x,vx,ix⟩ := (ha i).mp ia
    obtain ⟨v',_,ev⟩ := map.1.1.2.2 v (tr d dV v (od.transitive γ γd v vγ))
    obtain ⟨x',_,ex⟩ := map.1.1.2.2 x (row_value_mem z tr fV vx)
    have v't : M.mem v' t := by
      obtain ⟨k,kγ,vk⟩ := rγ.isLimitOrdinal.2.2 v vγ
      obtain ⟨w,_,ew⟩ := map.1.1.2.2 k (tr d dV k (od.transitive γ γd k kγ))
      exact (cut v').mpr ⟨k,w,kγ,ew,(map.member_l J z hw src src ev ew).mp vk⟩
    have vx' := (map.entry_l z hw tr tr src src ev ex ef).mp vx
    exact (hη u).mpr ⟨v',v't,x',vx',(map.member_l J z hw src src iu ex).mp ix⟩
  have exactCut x : M.mem x η ↔ ∃ i u, M.mem i a ∧ Rd_entry_d i u j ∧ M.mem x u := by
    constructor
    · intro xe
      obtain ⟨v,vt,y,vy,xy⟩ := (hη x).mp xe
      obtain ⟨i,u,iγ,iu,vu⟩ := (cut v).mp vt
      obtain ⟨q,iq⟩ := (sb.1.2.2 i).mp (od.transitive γ γd i iγ)
      obtain ⟨q',_,eq⟩ := map.1.1.2.2 q (row_value_mem z tr fV iq)
      have uq' := (map.entry_l z hw tr tr src src iu eq ef).mp iq
      exact ⟨q,q',ab i q iγ iq,eq,(good u q' uq').2.1.1.1.transitive y
        (inc v u y q' vy uq' vu) x xy⟩
    · rintro ⟨i,u,ia,iu,xu⟩
      exact le.1.transitive u (bounded i u ia iu) x xu
  exact ⟨l,γ,a,η,μ,ρ,V,c,R,j,k,k',a',lr,lγ,rγ,gammaa,ae,singa,cfa',singe,cfe',asce,
    sc,rm,hV,lim,src,map,crit,moved,wk,kl,ok,fix,notη,notμ,eaj,μa',exactCut,bounded⟩
#print axioms sparse_asc_nonimage_successor_singular_first_crossing
end Goldberg.Internal

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate RegularSeedContains / regularSeedContains_m (a S) in M :=
  ⟪∀ x ∈ a, AltRegular(x) → x ∈ S⟫

/-- The nonimage regular seed yields an actual uniform, critical-point
complete ultrafilter on the singular first crossing, concentrating on
the regular cardinals. This does not make the singular carrier regular,
and the seed is above the supremum of its pointwise image. -/
theorem sparse_asc_nonimage_singular_reg_ultrafilter
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ l γ a η μ ρ V c R j κ κ' a' U S,
      LeastSeedRB J ω l ∧ M.mem l γ ∧ M.IsRegularCardinal J γ ∧
      M.mem γ a ∧ M.mem a η ∧ M.IsSingularCardinal J a ∧ M.IsCofinality J γ a ∧
      M.IsSingularCardinal J η ∧ AlmostSupercompactLimit z ω η ∧
      M.IsCardinalSuccessor J μ η ∧ M.IsRegularCardinal J μ ∧
      V_d J ρ V ∧ M.IsLimitOrdinal ρ ∧ Smem_d J c V R ∧ Smap_d J ω c c V V j ∧
      Rd_entry_d κ κ' j ∧ M.mem κ κ' ∧ M.mem κ l ∧ Rd_entry_d a a' j ∧ M.mem μ a' ∧
      Ed_filter_d J j μ a U ∧ Maximal_d (ℳ := M) a U ∧ OrdComplete z κ U ∧
      (∀ X b, M.mem X U → M.mem b a → ∃ x, M.mem x X ∧ M.mem b x) ∧
      M.mem S U ∧ (∀ x, M.mem x S ↔ M.mem x a ∧ M.IsRegularCardinal J x) := by
  obtain ⟨l,γ,a,η,μ,ρ,V,c,R,j,κ,κ',a',lr,lγ,rγ,γa,ae,singa,cfa,singe,cfe,asce,sc,rm,
    hV,lim,src,map,crit,moved,wκ,κl,ok,fix,_,_,ea,μa',_,bounded⟩ :=
      sparse_asc_nonimage_successor_singular_first_crossing z hw rb
  let tr := v_transitive_l J hV
  have aV := map.1.1.input_mem_of_pairMember ea
  have a'V := map.1.1.output_mem_of_pairMember ea
  obtainₛ e,he := ⟪∅[M]⟫
  let emb := (show Spred_emb_d J ω V e V e j from
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩)
  obtainₛ P,hP := ⟪𝒫(a)⟫
  have pV := v_power_mem_l J hV lim aV hP
  obtain ⟨U,trace,ul⟩ := ed_ultrafilter_l J z hw emb tr tr hP pV ea μa'
  have comp := exact_seed_complete_at_critical_point z hw hV lim src map ea μa' ok fix trace
  have oa := singa.1.1
  have uniform X b (XU : M.mem X U) (ba : M.mem b a) :
      ∃ x, M.mem x X ∧ M.mem b x := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨v,va,bv⟩ := cfa.hasCofinalSequence.choose_spec.isLimitOrdinal.2.2 b ba
    obtain ⟨sub,Y,eX,μY⟩ := (trace X).mp XU
    have sub' : M.MemberSubset X v := fun x xX => by
      rcases oa.compare_eq_l z.1 (sub x xX) ba with eq | lt | gt
      · exact eq.symm ▸ bv
      · exact (oa.mem va).transitive b bv x lt
      · exact (bad ⟨x,xX,gt⟩).elim
    obtain ⟨v',_,ev⟩ := map.1.1.2.2 v (tr a aV v va)
    have less := (map.subset_l z hw tr tr src src eX ev).mp sub' μ μY
    exact KP.mem_irrefl_d (ZF.modelsKP z) μ
      (rm.1.1.transitive η sc.2.1 μ
        (singe.1.1.transitive v' (bounded v v' va ev) μ less))
  obtainₛ S,hS := ⟪x ∈ a | AltRegular(x)⟫
  have subS : M.MemberSubset S a := fun x hx => ((hS x).mp hx).1
  have SV := v_subset_mem_l J hV aV subS
  obtain ⟨Y,YV,eS⟩ := map.1.1.2.2 S SV
  let nv : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨a,aV⟩⟩
  let ρ₀ : Env (rt_model_l V nv) 2 := ⟨Fin.cases ⟨a,aV⟩ (fun _ => ⟨S,SV⟩),fun _ => ⟨a,aV⟩⟩
  let ρ₁ : Env (rt_model_l V nv) 2 := ⟨Fin.cases ⟨a',a'V⟩ (fun _ => ⟨Y,YV⟩),fun _ => ⟨a',a'V⟩⟩
  have transfer := spred_source_l J z hw emb nv nv
    (regularSeedContains_m (.bound 0) (.bound 1)) (by decide) ρ₀ ρ₁
    (Fin.cases ea (fun _ => eS))
  rw [regularSeedContains_sat_l (rt_model_ext_l z.1 tr nv),
    regularSeedContains_sat_l (rt_model_ext_l z.1 tr nv)] at transfer
  have read : RegularSeedContains (M := rt_model_l V nv) ⟨a,aV⟩ ⟨S,SV⟩ :=
    fun x xa reg => (hS x.val).mpr ⟨xa,(altRegular_ambient_iff z x.val).mpr
      ((altRegular_limitRank_iff z hV lim nv x).mp reg)⟩
  let m : (rt_model_l V nv).Domain := ⟨μ,tr a' a'V μ μa'⟩
  have μY := transfer.mp read m μa' ((altRegular_limitRank_iff z hV lim nv m).mpr rm)
  exact ⟨l,γ,a,η,μ,ρ,V,c,R,j,κ,κ',a',U,S,lr,lγ,rγ,γa,ae,singa,cfa,singe,asce,
    sc,rm,hV,lim,src,map,crit,moved,κl,ea,μa',trace,ul,comp,uniform,
    (trace S).mpr ⟨subS,Y,eS,μY⟩,fun x => (hS x).trans (and_congr_right (fun _ =>
      altRegular_ambient_iff z x))⟩
#print axioms sparse_asc_nonimage_singular_reg_ultrafilter
end Goldberg.Internal
