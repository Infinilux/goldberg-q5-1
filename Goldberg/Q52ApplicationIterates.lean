import Goldberg.Q52KetonenReflection

/-! Bounded application iterates. Instead of treating the graph of a
self-embedding j:Vα→Vα as an element of Vα, restrict j to a fixed
smaller domain. Then its actual graph lies in Vα and its iterates are
obtained as an internal omega sequence under j. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate AppOrdMap / appOrdMap_m (θ f) in M satisfies appOrdMap_sat :=
  ⟪(∀ x ∈ θ, ∃ y ∈ θ, rd_entry0_sat_l(x,y,f)) ∧
    (∀ x ∈ θ, ∀ y ∈ θ, rd_entry0_sat_l(x,y,f) → x ⊆ y) ∧
      ∀ x ∈ θ, ∀ t ∈ θ, ∀ y ∈ θ, ∀ w ∈ θ,
        x ∈ t → rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(t,w,f) → y ∈ w⟫

theorem appOrdMap_delta {n : Nat} (θ f : Term n) :
    Formula.IsDelta0 (appOrdMap_m θ f) :=
  .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..))))
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (.mem ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))))

set_predicate AppOrdDecrease / appOrdDecrease_m (θ f g) in M satisfies appOrdDecrease_sat :=
  ⟪∀ x ∈ θ, ∀ y ∈ θ, ∀ w ∈ θ,
    rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,w,g) →
      w ⊆ y ∧ (y ⊆ w ↔ ∃ t ∈ θ, rd_entry0_sat_l(t,x,f))⟫

theorem appOrdDecrease_delta {n : Nat} (θ f g : Term n) :
    Formula.IsDelta0 (appOrdDecrease_m θ f g) := by
  iterate 3 apply Formula.IsDelta0.forallMem
  exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.conj (.atom ..) (.iff (.atom ..) (.existsMem _ (rd_entry0_delta_l ..)))))

private set_predicate AppSup / appSup_m (θ f a s) in M satisfies appSup_sat :=
  ⟪∀ x ∈ θ, x ∈ s ↔ ∃ i ∈ a, ∃ y ∈ θ, rd_entry0_sat_l(i,y,f) ∧ x ∈ y⟫

private theorem appSup_delta {n : Nat} (θ f a s : Term n) :
    Formula.IsDelta0 (appSup_m θ f a s) :=
  .forallMem _ (.iff (.mem ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.mem ..)))))

private set_predicate AppGreatest / appGreatest_m (a t) in M satisfies appGreatest_sat :=
  ⟪t ∈ a ∧ ∀ x ∈ a, x ⊆ t⟫

private theorem appGreatest_delta {n : Nat} (a t : Term n) :
    Formula.IsDelta0 (appGreatest_m a t) :=
  .conj (.mem ..) (.forallMem _ (.atom ..))

private set_predicate AppHasGreatest / appHasGreatest_m (a) in M satisfies appHasGreatest_sat :=
  ⟪∃ t ∈ a, AppGreatest(a,t)⟫

private theorem appHasGreatest_delta {n : Nat} (a : Term n) :
    Formula.IsDelta0 (appHasGreatest_m a) :=
  .existsMem _ (appGreatest_delta ..)

/-- First pair of bounded application iterates: the next ordinal map
is pointwise below the old map, with equality precisely on the
old image. This is Goldberg's first folklore observation in §4.2,
using only actual bounded graphs and a uniformly bounded supremum. -/
theorem bounded_application_decreases
    {ω α V c R j θ f g : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (oθ : M.IsOrdinal θ) (θfix : Rd_entry_d θ θ j)
    (fg : Rd_entry_d f g j) (gFn : M.IsSetFunction J g)
    (read : ∀ x y, M.mem x θ → (Rd_entry_d x y f ↔ Rd_entry_d x y j)) :
    AppOrdMap (M := M) θ f ∧ AppOrdMap (M := M) θ g ∧
      AppOrdDecrease (M := M) θ f g := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have θV := map.1.1.input_mem_of_pairMember θfix
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have img (x : M.Domain) (xθ : M.mem x θ) : ∃ y, M.mem y θ ∧ Rd_entry_d x y f := by
    obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (tr θ θV x xθ)
    exact ⟨y,(map.member_l J z hw src src xy θfix).mp xθ,(read x y xθ).mpr xy⟩
  have mono : AppOrdMap (M := M) θ f := ⟨img,
    fun x xθ y _ xy => map.ordinal_le_l z hw tr tr src src ((read x y xθ).mp xy) (oθ.mem xθ),
    fun x xθ t tθ y _ w _ xt xy tw =>
      (map.member_l J z hw src src ((read x y xθ).mp xy) ((read t w tθ).mp tw)).mp xt⟩
  let env₂ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have transfer := bd (appOrdMap_m (.bound 0) (.bound 1)) (appOrdMap_delta ..) (by decide)
    (env₂ θ f) (env₂ θ g) (Fin.cases θfix (Fin.cases fg (fun i => Fin.elim0 i)))
  rw [appOrdMap_sat z.1,appOrdMap_sat z.1] at transfer
  have mong := transfer.mp mono
  refine ⟨mono,mong,fun x xθ y yθ w wθ xy xw => ?_⟩
  have yj := (read x y xθ).mp xy
  by_cases ex : ∃ t, M.mem t θ ∧ Rd_entry_d t x f
  · obtain ⟨t,tθ,tx⟩ := ex
    have xj := (read t x tθ).mp tx
    have xw' := (map.entry_l z hw tr tr src src xj yj fg).mp tx
    -- tx is an edge in f; its image is (x,y) in g.
    have xwEq : y = w := gFn.2 x y w xw' xw
    exact xwEq ▸ ⟨fun _ h => h,⟨fun _ => ⟨t,tθ,tx⟩,fun _ _ h => h⟩⟩
  · obtainₛ A,hA := ⟪i ∈ θ | ∃ a ∈ θ, rd_entry0_sat_l(i,a,f) ∧ x ⊆ a⟫ using J
    obtain ⟨a,aA,amin⟩ := oθ.least_eq_l z.1 (fun i hi => ((hA i).mp hi).1)
      ⟨x,(hA x).mpr ⟨xθ,y,yθ,xy,mono.2.1 x xθ y yθ xy⟩⟩
    obtain ⟨aθ,b,bθ,ab,xb⟩ := (hA a).mp aA
    have xlt : M.mem x b := by
      rcases oθ.compare_eq_l z.1 xθ bθ with eq | lt | gt
      · exact (ex ⟨a,aθ,eq.symm ▸ ab⟩).elim
      · exact lt
      · exact (KP.mem_irrefl_d kp b (xb b gt)).elim
    have aj := (read a b aθ).mp ab
    have smaller (i u : M.Domain) (ia : M.mem i a) (uθ : M.mem u θ) (iu : Rd_entry_d i u f) :
        M.mem u x := by
      have iθ := oθ.transitive a aθ i ia
      have no : ¬ M.mem i A := fun iA => (amin i iA).elim
        (fun eq => KP.mem_irrefl_d kp a (eq ▸ ia))
        (fun ai => KP.mem_irrefl_d kp a ((oθ.mem aθ).transitive i ia a ai))
      rcases oθ.compare_eq_l z.1 uθ xθ with eq | lt | gt
      · exact (no ((hA i).mpr ⟨iθ,u,uθ,iu,eq.symm ▸ fun _ h => h⟩)).elim
      · exact lt
      · exact (no ((hA i).mpr ⟨iθ,u,uθ,iu,(oθ.mem uθ).transitive x gt⟩)).elim
    obtainₛ s,hs := ⟪t ∈ θ | ∃ i ∈ a, ∃ u ∈ θ, rd_entry0_sat_l(i,u,f) ∧ t ∈ u⟫ using J
    have ssub : M.MemberSubset s x := fun t ts => by
      obtain ⟨_,i,ia,u,uθ,iu,tu⟩ := (hs t).mp ts
      exact (oθ.mem xθ).transitive u (smaller i u ia uθ iu) t tu
    have os : M.IsOrdinal s := KP.ordinal_of_transitive_l kp
      (fun t ts v vt => by
        obtain ⟨_,i,ia,u,uθ,iu,tu⟩ := (hs t).mp ts
        exact (hs v).mpr ⟨oθ.transitive u uθ v ((oθ.mem uθ).transitive t tu v vt),
          i,ia,u,uθ,iu,(oθ.mem uθ).transitive t tu v vt⟩)
      (fun t ts => oθ.mem (oθ.transitive x xθ t (ssub t ts)))
    have sx : s=x ∨ M.mem s x := by
      rcases KP.ordinal_trichotomy_l kp os (oθ.mem xθ) with eq | sx | xs
      · exact .inl eq
      · exact .inr sx
      · exact (KP.mem_irrefl_d kp x (ssub x xs)).elim
    have sθ := sx.elim (fun eq => eq.symm ▸ xθ) (oθ.transitive x xθ s)
    obtain ⟨s',s'θ,ss'⟩ := img s sθ
    have sj := (read s s' sθ).mp ss'
    have sup : AppSup (M := M) θ f a s := fun t tθ => (hs t).trans
      ⟨And.right,fun h => ⟨tθ,h⟩⟩
    have move := bd (appSup_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (appSup_delta ..) (by decide)
      (quadruple M θ f a s) (quadruple M θ g b s')
      (Fin.cases θfix (Fin.cases fg (Fin.cases aj (Fin.cases sj (fun i => Fin.elim0 i)))))
    rw [appSup_sat z.1,appSup_sat z.1] at move
    have sup' := move.mp sup
    have above : ∃ t, M.mem t b ∧ M.mem x t := by
      apply Classical.byContradiction
      intro no
      have greatest : AppGreatest (M := M) b x := ⟨xlt,fun t tb => by
        rcases (oθ.mem bθ).compare_eq_l z.1 tb xlt with eq | tx | xt
        · exact eq ▸ fun _ h => h
        · exact (oθ.mem xθ).transitive t tx
        · exact (no ⟨t,tb,xt⟩).elim⟩
      have moveG := bd (appHasGreatest_m (.bound 0 : Term 1)) (appHasGreatest_delta ..) (by decide)
        ⟨fun _ => a,fun _ => a⟩ ⟨fun _ => b,fun _ => b⟩ (fun _ => aj)
      rw [appHasGreatest_sat,appHasGreatest_sat] at moveG
      obtain ⟨t,ta,tmax⟩ := moveG.mpr ⟨x,xlt,greatest⟩
      have tθ := oθ.transitive a aθ t ta
      obtain ⟨v,vθ,tv⟩ := img t tθ
      have tj := (read t v tθ).mp tv
      have moveT := bd (appGreatest_m (.bound 0) (.bound 1)) (appGreatest_delta ..) (by decide)
        (env₂ a t) (env₂ b v) (Fin.cases aj (Fin.cases tj (fun i => Fin.elim0 i)))
      rw [appGreatest_sat,appGreatest_sat] at moveT
      have vmax := moveT.mp tmax
      have eq := z.1.eq_of_same_members v x (fun q => ⟨greatest.2 v vmax.1 q,vmax.2 x xlt q⟩)
      exact ex ⟨t,tθ,eq ▸ tv⟩
    obtain ⟨t,tb,xt⟩ := above
    have tθ := oθ.transitive b bθ t tb
    obtain ⟨u,uθ,tu⟩ := mong.1 t tθ
    have wu := mong.2.2 x xθ t tθ w wθ u uθ xt xw tu
    have ws' := (sup' w wθ).mpr ⟨t,tb,u,uθ,tu,wu⟩
    have wy : M.mem w y := sx.elim
      (fun eq => (map.1.1.1.2 x s' y (eq ▸ sj) yj) ▸ ws')
      (fun sx' => (oθ.mem yθ).transitive s'
        (mono.2.2 s sθ x xθ s' s'θ y yθ sx' ss' xy) w ws')
    refine ⟨(oθ.mem yθ).transitive w wy,⟨?_,fun h => (ex h).elim⟩⟩
    intro yw
    exact (KP.mem_irrefl_d kp w (yw w wy)).elim

#print axioms bounded_application_decreases

/-- Compatibility j_{m+1}∘j_n = j_n∘j_m for n≤m on the fixed
bounded domain. Equalities are encoded by mutual membership inclusion. -/
set_predicate AppComm / appComm_m (W f g h) in M satisfies appComm_sat :=
  ⟪∀ x ∈ W, ∀ y ∈ W, ∀ v ∈ W, ∀ t ∈ W, ∀ u ∈ W,
    rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,v,g) →
    rd_entry0_sat_l(y,t,h) → rd_entry0_sat_l(v,u,f) → t ⊆ u ∧ u ⊆ t⟫

theorem appComm_delta {n : Nat} (W f g h : Term n) : Formula.IsDelta0 (appComm_m W f g h) := by
  iterate 5 apply Formula.IsDelta0.forallMem
  iterate 4 apply Formula.IsDelta0.imp (rd_entry0_delta_l ..)
  exact .conj (.atom ..) (.atom ..)

private set_predicate AppSeqGood / appSeqGood_m (ω W θ seq n) in M :=
  ⟪∀ f, rd_entry0_sat_l(n,f,seq) →
    fn0_sat_l(W,W,f) ∧ AppOrdMap(θ,f) ∧ ∀ m ∈ ω,
      Formula.satisfies_isSuccessor_iff(m,n) → ∀ g,
        rd_entry0_sat_l(m,g,seq) → AppOrdDecrease(θ,f,g)⟫

private set_predicate AppSeqComm / appSeqComm_m (ω W seq n) in M :=
  ⟪∀ m ∈ ω, n ⊆ m → ∀ m' ∈ ω, Formula.satisfies_isSuccessor_iff(m',m) →
    ∀ f g h, rd_entry0_sat_l(n,f,seq) → rd_entry0_sat_l(m,g,seq) →
      rd_entry0_sat_l(m',h,seq) → AppComm(W,f,g,h)⟫

/-- The entire sequence is an actual internal omega graph. It retains
actual functionhood, ordinal dynamics, and the two-map compatibility. -/
structure BoundedApplicationSequence (ω V W θ j seq : M.Domain) : Prop where
  graph : M.IsSetFunctionFromTo J seq ω V
  first : ∀ e f, (∀ x, ¬ M.mem x e) → M.PairMember J e f seq →
    ∀ x y, M.mem x W → (Rd_entry_d x y f ↔ Rd_entry_d x y j)
  successor : ∀ n m f g, M.SuccessorOf m n → M.PairMember J n f seq →
    M.PairMember J m g seq → Rd_entry_d f g j
  good : ∀ n, M.mem n ω → AppSeqGood (M := M) ω W θ seq n
  comm : ∀ n, M.mem n ω → AppSeqComm (M := M) ω W seq n

theorem bounded_application_sequence
    {ω α V c R j W θ : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (Wfix : Rd_entry_d W W j) (oθ : M.IsOrdinal θ) (θfix : Rd_entry_d θ θ j)
    (sub : M.MemberSubset θ W) :
    ∃ seq, BoundedApplicationSequence z ω V W θ j seq := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have Wv := map.1.1.input_mem_of_pairMember Wfix
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have wo := hw.isOrdinal kp
  obtainₛ f,ff,fr := ⟪x ∈ W ↦ y ∈ W | rd_entry0_sat_l(x,y,j)⟫ using J
  case total =>
    intro x xW
    obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (tr W Wv x xW)
    exact ⟨y,xy⟩
  case unique =>
    intro x _ y u xy xu
    exact map.1.1.1.2 x y u xy xu
  case bound =>
    intro x y xW xy
    exact (map.member_l J z hw src src xy Wfix).mp xW
  have fV := v_relation_mem_l J rk lim Wv (F := f) (fun p pf => by
    obtain ⟨x,y,pair⟩ := ff.1.1 p pf
    have xy : M.PairMember J x y f := ⟨p,pair,pf⟩
    exact ⟨x,ff.input_mem_of_pairMember xy,y,ff.output_mem_of_pairMember xy,pair⟩)
  obtain ⟨seq,sfn,s0,step⟩ := ZFC.iterate_l J z hw map.1.1 fV
  have baseRead (e g : M.Domain) (empty : ∀ x, ¬ M.mem x e) (eg : M.PairMember J e g seq)
      (x y : M.Domain) (xW : M.mem x W) : Rd_entry_d x y g ↔ Rd_entry_d x y j := by
    have eq := sfn.1.2 e g f eg (s0 e empty)
    exact eq.symm ▸ (fr x y).trans ⟨And.right,fun h => ⟨xW,h⟩⟩
  let env₂ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have good : ∀ n, M.mem n ω → AppSeqGood (M := M) ω W θ seq n := by
    apply hw.induction
    · obtainₛ G,hG := ⟪n ∈ ω | AppSeqGood(ω,W,θ,seq,n)⟫ using J
      exact ⟨G,hG⟩
    · intro e empty f₀ ef₀
      have eq := sfn.1.2 e f₀ f ef₀ (s0 e empty)
      have ffn := eq.symm ▸ ff
      obtain ⟨one,succ,oneω⟩ := hw.1.2 e (hw.empty_mem_l z.1 empty)
      obtain ⟨g,_,oneG⟩ := sfn.2.2 one oneω
      have fg := step e one f₀ g succ ef₀ oneG
      have gf := fn0_function_l kp ((map.function_l z hw tr tr src src Wfix Wfix fg).mp
        (fn0_of_function_l kp ffn))
      obtain ⟨ordf,_,dec⟩ := bounded_application_decreases z hw rk src map oθ θfix fg gf.1
        (fun x y xθ => baseRead e f₀ empty ef₀ x y (sub x xθ))
      refine ⟨fn0_of_function_l kp ffn,ordf,fun m mω ms h mh => ?_⟩
      have meq := z.1.eq_of_same_members m one (fun x => (ms x).trans (succ x).symm)
      have heq := sfn.1.2 m h g mh (meq.symm ▸ oneG)
      exact heq.symm ▸ dec
    · intro n nω ih m ms g mg
      have mω : M.mem m ω := by
        obtain ⟨s,succ,sω⟩ := hw.1.2 n nω
        exact (z.1.eq_of_same_members m s (fun x => (ms x).trans (succ x).symm)).symm ▸ sω
      obtain ⟨f,_,nf⟩ := sfn.2.2 n nω
      have fg := step n m f g ms nf mg
      obtain ⟨ffn,mapf,dec⟩ := ih f nf
      have gn := (map.function_l z hw tr tr src src Wfix Wfix fg).mp ffn
      have move := bd (appOrdMap_m (.bound 0) (.bound 1)) (appOrdMap_delta ..) (by decide)
        (env₂ θ f) (env₂ θ g) (Fin.cases θfix (Fin.cases fg (fun i => Fin.elim0 i)))
      rw [appOrdMap_sat z.1,appOrdMap_sat z.1] at move
      refine ⟨gn,move.mp mapf,fun t tω ts h th => ?_⟩
      have gh := step m t g h ts mg th
      have move' := bd (appOrdDecrease_m (.bound 0) (.bound 1) (.bound 2)) (appOrdDecrease_delta ..) (by decide)
        (triple M θ f g) (triple M θ g h)
        (Fin.cases θfix (Fin.cases fg (Fin.cases gh (fun i => Fin.elim0 i))))
      rw [appOrdDecrease_sat z.1,appOrdDecrease_sat z.1] at move'
      exact move'.mp (dec m mω ms g mg)
  have comm : ∀ n, M.mem n ω → AppSeqComm (M := M) ω W seq n := by
    apply hw.induction
    · obtainₛ G,hG := ⟪n ∈ ω | AppSeqComm(ω,W,seq,n)⟫ using J
      exact ⟨G,hG⟩
    · intro e empty m mω _ m' m'ω ms f₀ g h ef₀ mg m'h x xW y yW v vW t tW u uW xy xv yt vu
      have gh := step m m' g h ms mg m'h
      have xj := (baseRead e f₀ empty ef₀ x y xW).mp xy
      have vj := (baseRead e f₀ empty ef₀ v u vW).mp vu
      have yu := (map.entry_l z hw tr tr src src xj vj gh).mp xv
      have hf := fn0_function_l kp (good m' m'ω h m'h).1
      have eq := hf.1.2 y t u yt yu
      exact eq ▸ ⟨fun _ h => h,fun _ h => h⟩
    · intro n nω ih n' ns m mω n'm m' m'ω ms f' g' h' n'f' mg' m'h'
      have n'mem := ns.predecessor_mem
      obtain ⟨m₀,m₀ω,m₀s⟩ := hw.exists_predecessor_of_mem_of_nonempty z mω ⟨n,n'm n n'mem⟩
      have nm₀ : M.MemberSubset n m₀ := by
        rcases wo.compare_eq_l z.1 nω m₀ω with eq | lt | gt
        · exact eq ▸ fun _ h => h
        · exact (wo.mem m₀ω).transitive n lt
        · exact (KP.mem_irrefl_d kp n (((m₀s n).mp (n'm n n'mem)).elim
            (fun nm => (wo.mem nω).transitive m₀ gt n nm)
            (fun eq => (z.1.eq_of_same_members n m₀ eq).symm ▸ gt))).elim
      obtain ⟨f,_,nf⟩ := sfn.2.2 n nω
      obtain ⟨g,_,m₀g⟩ := sfn.2.2 m₀ m₀ω
      have ff' := step n n' f f' ns nf n'f'
      have gg' := step m₀ m g g' m₀s m₀g mg'
      have hh' := step m m' g' h' ms mg' m'h'
      have old := ih m₀ m₀ω nm₀ m mω m₀s f g g' nf m₀g mg'
      have move := bd (appComm_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (appComm_delta ..) (by decide)
        (quadruple M W f g g') (quadruple M W f' g' h')
        (Fin.cases Wfix (Fin.cases ff' (Fin.cases gg' (Fin.cases hh' (fun i => Fin.elim0 i)))))
      rw [appComm_sat z.1,appComm_sat z.1] at move
      exact move.mp old
  exact ⟨seq,sfn,baseRead,step,good,comm⟩

#print axioms bounded_application_sequence

private set_predicate AppSeqNonincrease / appSeqNonincrease_m (ω θ seq m) in M :=
  ⟪∀ n ∈ ω, n ⊆ m → ∀ f g, rd_entry0_sat_l(n,f,seq) → rd_entry0_sat_l(m,g,seq) →
    ∀ x ∈ θ, ∀ y ∈ θ, ∀ w ∈ θ,
      rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,w,g) → w ⊆ y⟫

theorem application_sequence_nonincrease
    {ω V W θ j seq : M.Domain} (hw : M.IsOmega ω) (_oθ : M.IsOrdinal θ)
    (s : BoundedApplicationSequence z ω V W θ j seq) :
    ∀ m, M.mem m ω → AppSeqNonincrease (M := M) ω θ seq m := by
  let kp := ZF.modelsKP z
  have wo := hw.isOrdinal kp
  apply hw.induction
  · obtainₛ G,hG := ⟪m ∈ ω | AppSeqNonincrease(ω,θ,seq,m)⟫ using J
    exact ⟨G,hG⟩
  · intro e empty n nω ne f g nf eg x xθ y yθ w wθ xy xw
    have eq := z.1.eq_of_same_members n e (fun a => ⟨ne a,fun h => (empty a h).elim⟩)
    have fg := s.graph.1.2 e f g (eq ▸ nf) eg
    have fn := fn0_function_l kp (s.good n nω f nf).1
    exact (fn.1.2 x y w xy (fg.symm ▸ xw)) ▸ fun _ h => h
  · intro m mω ih m' ms n nω nm' f h nf m'h x xθ y yθ w wθ xy xw
    have m'ω : M.mem m' ω := by
      obtain ⟨t,succ,tω⟩ := hw.1.2 m mω
      exact (z.1.eq_of_same_members m' t (fun a => (ms a).trans (succ a).symm)).symm ▸ tω
    rcases wo.compare_eq_l z.1 nω m'ω with eq | lt | gt
    · have fh := s.graph.1.2 m' f h (eq ▸ nf) m'h
      have fn := fn0_function_l kp (s.good n nω f nf).1
      exact (fn.1.2 x y w xy (fh.symm ▸ xw)) ▸ fun _ h => h
    · have nm : M.MemberSubset n m := ((ms n).mp lt).elim
        (fun h => (wo.mem mω).transitive n h)
        (fun eq a h => (eq a).mp h)
      obtain ⟨g,_,mg⟩ := s.graph.2.2 m mω
      obtain ⟨v,vθ,xv⟩ := (s.good m mω g mg).2.1.1 x xθ
      have dec := ((s.good m mω g mg).2.2 m' m'ω ms h m'h) x xθ v vθ w wθ xv xw
      have vy := ih n nω nm f g nf mg x xθ y yθ v vθ xy xv
      exact fun a aw => vy a (dec.1 a aw)
    · exact (KP.mem_irrefl_d kp m' (nm' m' gt)).elim

/-- Goldberg §4.2's second observation, internally: every ordinal in
the bounded carrier is eventually fixed by an actual application
iterate. No external sequence of natural numbers occurs. -/
theorem application_sequence_eventually_fixes
    {ω V W θ j seq : M.Domain}
    (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (sub : M.MemberSubset θ W)
    (s : BoundedApplicationSequence z ω V W θ j seq) :
    ∀ x, M.mem x θ → ∃ n, M.mem n ω ∧ ∃ f,
      M.PairMember J n f seq ∧ Rd_entry_d x x f := by
  let kp := ZF.modelsKP z
  have wo := hw.isOrdinal kp
  have noninc := application_sequence_nonincrease z hw oθ s
  obtainₛ Bad,hBad := ⟪x ∈ θ | ¬ ∃ n ∈ ω, ∃ f,
    rd_entry0_sat_l(n,f,seq) ∧ rd_entry0_sat_l(x,x,f)⟫ using J
  intro x xθ
  apply Classical.byContradiction
  intro no
  obtain ⟨b,bB,min⟩ := oθ.least_eq_l z.1 (fun a ha => ((hBad a).mp ha).1)
    ⟨x,(hBad x).mpr ⟨xθ,no⟩⟩
  obtain ⟨bθ,bad⟩ := (hBad b).mp bB
  obtainₛ Values,hValues := ⟪v ∈ θ | ∃ n ∈ ω, ∃ f,
    rd_entry0_sat_l(n,f,seq) ∧ rd_entry0_sat_l(b,v,f)⟫ using J
  obtain ⟨e,e0,eω⟩ := hw.1.1
  obtain ⟨f,_,ef⟩ := s.graph.2.2 e eω
  obtain ⟨v,vθ,bv⟩ := (s.good e eω f ef).2.1.1 b bθ
  obtain ⟨y,yVal,minVal⟩ := oθ.least_eq_l z.1 (fun t ht => ((hValues t).mp ht).1)
    ⟨v,(hValues v).mpr ⟨vθ,e,eω,f,ef,bv⟩⟩
  obtain ⟨yθ,n,nω,f',nf',by'⟩ := (hValues y).mp yVal
  obtain ⟨n',ns,n'ω⟩ := hw.1.2 n nω
  obtain ⟨g,_,n'g⟩ := s.graph.2.2 n' n'ω
  obtain ⟨w,wθ,bw⟩ := (s.good n' n'ω g n'g).2.1.1 b bθ
  have dec := (s.good n nω f' nf').2.2 n' n'ω ns g n'g b bθ y yθ w wθ by' bw
  have eq : y=w := (minVal w ((hValues w).mpr ⟨wθ,n',n'ω,g,n'g,bw⟩)).elim id
    (fun yw => (KP.mem_irrefl_d kp y (dec.1 y yw)).elim)
  obtain ⟨a,aθ,ab⟩ := dec.2.mp (eq ▸ fun _ h => h)
  have absub := (s.good n nω f' nf').2.1.2.1 a aθ b bθ ab
  have alt : M.mem a b := by
    rcases oθ.compare_eq_l z.1 aθ bθ with eq | lt | gt
    · exact (bad ⟨n,nω,f',nf',eq ▸ ab⟩).elim
    · exact lt
    · exact (KP.mem_irrefl_d kp b (absub b gt)).elim
  have aFix : ∃ m, M.mem m ω ∧ ∃ h, M.PairMember J m h seq ∧ Rd_entry_d a a h := by
    apply Classical.byContradiction
    intro an
    rcases min a ((hBad a).mpr ⟨aθ,an⟩) with eq | ba
    · exact KP.mem_irrefl_d kp b (eq.symm ▸ alt)
    · exact KP.mem_irrefl_d kp b ((oθ.mem bθ).transitive a alt b ba)
  obtain ⟨m₀,m₀ω,h,m₀h,aa⟩ := aFix
  have max : ∃ m, M.mem m ω ∧ M.MemberSubset n m ∧ M.MemberSubset m₀ m := by
    rcases wo.compare_eq_l z.1 nω m₀ω with eq | lt | gt
    · exact ⟨m₀,m₀ω,eq ▸ fun _ h => h,fun _ h => h⟩
    · exact ⟨m₀,m₀ω,(wo.mem m₀ω).transitive n lt,fun _ h => h⟩
    · exact ⟨n,nω,fun _ h => h,(wo.mem nω).transitive m₀ gt⟩
  obtain ⟨m,mω,nm,m₀m⟩ := max
  obtain ⟨h',_,mh'⟩ := s.graph.2.2 m mω
  obtain ⟨a',a'θ,aa'⟩ := (s.good m mω h' mh').2.1.1 a aθ
  have downward := noninc m mω m₀ m₀ω m₀m h h' m₀h mh' a aθ a aθ a' a'θ aa aa'
  have upward := (s.good m mω h' mh').2.1.2.1 a aθ a' a'θ aa'
  have eqA := z.1.eq_of_same_members a a' (fun t => ⟨upward t,downward t⟩)
  have fixA : Rd_entry_d a a h' := eqA.symm ▸ aa'
  obtain ⟨m',ms,m'ω⟩ := hw.1.2 m mω
  obtain ⟨h'',_,m'h''⟩ := s.graph.2.2 m' m'ω
  obtain ⟨b',b'θ,bb'⟩ := (s.good m' m'ω h'' m'h'').2.1.1 b bθ
  have comm := s.comm n nω m mω nm m' m'ω ms f' h' h'' nf' mh' m'h''
    a (sub a aθ) b (sub b bθ) a (sub a aθ) b' (sub b' b'θ) b (sub b bθ)
    ab fixA bb' ab
  have eqB := z.1.eq_of_same_members b' b (fun t => ⟨comm.1 t,comm.2 t⟩)
  exact bad ⟨m',m'ω,h'',m'h'',eqB ▸ bb'⟩

#print axioms application_sequence_nonincrease
#print axioms application_sequence_eventually_fixes

private set_predicate AppPointFixed / appPointFixed_m (A f) in M satisfies appPointFixed_sat :=
  ⟪∀ x ∈ A, rd_entry0_sat_l(x,x,f)⟫

private theorem appPointFixed_delta {n : Nat} (A f : Term n) : Formula.IsDelta0 (appPointFixed_m A f) :=
  .forallMem _ (rd_entry0_delta_l ..)

set_predicate AppPointMove / appPointMove_m (W f g) in M satisfies appPointMove_sat :=
  ⟪∀ A ∈ W, ∀ B ∈ W, rd_entry0_sat_l(A,B,f) →
    AppPointFixed(A,f) → AppPointFixed(B,g)⟫

theorem appPointMove_delta {n : Nat} (W f g : Term n) :
    Formula.IsDelta0 (appPointMove_m W f g) :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (appPointFixed_delta ..) (appPointFixed_delta ..))))

private set_predicate AppSeqPointMove / appSeqPointMove_m (ω W seq n) in M :=
  ⟪∀ m ∈ ω, Formula.satisfies_isSuccessor_iff(m,n) → ∀ f g,
    rd_entry0_sat_l(n,f,seq) → rd_entry0_sat_l(m,g,seq) → AppPointMove(W,f,g)⟫

/-- Applying the high embedding to a pointwise fixed set gives a set
pointwise fixed by the next application iterate. This useful
application identity holds for every actual internal natural stage. -/
theorem application_sequence_pointmove
    {ω α V c R j W θ seq : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (Wfix : Rd_entry_d W W j)
    (s : BoundedApplicationSequence z ω V W θ j seq) :
    ∀ n, M.mem n ω → AppSeqPointMove (M := M) ω W seq n := by
  have tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  let env₂ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  apply hw.induction
  · obtainₛ G,hG := ⟪n ∈ ω | AppSeqPointMove(ω,W,seq,n)⟫ using J
    exact ⟨G,hG⟩
  · intro e empty m mω ms f g ef mg A AW B BW AB points
    have ABj := (s.first e f empty ef A B AW).mp AB
    have fg := s.successor e m f g ms ef mg
    have tr := bd (appPointFixed_m (.bound 0) (.bound 1)) (appPointFixed_delta ..) (by decide)
      (env₂ A f) (env₂ B g) (Fin.cases ABj (Fin.cases fg (fun i => Fin.elim0 i)))
    rw [appPointFixed_sat z.1,appPointFixed_sat z.1] at tr
    exact tr.mp points
  · intro n nω ih n' ns m mω ms g h n'g mh
    obtain ⟨n₀,n₀s,n₀ω⟩ := hw.1.2 n nω
    have n'ω : M.mem n' ω := (z.1.eq_of_same_members n' n₀ (fun x => (ns x).trans (n₀s x).symm)).symm ▸ n₀ω
    obtain ⟨f,_,nf⟩ := s.graph.2.2 n nω
    have fg := s.successor n n' f g ns nf n'g
    have gh := s.successor n' m g h ms n'g mh
    have old := ih n' n'ω ns f g nf n'g
    have move := bd (appPointMove_m (.bound 0) (.bound 1) (.bound 2)) (appPointMove_delta ..) (by decide)
      (triple M W f g) (triple M W g h)
      (Fin.cases Wfix (Fin.cases fg (Fin.cases gh (fun i => Fin.elim0 i))))
    rw [appPointMove_sat z.1,appPointMove_sat z.1] at move
    exact move.mp old

#print axioms application_sequence_pointmove
end Goldberg.Internal
