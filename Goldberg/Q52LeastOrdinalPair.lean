import Goldberg.MahloReduction
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! Generic internal lexicographic minima of definable ordinal pairs.
The predicate can contain arbitrary first-order quantifiers; only
ordinary ZF Separation and successor ordinal truncation are used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)

/-- Coordinates are newest-first: variable 0 is b, variable 1 is a. -/
def lexPairEnv (M : Structure.{u}) (a b : M.Domain) : Env M 2 :=
  ⟨Fin.cases b (fun _ => a), fun _ => a⟩

def ordinalPair_m (p : Formula 1 2) : Formula 1 2 :=
  .conj (Formula.isOrdinal (.bound 1)) (.conj (Formula.isOrdinal (.bound 0)) p)

def leastOrdinalPair_m (p : Formula 1 2) : Formula 1 2 :=
  .conj (ordinalPair_m p) <|
    .conj
      (Formula.forallMem (.bound 1) (.neg (.existsE
        ((ordinalPair_m p).rename (fun i => ⟨i.val, by omega⟩)))))
      (Formula.forallMem (.bound 0) (.neg
        ((ordinalPair_m p).rename (Fin.cases 0 (fun _ => 2)))))

theorem ordinalPair_closed {p : Formula 1 2} (cl : p.FreeClosed) :
    (ordinalPair_m p).FreeClosed := by
  exact ⟨Formula.isOrdinal_freeClosed _ rfl, Formula.isOrdinal_freeClosed _ rfl, cl⟩

theorem leastOrdinalPair_closed {p : Formula 1 2} (cl : p.FreeClosed) :
    (leastOrdinalPair_m p).FreeClosed := by
  simp [leastOrdinalPair_m, Formula.forallMem, Definitional.Formula.FreeClosed,
    Definitional.Term.weaken, Definitional.Term.rename, Definitional.Term.bind,
    Definitional.Formula.freeClosed_rename, ordinalPair_closed cl,
    Definitional.Term.freeSupport, Definitional.Term.newest]

def OrdPairHolds (p : Formula 1 2) (a b : M.Domain) : Prop :=
  M.IsOrdinal a ∧ M.IsOrdinal b ∧ Formula.satisfies (lexPairEnv M a b) p

def LeastOrdPairHolds (p : Formula 1 2) (a b : M.Domain) : Prop :=
  OrdPairHolds p a b ∧ (∀ c, M.mem c a → ¬ ∃ d, OrdPairHolds p c d) ∧
  ∀ d, M.mem d b → ¬ OrdPairHolds p a d

theorem ordPair_sat {p : Formula 1 2} (cl : p.FreeClosed) (ρ : Env M 2) :
    Formula.satisfies ρ (ordinalPair_m p) ↔ OrdPairHolds p (ρ.bound 1) (ρ.bound 0) := by
  simp only [ordinalPair_m, OrdPairHolds, Formula.satisfies_conj_iff,
    Formula.satisfies_isOrdinal_iff, Definitional.Term.eval]
  rw [Formula.closed_env_l p cl (η := lexPairEnv M (ρ.bound 1) (ρ.bound 0)) (by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i)]

theorem leastOrdPair_sat {p : Formula 1 2} (cl : p.FreeClosed) (ρ : Env M 2) :
    Formula.satisfies ρ (leastOrdinalPair_m p) ↔
    LeastOrdPairHolds p (ρ.bound 1) (ρ.bound 0) := by
  simp only [leastOrdinalPair_m, LeastOrdPairHolds, Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_rename, ordPair_sat cl,
    Definitional.Term.eval]
  rfl

include z in
/-- Lexicographic minimum exists in the actual model, without assuming
external well-foundedness of its ordinals. -/
theorem leastOrdinalPair_exists {p : Formula 1 2} (cl : p.FreeClosed)
    (h : ∃ a b : M.Domain, OrdPairHolds (M := M) p a b) :
    ∃ a b : M.Domain, LeastOrdPairHolds (M := M) p a b := by
  obtain ⟨a₀,b₀,h₀⟩ := h
  let base : Env M 0 := ⟨Fin.elim0,fun _ => a₀⟩
  let φ : UnarySchema 0 := ⟨closedₛ[ordinalPair_closed cl] .existsE (ordinalPair_m p)⟩
  have ev1 (a : M.Domain) : φ.denote base a ↔ ∃ b, OrdPairHolds p a b := by
    rw [UnarySchema.denote_iff]
    simp only [φ, Definitional.ClosedFormula.erase_of_open, Formula.satisfies_exists_iff, ordPair_sat cl]
    rfl
  obtain ⟨a,oa,hA,minA⟩ := ZF.ordinal_min_l z φ base h₀.1 ((ev1 a₀).mpr ⟨b₀,h₀⟩)
  obtain ⟨b,hB⟩ := (ev1 a).mp hA
  let ψ : UnarySchema 1 := ⟨closedₛ[ordinalPair_closed cl] ordinalPair_m p⟩
  have ev2 (v : M.Domain) : ψ.denote (base.push a) v ↔ OrdPairHolds p a v := by
    rw [UnarySchema.denote_iff]
    simp only [ψ, Definitional.ClosedFormula.erase_of_open, ordPair_sat cl]
    rfl
  obtain ⟨b',ob',hB',minB⟩ := ZF.ordinal_min_l z ψ (base.push a) hB.2.1 ((ev2 b).mpr hB)
  exact ⟨a,b',(ev2 b').mp hB',fun c hc h => minA c hc ((ev1 c).mpr h),
    fun v hv h => minB v hv ((ev2 v).mpr h)⟩

include z in
/-- Two least pairs must be literally equal, so the single reflected
formula fixes both parameters under any elementary self-map. -/
theorem leastOrdinalPair_unique {p : Formula 1 2} {a b c d : M.Domain}
    (ha : LeastOrdPairHolds (M := M) p a b) (hc : LeastOrdPairHolds (M := M) p c d) : a = c ∧ b = d := by
  have ac : a = c := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ha.1.1 hc.1.1 with e | e | e
    · exact e
    · exact (hc.2.1 a e ⟨b,ha.1⟩).elim
    · exact (ha.2.1 c e ⟨d,hc.1⟩).elim
  subst c
  refine ⟨rfl,?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ha.1.2.1 hc.1.2.1 with e | e | e
  · exact e
  · exact (hc.2.2 b e ha.1).elim
  · exact (ha.2.2 d e hc.1).elim

#print axioms leastOrdinalPair_exists
#print axioms leastOrdinalPair_unique
#print axioms leastOrdPair_sat
end Goldberg.Internal

