# The rounding-cut Prikry test: the exact small-pool premise fails

**Verdict (paper proof in ZF, not a Lean forcing theorem).** Suppose the proposed tree-Prikry forcing at `κ = cf(ξ) > μ` actually exists with the completeness specified below. It preserves the old chart and can preserve the same rank Berkeley cardinal. But it **destroys** the precise countable collection statement needed to reuse the ground no-short-limit proof. This is an obstruction to that argument, not a contradiction in the ground model, an existence theorem for the forcing measure, or a solution of Q5.2.

### Data and ground dependencies

Work in a ground universe of ZF. Let η be a singular almost-supercompact threshold as in the repository, μ = η⁺ regular, with the ordinary μ-club filter ordinal-μ-complete. Fix the ground rounding data at μ (the original filter/atom, function, and ordinal reduced-power chart). For an ordinary club C write t(C) for its rounding rank. We use the already established facts that t is monotone under shrinking a club, and its range is cofinal in a limit ξ with all t(C) strictly below ξ. No construction of a new minimal atom in an extension is needed.

Two ground facts used here are [no_large_injection_into_rank_below_asc and ordinal_filter_intersection_of_asc_rank_onto](Goldberg/Q52RankFamilyIntersection.lean). For every γ < η there is no injection μ → P(Vγ), since P(Vγ) = V(γ+1) and η is a limit. Every nonempty family of μ-clubs presented as the range of a map from Vη has a common club C₀ contained in them all. The latter follows by applying the cited intersection lemma to the ordinary club filter, then taking a club inside its filter member. Consequently the ranks of such a family are bounded by **one** t(C₀) < ξ, by [round_rank_monotone](Goldberg/Q52ClubRoundingRank.lean).

### 1. What this forcing actually freezes

Let W be a uniform ultrafilter on the regular ordinal κ, closed under intersections of all actual ordinal-indexed families of length **at most μ**. This is stronger than closure under lengths strictly below μ. For this section no rank-Berkeley lifting assumption or normality is required.

**Claim.** W is closed under families indexed by Vη × μ. First fix γ < η and a ground family (A_y : y ∈ Vγ) of members of W. For a < κ let R(a) = {y ∈ Vγ : a ∉ A_y}. The range of R is well-orderable by the least preimage of each pattern. Its cardinal is < μ, since otherwise μ injects into P(Vγ). By completeness one pattern is constant on a W-large set (else intersect the complements of the fibers). That pattern must be empty: any single y in a nonempty pattern would witness a W-large set disjoint from A_y. Thus the **literal intersection** of the family belongs to W. This uses neither a choice of witnesses from many patterns nor a wellorder of Vγ.

For a Vη-indexed family take the exact intersections of its restrictions to Vγ for γ < η. They are unique, so Replacement and η < μ give the full intersection in W. Finally take the exact Vη-intersection for each of the μ columns, and use the length-μ closure of W. This proves the claim.

Let G be generic for [Adkisson–Ben Neria's tree forcing P(W), Definition 19 and Corollary 25](https://arxiv.org/pdf/2511.07622#page=9). Apply Corollary 25 with trivial auxiliary forcing and ground indexing set Vη × μ. There are **no new subsets of (Vη)ᴠ × μ**. The same result with indexing set μ gives no new subsets of μ. Transfinite induction through η gives Vη in the extension equal to the old Vη: once a ground Vγ is unchanged, its individual subsets cannot be new, by the first preservation fact and a fixed column. At limits take unions.

It follows that *every* extension table h : Vη → P(μ) already belongs to the ground: its entire membership table {(z,a) : a ∈ h(z)} is one subset of the frozen product. This is stronger than preservation of individual subsets of μ. It does **not** assert preservation of P(P(μ)).

No new P(μ) alone preserves all functions μ → μ (code μ × μ into μ in ZF), clubs on μ, cofinality and cardinal comparisons through μ, and the ordinal chart on the fixed functions modulo the old atom. Thus the t(C) and ξ are unchanged ordinals. It also preserves the ground completeness assertion for the ordinary μ-club filter: sequences of fewer than μ subsets of μ are still ground-coded. We do not assert preservation of arbitrary ultrapowers or of full Łoś.

### 2. The explicit family on which collection fails

Now take κ = cfᴠ(ξ) > μ and fix a ground increasing cofinal map d : κ → ξ. The generic sequence is cofinal in κ (every ground tail is W-large and stems of arbitrary finite length are dense). Its finite running maxima followed by d yield a nondecreasing ω-sequence v cofinal in ξ. Define internally in the extension

    O_n = { C : C is an ordinary μ-club and t(C) > v(n) }.

Every O_n is nonempty; as an individual set it is even old, by the old parameters and the ordinal v(n). But **no** h : Vη → P(μ) hits every O_n. Indeed, if h existed it would be ground by §1. Replacing each nonclub value by the full club μ gives a ground Vη-indexed family of clubs with the same hitting property. Its ranks are bounded by t(C₀) < ξ by the ground intersection argument. Choose n with v(n) ≥ t(C₀): this family misses O_n. Exactly the same argument rules out hits on every member of an infinite cofinal subsequence of the v(n).

In particular there is no new Vη-image pool of clubs hitting those rows. Even a purported pool with extraneous nonclubs cannot help: given a presentation as an actual image of Vη, replace nonclubs by μ. This directly **refutes** the extension instance of [wellordered_hitting_function_of_asc](Goldberg/Q52WellorderedCollection.lean) at length ω for the old threshold η. More generally, there cannot be any extension threshold η′ with ω < η′ ≤ η satisfying that theorem's almost-supercompactness hypotheses: a Vη′-indexed hitting map could be extended to a Vη-indexed one by the constant default μ outside Vη′. This conclusion concerns those specific bounded thresholds, not the existence of almost supercompacts above η.

### 3. The separate rank-Berkeley lift

For this paragraph assume in addition that the ground λ < μ is rank Berkeley and W is an actual well-founded ordinary-club ultrafilter on κ containing Eᵏ_ω (ordinals of cofinality ω). To see the distinction between this lift and the failed collection lift:

* For a prescribed extension rank and critical lower bound below λ, use a large correct ground rank. Include κ, W's Ketonen rank, λ, the target height and the finitely many ordinal entries of a given forcing stem among the fixed markers of the chosen rank-Berkeley embedding j. [Goldberg, Proposition 4.8 and its proof](https://arxiv.org/pdf/2106.05916#page=20) fixes each well-founded ultrafilter at that fixed Ketonen rank on the fixed carrier, not just an arbitrary unmarked measure. Finite ordinal markers and bounded rank names are treated in the [existing lift audit, §§1–3](Q52-PrikryAudit.md).
* The closure points of j on κ contain an ordinary club (κ regular uncountable). At one of those points α with cf(α)=ω the image of an actual ω-cofinal function shows j(α)=α. Consequently Fix(j) ∩ κ ∈ W. Intersect all future successors of the given condition with this set. The resulting condition forces the *entire* generic branch to consist of j-fixed ordinals, because its existing finite stem was fixed too. The set of conditions admitting such a ground j is dense for the prescribed height and bound; j need not be chosen uniformly for all conditions.
* The branch reconstructs its actual generic filter (same-stem trees intersect). For p ∈ G the generic branch passes through j(p), hence j(p) ∈ G. The name lift [as in the audit, §3](Q52-PrikryAudit.md) therefore gives a genuine elementary self-map of the extension target rank, agreeing with j on ordinals. λ remains a cardinal already by the no-new-P(μ) assertion. This yields rank Berkeley for the **same** λ under these additional hypotheses.

In contrast an old small-source ASC witness e : V_a → V_b, a < η, which maps a ground regular κ̄ > ω to κ, does not itself remain elementary into V_b[G] if the ranks are tall enough to read these cofinalities. Its source rank is unchanged, whereas the target now contains an ω-sequence cofinal in κ. Section 2 rules out even finding a different ASC witness system for the same bounded threshold.

**Boundary of the result.** Nothing here yields an appropriately complete ordinary-club atom at this particular κ; κ = μ is outside the argument. Even granting all forcing inputs, one obtains loss of bounded collection, not a contradiction proving or refuting weak Mahloness. A route based on preserving the same short-hitting statement for this forcing cannot close the rounding cut.
