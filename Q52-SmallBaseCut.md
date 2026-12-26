# Q5.2: a small-base constructible cut, and its remaining rank-Berkeley obstruction

**Status:** paper proof of a ZF *model-cut lemma*, plus an obstruction to the proposed countable invariant embedding base. This is not a model of rank Berkeley unless the separate embedding-witness requirement is established. It is not a counterexample to Q5.2.

## 1. Small-base cut lemma in ZF

Let A=Vλ for an infinite limit ordinal λ. The same argument allows finitely many or an actual countable collection of additional subsets of A as base parameters. Take a transitive base B consisting of A, its elements, those additional objects, and their transitive closure. Such a base is an actual image of A times ω (A is closed under finite tuple coding). Write L(B) for the constructible hierarchy over this transitive base, starting with B and iterating Def, with B available as a base parameter. The usual relativized constructible hierarchy is a transitive inner model of ZF. Assume δ>rank(B) is a regular uncountable limit cardinal and θ(B)<δ (Lindenbaum number, the least ordinal not a surjective image of B).

**Claim: Lδ(B) satisfies ZF.** No wellorder of B or simultaneous Choice of any witnesses is needed.

### Ordinal-code and range bounds

Every element of Lα(B) has a finite construction code: ordinal stage labels, formula numbers and a finite tuple of base elements. Existence of such a finite code is proved by ordinary transfinite induction on α; a successor-stage definition uses finitely many elements of earlier stages, so only finite Choice is involved. Evaluation of a given finite code is unique by set satisfaction. Since A absorbs finite tuple coding and B is its small finite/countable extension, the code families have actual presentations of the form A times an ordinal. In particular for α<δ there is one such presentation of Lα(B) with ordinal factor β<δ.

For any actual function from B×β to an ordinal, each i-slice range is a wellordered set with increasing order type <θ(B). This follows from the actual slice surjection and uniqueness of the wellorder type. Collect the canonical increasing enumerations (Replacement, no choices). The whole image is a partial surjective image of β×θ(B). Thus its wellordered cardinality is at most max(|β|,θ(B),ω), and its order type is below the successor of this cardinal. If β<δ, this is a **uniform** ordinal bound below δ, not merely a separate no-surjection assertion for each function. The same bounds apply to maps from finite products of base-coded carriers. Equivalently one may take A as the base coding factor throughout.

### Collection

Given an internal total relation on x∈Lδ(B), ambient set satisfaction of Lδ(B) defines the unique least construction stage of a witness for each input. This is an actual function into δ, on a subset of one low level Lα(B). Extend it by a default value over that level and use the presentation bound above. The ranks are bounded below δ, and one larger actual constructible level (itself an element of Lδ(B)) contains a witness for every input. This proves Collection without choosing one witness per input. Separation is addressed below; Replacement then follows.

### Power Set: a uniform condensation-bound argument

It is important not merely to prove that each L(B)-subset of x appears somewhere below δ; a single bound on all their appearance levels is needed.

Fix x∈Lα(B), α<δ, and consider arbitrary y⊆x with y∈L(B). Pick a limit ν high enough that y∈Lν(B). Work with a **set structure** having the two sorts Lν(B) and the ordinal index set ν. In addition to membership and the ordinal order, include:
* the level relation “z∈Lξ(B)” for ξ<ν;
* the actual uniform set-satisfaction relation for every Lξ(B);
* the relation specifying the formula code and finite parameter tuple defining a successor-level subset.
These are actual set predicates in the ambient universe. Ordinary finite tuples of elements of a fixed earlier level occur in later levels, since ν is a limit; one can equivalently add their finite-tuple evaluation relations.

By the finite construction coding, the structure's domain has an actual surjection from A×K, where K is a wellordered ordinal coding the syntactic/ordinal components of the evaluation codes (K need not be below δ). Start a seed H₀ containing the entire Lα(B), y, the base pointwise, and the ordinal code for stage 0. Its cardinal presentation has an ordinal factor below δ with a bound depending on α and A **but not on y or ν**.

Construct H_{n+1} from H_n as follows. For each internal formula code and finite parameter tuple in H_n for which an existential assertion holds in the set structure, take the least **ordinal part** k∈K for which some A-parameter value at code k gives a witness. Include *all* evaluations at each such k, not one chosen A-parameter. This is one actual operation by Separation and Replacement. If H_n is presented by A×β_n, the wellordered set K_n of selected ordinal code parts is an image of the presentation of the formula/tuple indices. The preceding slice bound puts its order type below the successor of max(|β_n|,θ(A),ω). Hence we can fix presentation bounds β_n by iterating cardinal successors, independently of ν and y. There is no need to choose a sequence of presentations: K_n itself is canonical, and its increasing enumeration is unique.

Let H=⋃_{n<ω}H_n. The selected-code union admits a real ordinal presentation of length <δ: canonically enumerate each K_n, bound all their lengths by one ordinal below δ, and use the least n containing a given code. Thus H has an actual A×β_* presentation with β_*<δ, uniformly in y and ν. Tarski–Vaught gives H elementary in the expanded set structure because all witness evaluations of each selected ordinal code were included. The index sort H∩ν has increasing order type ν̄ below one fixed ordinal κ<δ by the uniform range bound.

For clarity, the relevant generalized condensation is verified directly here, instead of assuming an arbitrary condensation theorem for L(B):
1. The membership part of H is extensional by elementarity and wellfounded as a subrelation of membership, so its Mostowski collapse exists in ZF. It fixes the transitive base and the entire transitive Lα(B), pointwise.
2. For any ξ in the index sort, H∩Lξ(B) is elementary in Lξ(B): the expanded satisfaction predicate allows Tarski–Vaught for that particular level. Its collapse therefore computes satisfaction consistently with that induced substructure.
3. Induct over the collapsed index order. At index 0 the collapsed level is B. At a successor stage ξ+1, any element of H∩L_(ξ+1)(B) has in H a defining formula code and parameter tuple from Lξ(B), by the definition relation and elementarity. Its collapse is the corresponding definable subset of the collapsed preceding level. Conversely each such definable subset is represented by a set in H at the successor stage, again by the definition relation and elementarity. At a limit ξ, the level predicate ensures every element of H∩Lξ(B) belongs to an earlier H-indexed level. The index sort is closed under ordinal successor and predecessor when these are defined, so its collapsed successor/limit stages really have the requisite form.
4. Consequently the collapsed membership domain is exactly L_{ν̄}(B), where ν̄ is the order type of the retained index sort (the union of its levels). Since H contains y and all elements of x in the fixed transitive seed, y is fixed by the collapse. Thus y∈L_ν̄(B)⊆Lκ(B).

The bound κ was independent of the chosen y and ν. Hence every L(B)-subset of x is in an actual single level Lκ(B), κ<δ. Separating the subsets of x from that set yields the full L(B)-powerset of x at a finitely later stage below δ. It is exactly the powerset for Lδ(B), since Lδ(B) has no subsets outside L(B).

Finally separation over Lδ(B) for any formula and parameters is carried out in L(B) using the satisfaction predicate of the *set* Lδ(B). The resulting subset lies below δ by the Power Set argument. The remaining ZF axioms are inherited by the transitive hierarchy or are obtained by the usual definability step for pairs, unions and the empty set; Infinity is present in the base. This proves the claim.

## 2. Application to the proposed first-weak-Mahlo cut

If δ is the least weak Mahlo strictly above a rank Berkeley λ, the even-to-odd sparsity argument in Q52-RegularASC-Barrier.md gives θ(Vλ)<δ. Consequently the small-base lemma applies to Lδ(Vλ), and would also apply to an actual countable family of additional low graph parameters (each subset of Vλ) attached to that base. In contrast, adjoining the **whole** Vλ+1 may lose the smallness condition. This is a genuine possible ZF cut that avoids assuming the entire rank Vδ has Replacement.

It is not yet an adequate countermodel. There are two independent requirements:

* The final inner model must actually regard λ as rank Berkeley. A ground elementary self-map restricted to an invariant inner class need not have its bounded graph *in that class*. For λ rank Berkeley one needs an actual such graph for all internal target ranks and all critical thresholds. The bounded reconstruction for L(Vη+1) using full prewellorder-code sets does not supply this for Lδ(Vλ) or across a ZF model's own code-height bound.
* Even if RB were preserved, **weak Mahloness need not be downward absolute to this inner cut**. Its regular cardinals below δ may include ground singular ordinals (their short cofinal maps can be absent), and its club family may be smaller. This differs from the literal transitive rank Vδ, where the relevant bounded ordinal functions and subsets would all be present. Minimality of δ in the ground does not by itself ensure no inner weak Mahlo between λ and δ. A separate regular/club correctness argument is required.

## 3. Why the countable low-graph orbit does not give an invariant base

Suppose a rank map j fixes λ and its actual critical sequence is cofinal in λ. Suppose E is an actual countable set of elementary low graphs k:Vλ→Vλ with cofinally many critical points below λ. Then E **cannot** be invariant under j.

Indeed if j(E)=E, apply j to an actual ω-enumeration of E. All natural indices are fixed, so j″E=E. The critical-point operation for these graphs is preserved by elementarity. Consequently j maps the cofinal wellordered set of their critical ordinals onto itself, hence pointwise fixes it. But every ordinal between crit(j) and the supremum of j's critical sequence is moved by j, a contradiction. This applies more generally to a presented set with pointwise fixed enumeration domain. It rules out the naive invariant countable application-algebra/base scheme; membership is not rescued merely by adding one low graph as a set parameter.

An invariant **small approximation tree** T⊆Vλ can instead be defined as all bounded restrictions of elementary low graphs meeting specified rank-Berkeley conditions. It is definable from fixed λ and thus invariant. Its low nodes, however, are not actual cofinal branches in the constructible model. In ZF ill-foundedness of a not-wellorderable tree need not give an actual ω-branch, and rank Berkeley does not supply arbitrary low dependent choice. Neither ordinal definability of T nor existence of its external branches proves the internal graph requirement.

The preceding argument by itself leaves actual RB preservation and correctness of the no-Mahlo conclusion unresolved. The later verified global SVC incompatibility in §4 now excludes this specific small-base model family.

## 4. Final exclusion of this small-base model family by the verified global SVC obstruction

The actual Lean theorem [Goldberg.Q52NoSVC.rankBerkeley_no_small_violation_of_choice](Goldberg/Q52NoSVC.lean), commit 902bac42, proves in an arbitrary model of ZF that a rank Berkeley cardinal rules out SVC(X) for every set X. It uses the genuine complete sample-filter obstruction at a high singular ASC successor, an actual Hartogs bound on the proposed base, and the actual set of all tagged injections into the predecessor. It does not assume forcing restores AC or take the incompatibility from a citation.

A model of full ZF of the literal small-base constructible form Lδ(B) satisfies SVC for a set coding its base: all its sets occur at actual constructible stages, the finite definition-code presentations are available internally in that model, and restriction/padding gives a presentation of any nonempty target from the base times an ordinal. The definability hierarchy and these presentations are computed internally because the model satisfies ZF and contains its transitive base. For the empty target use the zero ordinal factor. Thus the same verified incompatibility excludes rank Berkeley in **any** such ZF small-base cut. There is no need to assume that its embedding graphs can be reconstructed: under these hypotheses they cannot all be present. This completes the negative audit of this proposed countermodel family, not of arbitrary inner models or arbitrary rank cuts.
