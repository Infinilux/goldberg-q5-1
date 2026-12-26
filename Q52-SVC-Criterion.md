# Q5.2: the local ordinal-product criterion and why global SVC is not a case

**Status:** This is a checked conditional route, not an answer to Q5.2 from bare rank Berkeley. In particular, global SVC is **not** a compatible extra hypothesis here.

## Checked local construction

In `Goldberg/Q52SVC.lean` (commit [441c967](https://github.com/Infinilux/goldberg-q5-1/commit/441c9670e777a42b8885a05783a55d190de533f1)), work in the original internal ZF model. Let (U) be a normal uniform ultrafilter on regular (delta). On a (U)-large set (S), let every (ain S) have actual cofinality (gamma<a). Let (F_a) be the set of strictly increasing (gamma)-cofinal sequences in (a).

It suffices to find **some** collecting set (W) with (Wcap F_a
earnothing) for each (ain S), and one actual surjection
[
p:X	imeseta	woheadrightarrow W
]
where (eta) is an ordinal and (operatorname{Hartogs}(mathcal P(X))<delta).

For each (a), let (i_a) be the least ordinal index (i<eta) such that the (i)-th product row meets (F_a). Replacement produces the actual graph of (amapsto i_a); it does not choose any particular cofinal sequence. Separate the pool consisting of all witnesses from the selected row of each target. A cofinal sequence has only one target (its supremum), so the resulting local fiber is the image of a subset of (X), not a union of rows coming from other targets. Its partial surjection extends to a total one for that fiber, using one default witness whose existence was established **at that point**. Thus (X	woheadrightarrow P_a) internally.

The earlier checked `pool_local_onto` proves that every internal collecting pool has (P_a	woheadrightarrow a) on a (U)-large subset. Choose such an (a) above (operatorname{Hartogs}(mathcal P(X))) using uniformity. Composition gives (X	woheadrightarrow a), contradicting the Hartogs bound (the fibers of a surjection to an ordinal inject that ordinal into (mathcal P(X))).

The exact checked target is `regulars_large_of_local_product_cover`: if such a product presentation is available for the homogeneous singular family on the **same** measured ordinal, its measure must concentrate on regular cardinals. `weaklyMahlo_of_local_product_cover` reaches Mahloness; `question52_of_rankBerkeley_local_product` invokes the now-checked arbitrarily high normal measure theorem.

The remaining step is to derive this **local** product presentation (or a weaker local thinness bound) for a suitable high normal measure from rank Berkeley alone. Goldberg 2.24 provides a collecting set whose Scott cardinal bound depends on the length of the indexed family. It does not supply a single small (X) and an ordinal of arbitrary size with the stated product presentation.

## Why a global SVC assumption would be inconsistent with rank Berkeley

This section is a **paper-level argument**, not a formal Lean theorem. See Duncan–Goldberg–Karagila, [*Large cardinals, small violations of choice* (2026), Fact 2.2 and Theorem 3.5](https://arxiv.org/pdf/2611.05140#page=6), and Goldberg, [*Measurable cardinals and choiceless axioms*, Theorem 4.11](https://arxiv.org/pdf/2106.05916#page=21). The small-forcing argument in the former applies equally to the universe if the universe itself satisfies SVC.

Assume global SVC. By the equivalence with small forcing restoring Choice, there is a set forcing (mathbb P) such that in a generic extension (V[G]), Choice holds. In that extension choose a regular uncountable cardinal (delta) above both the size of (mathbb P) and the ground-model ordinal beyond which Goldberg 4.11 applies. Then (delta) is already regular in (V): a ground-model short cofinal sequence or collapse would persist in the extension.

1. Small forcing cannot destroy ground-model stationarity at this (delta). For a name of a club below (delta), choose a condition in (G) forcing that it is a club. For each (alpha<delta), the possible decided values of the least subsequent point of that club are indexed by (mathbb P). This set of possible ordinal values is an actual ground-model set, by the forcing relation. Its supremum is bounded below (delta), since this is true in (V[G]), where (|mathbb P|<delta). The function of these bounds belongs to (V). Its limit closure points above a fixed initial bound form a ground-model club contained in the named extension club. In particular (S=E^delta_{omega}), as computed in (V), remains stationary.
2. In the choice extension split this same (S) into (delta) many pairwise disjoint stationary subsets, and fix a name for the sequence of pieces. Work below a condition forcing this partition. For each index (i<delta), its actual piece in the extension is the union, over conditions in (G) below that condition, of the ground-model sets of points whose membership in piece (i) is forced by the respective condition. At least one of these ground-model sets is stationary in the extension, since (|mathbb P|<delta). It is then stationary in the ground model.
3. By regularity of (delta) and Choice in the extension, one fixed condition (qin G) works for (delta)-many indices. In (V), form the sets
   [
   T_i={alpha<delta:qVdash checkalphaindot S_i}
   ]
   and the set of indices (i) for which (T_i) is ground-model stationary. The latter index set is in (V) by Separation and is unbounded (indeed has size (delta) in the extension). It therefore has order type (delta) in (V). All the corresponding (T_i) are disjoint stationary subsets of the ground (S).
4. But (E^delta_omega) is thin: when (alpha) has cofinality (omega), an increasing cofinal (omega)-sequence of successors in (alpha) has closed unbounded range avoiding (E^delta_omega). Goldberg 4.11 says that for sufficiently high regular (delta), a thin stationary set is a disjoint union of at most (lambda) ordinary-club atoms, modulo nonstationarity, where (lambda) is rank Berkeley. For such high (delta), the completeness used in the proof of 4.11 ensures that each stationary subset of (S) meets one of these atoms stationarily. Two disjoint stationary subsets cannot meet the same atom stationarily. Assigning to each piece the least suitable atom index produces an injection (delta	olambda), contradiction.

Thus the formal specialization `question52_of_rankBerkeley_and_svc` cannot be treated as a positive consistent-extra-hypothesis branch. Only the local criterion is relevant for the unrestricted problem.

### Relation to the 2026 dichotomy

Theorem 3.5 of Duncan–Goldberg–Karagila is already enough to exclude SVC in (L(P(mathrm{Ord}))) in this setting: the proof obtains high regular cardinals with a maximal stationary partition of the countable-cofinality stratum, and the inner model and universe have the same sets of ordinals (and hence those stationarity computations). Their Theorem 3.3 uses an actual supercompact cardinal, rather than just Goldberg's almost-supercompact rank-reflection witnesses. Neither that dichotomy nor global SVC is a valid derivation of the specific local product presentation.
