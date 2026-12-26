# Q5.2: set-length iteration and small-base inner-model audit

**Status:** paper-level failure/remaining hypothesis analysis, not a negative answer. This follows the checked small-target preservation analysis in Q52-PrikryAudit.md and the variable cofinality assignment in Q52-VariableCofinality.md. No proper-class forcing or additional model-existence assertion is used.

## 1. Iteration does remove one ground-master obstacle, but not the fixed-coordinate collapse obstruction

Let a ground rank self-embedding j move a target regular δ_i to δ_j(i), and suppose the proposed new cofinality β_i is a ground regular with j(β_i)=β_j(i)>β_i. The canonical regular-gap assignment discussed previously has this behavior at a moved index. An increasing set-length iteration, unlike a simultaneous ground product, gives access at stage j(i) to the earlier generic g_i. For bounded-domain function collapse at the stage, the partial function

    j(k) ↦ j(g_i(k))    (k<β_i)

is a set in that intermediate model, with bounded domain j″β_i in β_j(i), because β_j(i) is ground regular. This really could be a legal master condition for the *moved* coordinate; the new function is no longer being asserted to belong to the original ground.

But the plain collapse proposal cannot preserve an embedding at a **fixed** target with β_i and δ_i fixed. In the bounded-domain partial-function forcing from β_i to δ_i, j″β_i is a ground unbounded subset of β_i. For any fixed ordinal ξ<δ_i outside j″δ_i, the requirement that some coordinate in j″β_i take value ξ is dense: any existing condition has bounded domain, leaving an available coordinate in that set. Yet the lift requires g′(j(k))=j(g_i(k)) at every k<β_i, so all values of g′ on that unbounded subset lie in j″δ_i and omit ξ (for instance the moved critical point). Genericity and the lift contradict one another. The same argument applies in an intermediate model where the fixed-coordinate forcing is interpreted; the ordinal image subset is still present and unbounded. Every j fixes the indices below its critical point, so this is not an exceptional case one can omit.

## 2. Long tree forcing retains a different master-tail obstruction

For a proposed long Prikry/tree variant, if the fixed coordinate has β_i below the critical point, its indices are pointwise fixed. The ordinary fixed-point club plus a cofinality-ω filter can then aim to make all but a bounded initial stem fixed, as in the finite/ω case.

At a moved coordinate, an inductive lift through earlier stages can provide the images of all bounded original stems. Their coherent union has length sup j″β_i<β_j(i), so filling missing image-index positions within bounded prefixes is not in itself the obstruction.

However, a source future filter condition imposes more than its stem. Every source filter-large A is eventually imposed along the generic branch, and j″G_i contains a corresponding future requirement j(A). Thus after the entire master stem the putative target future tree must honor all of those j(A) requirements simultaneously, not merely eventually meet each of them. There is no demonstrated positive intersection of all the necessary image-tail constraints in the target filter. A sole cofinality-ω trace exacerbates this: the canonical closure point sup j″δ_i need not have cofinality ω in the relevant intermediate model, and membership of that point would by itself not provide a positive/unbounded future tail anyway.

Rank-image filter completeness could provide the intersection under an additional real low-rank bound on the entire image family (for example an appropriate genuine ASC threshold between the source ranks and the target). Arbitrary successive weak Mahlos need not have such a threshold. No preservation theorem for arbitrary set-length weak-Mahlo singularization follows. In particular, cardinal preservation of λ and a lift on every actual extension rank have not been established for this iteration.

## 3. A small-base cut is not a rank-Berkeley model without witness membership

Let δ be a ground weak Mahlo strictly above a rank Berkeley λ. The even-to-odd sparsity bound discussed in Q52-RegularASC-Barrier.md gives δ>θ(Vλ). Hence Vλ has no surjection onto δ; because δ is regular, an actual Vλ→δ map has bounded range. The same follows for Vλ×β when β<δ by bounding its individual rank-domain slices and collecting the least bounds in an actual β-length ordinal function.

This suggests a different cut: a *constructible hierarchy over a small base* Vλ, built through δ, rather than the whole rank Vδ. If its stages are uniformly coded by Vλ times an ordinal below δ, the least-stage Collection argument can bound all internal witnesses below δ. This does not require the false claim that all of Vδ has the smallness property.

But a model so constructed must also see λ rank Berkeley. A restriction of a ground rank embedding to the constructible structure is not necessarily an element of that structure. Adding the entire collection of restricted embedding graphs as a base parameter requires a size/rank bound not presently established, and merely recording the possible image of each argument in an ordinal predicate does not record a coherent graph. Even starting with one rank self-map and its countable application iterates, a base consisting of the low action graphs plus the ordinal-action predicates naturally maps a tail-generated hierarchy to a later tail hierarchy. This is not an elementary self-map of one known model, and taking the intersection of tails does not make the required graphs members of that intersection.

For the literal rank Vδ, weak Mahloness alone does not imply the Replacement bound. If there were a regular rank-closed height θ>λ such that Vθ satisfies all of ZF, then the small bounded rank-embedding witnesses below it would give a set model of T=ZF+"there is a rank Berkeley cardinal." A proof in T of such a height already yields Con(T), and cannot simply be used to infer a relative counterexample from T alone. See Q52-RegularASC-Barrier.md for the detailed rank-closure and absoluteness argument.

**Conclusion:** this set-iteration idea does not overcome the fixed-coordinate or tail-master problems, and the small-base cut remains missing actual inner witness closure. The previously checked result with fewer than λ many targets is the established relative statement; no countermodel from the bare hypothesis has been constructed.
