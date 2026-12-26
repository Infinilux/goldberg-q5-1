# Rank-Berkeley rank cuts: a valid case, not a counterexample

**Status:** paper-level argument, not a new Lean theorem. This explains why a natural rank-truncation proposal does not settle Question 5.2.

## Proposition

Work in ZF. Suppose `θ` is the least rank Berkeley cardinal strictly above an ordinal `ν`. Then `Vθ ⊨ ZF`. If `ν` is itself rank Berkeley, `Vθ` also satisfies that `ν` is rank Berkeley. Nevertheless, in the latter case `Vθ` contains weakly Mahlo cardinals above `ν`; it is not a countermodel to the proposed implication.

### Exact critical sequence

This is a relative version of the least-failure argument in Goldberg, [*Measurable cardinals and choiceless axioms*](https://par.nsf.gov/servlets/purl/10472499), Proposition 2.1 (see also [*Choiceless cardinals and the continuum problem*](https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf), §6). In the present case we need actual set embeddings, not a class Reinhardt embedding.

For any `b<θ`, use the finite-formula reflection theorem to take a limit ordinal `α>θ` whose rank segment correctly recognizes the formula defining rank Berkeley, and the formulas defining the obstruction to rank Berkeley and its lexicographically least ordinal pair. Include the formulas defining the rank hierarchy, critical point, and elementary map (elementarity of set structures uses their definable satisfaction relation). This is an instance of ordinary finite-formula reflection, not an assumption of global elementarity.

Choose an actual elementary `j:Vα→Vα` with `max(b,ν)<κ=crit(j)<θ`. As `ν` is fixed, so is `θ`, since the latter is the least rank Berkeley cardinal above `ν` in this reflecting rank segment.

Set `κ_n=j^n(κ)` and `λ*=sup_n κ_n`. The sequence is an actual set obtained by recursion on the ground-model `ω`; all its values are below `θ` and its rank is at most `θ+O(1)<α`. Consequently it belongs to the domain of `j`. The image of the sequence is the shifted sequence (because every natural number is fixed), so the supremum formula gives `j(λ*)=λ*`. If `κ≤ξ<λ*` and `j(ξ)=ξ`, strict preservation of ordinal order and induction would give `κ_n≤ξ` for every `n`, a contradiction. Thus `λ*` is exactly the first fixed point at or above `κ`. It is a cardinal: `κ` is a cardinal by the ordinary critical-point argument, its iterates are cardinals by elementarity and rank absoluteness of cardinality, and their increasing supremum is an initial ordinal.

Suppose `λ*<θ`. The definition of `θ` and `ν<κ≤λ*` then show that `λ*` is not rank Berkeley. In `Vα` take the lexicographically least obstruction pair `(a,β)` with `a<λ*≤β` such that there is no elementary self-embedding of `Vβ` with critical point in `(a,λ*)`. Reflection guarantees that this pair exists in the segment and the obstruction is the true first-order one. Both ordinal coordinates are fixed by `j`, since the pair is uniquely defined from the fixed parameter `λ*`. Hence `a<κ` by the first-fixed-point property. Because `β<α` is fixed, the actual restriction `j|Vβ` maps `Vβ` into itself elementarily, as seen by relativizing each formula to the fixed set `Vβ`. Its graph is a set of rank at most `β+O(1)<α`, so the graph belongs to `Vα`. Its critical point is `κ∈(a,λ*)`. Reflected correctness of the elementary-map predicate now gives the prohibited witness. This contradiction proves `λ*=θ`.

In particular, for every bound below `θ` there is an actual elementary `i:Vθ→Vθ` with critical point above that bound and whose first fixed ordinal at or above its critical point is `θ` (the last statement uses the high-rank extension of `i` just constructed). There are no fixed ordinals in the half-open interval from that critical point to `θ`. No iteration or choice of a class of embeddings has been used.

### ZF in the rank cut

The cardinal `θ` is a limit ordinal by the critical-sequence argument. Extensionality, pairing, union, power set, infinity, foundation, and separation hold in its rank cut. For any instance of Collection over `Vθ`, suppose `a,p∈Vθ` and for every `x∈a` a witness to `φ(x,y,p)` exists in `Vθ`. Choose the preceding embedding `i` with critical point `κ` above the ranks of `a,p`. Every member of `a` and every parameter in `p` is fixed. For each such `x`, the least rank `r<θ` of a witness is uniquely definable over `Vθ` from the fixed parameters, and is therefore fixed by `i`. Since there is no fixed ordinal in `[κ,θ)`, we obtain `r<κ`. The one set `Vκ∈Vθ` collects witnesses for all `x∈a`. This proves every Collection instance without internal choice; Replacement follows.

If `ν` is a lower rank Berkeley cardinal, for any `a<ν≤β<θ` the ambient witness self-embedding of `Vβ` has graph rank `β+O(1)<θ`. All the set-structure satisfaction computations are absolute to the full limit rank cut, so these graphs witness rank-Berkeley `ν` internally.

### Why this does not resolve the open case

The repository theorem `weaklyMahlo_cofinal_below_rankBerkeley` in `Goldberg/Q52Alternative.lean` already gives weak Mahlos cofinally below `θ`. Every such ordinal less than `θ` retains its regularity and weak Mahloness in this actual full limit rank cut (all the relevant maps and clubs have rank below `θ`; see the checked `weaklyMahlo_limitRank_iff` there). Thus the lower parameter `ν` already has the desired higher weak Mahlo in the cut.

In particular, we have not produced an actual rank cut above the **last** rank Berkeley parameter that satisfies ZF and preserves it but removes all higher weak Mahlos. The argument also does not produce any internal rank Berkeley cardinal in the cut at the least rank Berkeley itself. Claiming that latter assertion without further work would hide a consistency-strength issue. These distinctions are important: a rank cut satisfying ZF alone does not suffice for the countermodel strategy.
