# Fixed short ladders and the high singular-successor case

## Verified new obstruction

`Goldberg/Q52BoundedLadder.lean` contains four orbit/coverage lemmas and
`no_canonical_bounded_ladders`. All five pass Lean 4.36, with warnings as
errors and the standard three Lean axioms only.

Suppose a rank self-map **j** of a genuine limit rank fixes a regular
cardinal μ > ω, an ω-club C ⊆ μ, and the actual ladder table L.
Its critical ordinal κ lies below μ. The table need only have a row on
every b ∈ C of cofinality ω, and each such row needs to be a cofinal
subset of b admitting a surjection from some ordinal below κ.

1. The ω-club C, fixed as a set, cannot be pointwise fixed. Otherwise a
   bijection C → μ and pointwise coverage of its source would make
   j″μ = μ; the critical ordinal is missing from j″μ.
2. For a moved a ∈ C, the genuine model-internal ω-iteration
   a, j(a), j²(a), ... has supremum b < μ. Its entries are strictly
   increasing and lie in C. Hence b ∈ C, cf(b) = ω, j(b) = b. There is
   no fixed ordinal in [a,b): by induction every fixed ordinal > a
   bounds the entire orbit. This proof uses neither dependent choice
   nor external Lean natural-number sequences.
3. Since j fixes L and b, it fixes the unique row L(b). Since the row
   is a surjective image of an ordinal below κ, it is covered by the
   image of its members. A fixed subset of an ordinal with such
   coverage is pointwise fixed (least moved member and a preimage).
   It cannot be cofinal in b, by step 2.

The theorem `no_fixed_bounded_ladders` explicitly assumes the three
fixations j(μ)=μ, j(C)=C, j(L)=L. They are **not** automatic for
arbitrary sets of ordinals from ordinary rank Berkeley.

For the canonical case, `no_canonical_bounded_ladders` discharges the
fixations: if one parameter-free formula uniquely defines the triple
(μ,C,L) in the universe, the finite reflection lemma gives a limit rank
containing the triple and reflecting this one formula. Ordinary rank
Berkeley produces a map at that rank with κ greater than the supplied
uniform row bound τ < λ. The reflected uniqueness of the triple fixes
all three, so the preceding theorem applies.

### OD extension (paper-level reduction to the checked theorem)

The same obstruction applies to the existence of an ordinal-definable
triple with rows enumerated by ordinals ≤ τ < λ, provided μ ≥ λ.
For a fixed standard defining formula φ with a finite list of ordinal
parameters, suppose some parameter tuple uniquely defines such a triple.
Form the first-order predicate on the enlarged finite ordinal tuple
(λ,τ,p₀,...,p_{n−1}) asserting ordinary rank Berkeley at λ, τ<λ, and
that there exists exactly one triple satisfying φ at those parameters,
with the regularity, club, and bounded row properties above. These are
ordinary set-theoretic predicates. If there is a qualifying tuple, the
lexicographically least qualifying tuple exists in ZF, by successively
minimizing the next ordinal while requiring existence of a completion.
For each coordinate an already supplied completion gives an ordinal
bound in which Separation can find a least possible coordinate.
Thus no class well-ordering of arbitrary sets or proper-class choice is
being used. Adding this first-order lex-min qualification and the
original unique definition yields a **parameter-free unique** triple.
The supplied uniform bound at that tuple and the checked canonical
theorem now contradict existence. This formula-schema reduction is a
paper argument, not a separately formalized Lean theorem about all OD
definitions.

A general actual ladder table may be non-OD. Taking a least *ordinal*
parameter tuple or a least Scott rank does not select such a table.
Moreover a filter-large class of good rows may contain an ω-club
without supplying an OD ω-club inside it. The above proof therefore
does not rule out all actual ladder tables or all square sequences.

## Relation to the current singular predecessor obstruction

At the high μ=η⁺, where cf(η)≥λ, the already checked
`small_color_range_of_complete_sample_filter` gives a fixed set
T of fewer than λ colors on an actual ω-club, for any actual
coloring of the entire countable-sample carrier into ν<μ.

If an actual cofinal ladder system L on a suitable ω-club of Eω
were given with every row of order type below ν<μ, then define a
color of a cofinal countable sample x (sup x=b, in that domain)
by the first row-index i for which L(b)(i) > min(x). Use a default
color outside eligible samples. The short color bound yields a
set T⊆ν of fewer than λ indices such that for every cofinality-ω
accumulation point b of the resulting ω-club in the domain, the
indices in T pick a cofinal subrow: every target below b is exceeded
by the minimum of some countable cofinal sample entirely inside the
club, whose chosen ladder value is still higher. This gives actual
short rows by Separation/Replacement once the original table and
the resulting common club are given.

This is a paper-level bounded-width compression, not an actual
construction of the initial ladder system. Nor does the fact that
the canonical positive color set T is definable from the original
coloring make its good-row ω-club witness OD. The current missing
steps remain a true ladder/covering matrix or other unavoidable
ordinal coloring from the high predecessor structure, and the
needed fixation if using the orbit obstruction.

## Literature check: not a choiceless countermodel

- W. Chan, [Coding and anticoding of a cardinal by bounded subsets of
  the cardinal](https://williamchan-math.github.io/papers/coding_anticoding_bounded_subset_cardinal.pdf),
  Prop. 4.5 (2026). Continuity bits in order type ω·ω code every real
  on any ω-club. The actual full-sample generalization has already
  been checked in `Q52OmegaClubCoding.lean`. Thus if ℝ surjects
  onto λ<μ, the fixed <λ color bound fails even if μ is a perfectly
  good strong/weak partition cardinal. Ordinary AD partition results
  below Θ are not countermodels to the required property.
- O. Ben-Neria and S. Garti, [Jónsson and Magidor
  filters](https://arxiv.org/abs/2503.13744), §3 (2025). The forcing
  theorem produces a singular cardinal and concerns order type
  exactly ω. Their own conclusion records the gap for arbitrary
  countable order types. The conditional construction above Θ
  still assumes a strong partition cardinal above Θ; Chan notes
  that the consistency of this assumption is not established.
- P. Larson and S. Shelah, [Splitting stationary sets from weak forms of
  Choice](https://paulblarson.github.io/LrSh925.pdf), Theorem 3.1
  (2008): stationary splitting from bounded ladders uses both DC and
  an actual choice principle to select families of club witnesses.
  Theorem 5.1 without these choice assumptions has a second
  regressive-function alternative and does not supply unconditional
  splitting. The checked orbit obstruction avoids those choice
  principles but keeps the actual parameter fixation.
- A. Rinot, [May the successor of a singular cardinal be
  Jónsson?](https://arxiv.org/abs/2312.08253), §5. ZFC club-guessing
  and strong-coloring arguments use actual C-sequences, stationary
  partitions and/or further cardinal arithmetic. They do not
  produce those objects in ZF from a bare singular predecessor.
- Apter–Dimitriou–Koepke, [The first measurable cardinal can be the first
  uncountable regular cardinal at any successor
  height](https://www.math.uni-bonn.de/people/koepke/Preprints/The_first_measurable_cardinal_can_be...pdf),
  Theorem 1.1 and Lemma 2.7: the cofinalities below the first regular
  cardinal are made countable. This does not exhibit the surviving
  high predecessor with cofinality ≥ λ>ω, nor the required uniform
  bound on all countable-sample colorings.

None of these source checks determines the consistency of the
exact high singular-successor configuration. No claim of a model of
rank Berkeley refuting Q5.2 (or even of all the weakened attributes)
is made.
