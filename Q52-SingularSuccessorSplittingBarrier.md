# Q5.2 — the singular-successor choice and splitting barrier

This note records exact consequences of the current Lean code on the case
`mu = eta^+`, where eta is a high singular almost-supercompact limit
cardinal and mu is regular. It does **not** settle Q5.2.

## Verified obstruction to simultaneous rows

Let lambda be rank Berkeley, and let mu be a regular cardinal with the
actual fully mu-complete [mu]^omega sample filter F. Suppose eta is a
cardinal with lambda <= eta < mu.

The strict validated modules are:

- `Q52SmallColorRange.lean`, commits c34a7ca and 15dd3c2:
  for every internal coloring f:[mu]^omega -> eta, some actual omega-club C
  supports a range contained in an actual set T with |T| < lambda.
- `Q52SuccessorChoiceObstruction.lean`, commits 24dc475 and 5b25176:
  there is no actual uniform table of injections e_beta: beta -> eta
  (beta < mu), **even restricted to an arbitrary unbounded actual
  D subset mu**. The statements are
  `no_uniform_initial_segment_injections_of_sample_complete` and
  `no_unbounded_initial_segment_injections_of_sample_complete`.

The proof of the first statement colors a sample by e_beta(alpha), where
alpha and beta are its first two points. The genuine internal omega-club
enumeration has order type mu. Take the point beta at position eta in a
purported small-range club. Every earlier point alpha can be the first
point of a sample having beta as its second point: take an actual
countably infinite sample in the tail above beta and adjoin the two
specified points by internal Separation and union. Hence the actual
range contains an injective eta-sequence, contrary to |T| < lambda.

For an unbounded partial table on D, the least beta in D above any
alpha < mu exists and is definable. Its already selected graph may be
restricted to alpha, and Replacement produces the whole table. There is
no new selection. At eta^+ each individual row exists; what fails is
their simultaneous choice on even a cofinal domain. These are failures
of precise local choice, not a contradiction in ZF and not a Q5.2
countermodel.

In particular, a Los-property argument that supplies a partial choice
from these nonempty row families on a uniform-ultrafilter-large
(cofinal) set cannot be used at this successor without contradicting
the verified sample theorem.

## Ordinary stationary splitting: the precise gap

The ordinary club filter being mu-complete means that an actual ordinal
family of fewer than mu many filter members has intersection in the
filter. It does not supply a simultaneous choice of club witnesses
for a mu-long family, or its diagonal intersection. For a regressive
map f:S -> mu with all fibers nonstationary, small-range elimination
only applies to index families of length below mu. Nor does it provide
a canonical family of injections beta -> eta at eta^+, as the above
theorem explicitly disallows this.

Karagila, *Fodor's lemma can fail everywhere*
([arXiv:1610.03985](https://arxiv.org/pdf/1610.03985)), Theorem 3.3:
bounded-range pressing down is equivalent to the respective degree of
completeness; full pressing down is equivalent to normality. The final
consistency result (2) allows every successor cardinal to be regular,
with fully complete but not normal club filters on all regular
uncountable cardinals. This comparison does not assert that the filters
are atomic or that rank Berkeley survives.

Duncan–Goldberg–Karagila, *Large cardinals, small violations of choice*
([arXiv:2611.05140](https://arxiv.org/pdf/2611.05140)), Corollary 3.21,
uses full normality together with LP(κ) to select the club witnesses
on cofinal subsets when proving the ordinary Solovay partition theorem.
Its assumptions have not been obtained here. The unbounded partial
injection obstruction above rules out applying that general partial
choice to all families at our successor; it does not refute a more
special club-specific uniformization theorem, if one is found.

Ben-Neria–Hayut, *On omega-strongly measurable cardinals* (2023),
[Section 7](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-omega-strongly-measurable-cardinals/BC1234011DD1CD1BBFE8B9CA4F3A32E4),
Question 7.6 concerns the consistency of HOD omega-strong measurability
of the successor of a singular cardinal whose cofinality is an
uncountable limit cardinal; their preceding construction explicitly
does not address uncountable-cofinality singular predecessors. This is
a weaker *relative HOD* question in their forcing context, and is not
a proof of a corresponding ZF ambient-club theorem. It must not be
cited as a countermodel to Q5.2.

Goldberg–Sargsyan, *Measures in Nairian models, I*
([arXiv:2610.19088](https://arxiv.org/pdf/2610.19088)), Thm 3.27,
gives measurable successors of singulars under the stated determinacy
and HOD-capturing hypotheses. The measures W_delta in Definition 3.16
are unique weakly normal measures on the countable-cofinality stratum,
not a statement about all stationary subsets of the ambient model.
The construction is not a rank-Berkeley model or a Q5.2 solution.

## Fixed-color omission and HOD: a collateral consequence

The verified `quotient_hartogs_below_rankBerkeley` gives actual
Hartogs(Q) < lambda for every regular delta > omega. All non-null fibers
of any coloring into lambda inject into Q. Thus if delta >= lambda,
not all lambda colors can survive; a null fiber is avoided by the
samples of some actual omega-club. This uses neither full completeness
nor atomicity. The bound lambda is fixed across delta.

As observed by Duncan–Goldberg–Karagila at the close of their paper
(p.17), this uniform omission property makes sufficiently large
regulars omega-strongly measurable in HOD. Precisely, take a regular
delta above lambda and (2^lambda)^HOD, so the latter cardinal bound
in the definition is satisfied. A HOD partition of the V countable-
cofinality stationary stratum into lambda stationary pieces would
give an all-color map by the supremum of a countable sample
(cf. their Proposition 3.4). The same argument works without imposing
ambient AC. Since rank Berkeley already gives arbitrarily high regular
cardinals, the HOD Hypothesis fails as a paper-level consequence.
This corollary about HOD has not itself been translated into the Lean
internal-HOD formalism.

## Low-source ASC capture does not solve the gap

A limit ASC eta can reflect each given sample x, together with mu, as
one ordered-pair parameter, fixing omega; the image of the actual
countably infinite enumeration then ensures that each entry of x is
in the pointwise image. However, whenever there is a smaller ASC k
below eta and above the specified fixed ordinal parameter, the same
argument captures *every individual sample* (and indeed every target
parameter) by a map from a rank below k. A coloring by least source
rank can therefore already be bounded globally. Different samples
use different elementary maps. A bound on source ranks, even with
small-range thinning, is not an actual single pointwise image
containing a cofinal subset of mu. The latter would require an
additional genuine uniformization or simultaneous embedding argument.

The remaining ordinary route must provide a choice-free stationary
splitting or full normality theorem under the precise available
saturation/ASC hypotheses, or else bypass splitting entirely to prove
a high weak Mahlo. No such theorem was found in these sources.
