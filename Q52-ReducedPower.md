# Q5.2: ordinal reduced powers (auxiliary theorem, not Mahloness)

**Verified source:** `Goldberg/Q52ReducedPower.lean` on `research/q5-2`, through commit `6f231439e77d97ecafaccbb1cb7cf91498f88b3f`.

[Adkisson–Ben Neria, *On the strength of ultrafilters above choiceless large cardinals and their Prikry forcings*, arXiv:2511.07622](https://arxiv.org/abs/2511.07622), §3, Lemma 14, Theorems 2 and 4, now has the following **actual internal-ZF** forms here:

* `rp_ordinal_reduced_power_bound`: given ordinary rank Berkeley λ, well-founded ultrafilter U on an ordinal δ, and infinite cardinal κ>λ, construct an actual ordinal rank chart of the reduced order κ^δ/U and an actual surjection from κ^κ onto its order type. Weak equivalence is equality of the kernels of two maps on one U-large set. The rank chart and the minimum-rank weak class chart are unique. The least-bad-ordinal-tuple reflection fixes all relevant ordinal parameters; the proved Ketonen rank layer fixes U, and `rp_fixed_locus_large` provides the U-large fixed ordinal locus. This fixes every weak class code and bounds their order type below λ. A single total ordinal map decodes one chosen weak-class minimum rank, without choosing a family of representatives. Finally, a single infinite-cardinal product injection absorbs the small ordinal index.
* `rp_sparse_family_long_sequence`: for an **actual** family h:ρ→U, suppose that at each x the subset of indices i satisfying x∈h(i) cannot contain a κ-sized subset. For each ν<ρ the function fν(x)=otp({i<ν:x∈h(i)}) is internally assembled by uniqueness, with values <κ. For ν<μ it is strictly increasing modulo U, using h(ν). This yields an actual order-preserving injection ρ→otp(κ^δ/U).
* `rp_no_long_sparse_family_of_rankBerkeley`: the two preceding results give an actual κ^κ→ρ surjection. Its contrapositive is the desired sparse-family obstruction. For a well-founded ultrafilter this proof does not additionally need κ-completeness.

Lean 4.36 strict kernel checks passed for these declarations; all 19 printed public proof audits report only `propext`, `Classical.choice`, `Quot.sound`. The external Lean choice does not supply choice in the represented ZF model.

## Why this does not yet discharge the bad-cofinality branch

Let U be a proper normal ultrafilter on a high regular δ, with U-large set S of singular a of fixed cofinality γ<δ. A normal U makes every actual f:δ→γ constant modulo U. So does γ⁺-completeness on the weakly normal single-stratum variant. In particular the small-range reduced power at γ already has order type γ irrespective of the missing choice of cofinal witnesses. Its smallness cannot itself furnish that choice.

The sparse-family theorem needs a **single actual graph** h:ρ→U with κ-sparse membership incidence at every point. The assertion ∀a∈S ∃f:γ→a cofinal is not such a graph. Defining h(i) by “some cofinal map visits i at a suitable position” does not control the union of positions realized by different cofinal maps. In particular taking all cofinal maps of γ into a normally lets one realize arbitrarily high values at a single coordinate, even though each individual map has only γ coordinates.

Using the new bound on other local well-founded measures on a restricts wellordered reduced *classes*, not their raw representatives. Equality modulo a filter can identify many different functions obtained by small modifications, so neither the canonical ordinal rank nor the weak-class index selects a cofinal graph. This also blocks a direct attempt to assemble representatives in a commuted Fubini reduced power by counting its ordinal classes.

The useful remaining target is to construct the required pointwise-sparse actual family, or an actual thin local witness pool from genuine internal set data. No such construction follows from the verified reduced-power bound alone, and this file does not claim Q5.2.
