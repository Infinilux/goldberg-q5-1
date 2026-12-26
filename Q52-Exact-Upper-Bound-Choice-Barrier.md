# Q5.2: exact upper bounds do not provide uniform cofinal ladders in ZF

**Status:** paper-level obstruction, not a countermodel to rank-Berkeley and not a proof of Q5.2.

## The precise use of choice

Ahmed, *Reflecting on inaccessible Jónsson cardinals*, [arXiv:1901.02417v4](https://arxiv.org/pdf/1901.02417), Theorem 4.3 and Lemma 5.1, use an exact upper bound of the sequence of constant functions to obtain large **pointwise** cofinalities. The cited PCF theorem is Ahmed, *An Extension of Shelah's Trichotomy Theorem*, [arXiv:1706.09018v5](https://arxiv.org/pdf/1706.09018), Theorem 2.1.

The relevant missing choice is visible in Lemma 2.3 of the latter: given a positive set of indices where the pointwise values of an exact upper bound have small cofinality, it chooses a cofinal set of the appropriate small size at every such index. This is a single simultaneous family, not a collection of individual existential witnesses. Later rounding maps use that family.

For a maximal ultrafilter whose ordinal reduced powers are fully well-founded, order-type collapse already supplies a least upper-bound class of any nonempty bounded family of reduced ranks. An actual representative of that class is an exact upper bound in the linear reduced order (for a strictly increasing cofinal family below it). This does **not** imply the pointwise cofinality conclusion.

## Counterexample to the generic choice-free inference

Assume ZF + DC + AD. Let `μ = ω₂` and let `U` be the Martin–Paris normal measure obtained from the ordinary club filter restricted to `E^μ_ω = {a<μ : cf(a)=ω}`. For the hypotheses on this measure see:

- P. Lücke and S. Müller, *Σ₁-definability at higher cardinals: Thin sets, almost disjoint families and long well-orders*, [Corollary 8.2](https://doi.org/10.1017/fms.2023.102), for nonprincipality and full `μ`-completeness of that restriction under ZF + DC + AD.
- G. Goldberg, *AD and UA*, [slides 17/28 (PDF pp. 73–75)](https://www.mv.helsinki.fi/home/jvaanane/arctic/2025/Slides/Goldberg_UAandAD.pdf#page=73), stating normality of the `ω`-club and `ω₁`-club measures on `ω₂` under AD (Martin–Paris, Kunen).

In particular `μ` is regular, `E^μ_ω ∈ U`, and `U` contains all end segments and ordinary clubs. Let `I` be the dual ideal. It is weakly `ω₁`-saturated because two disjoint sets cannot both be U-large, and `ω₁`-indecomposable because U is μ-complete. These are stronger than the relevant ideal assumptions at `θ=ω₁<μ`.

DC and countable completeness ensure full ordinal reduced-power well-foundedness. Indeed, if an actual family of ordinal-valued functions has no minimal element modulo U, DC gives a descending sequence of actual function representatives. Intersecting the comparison sets using countable completeness produces a descending sequence of ordinals at a single real index, which is impossible. This uses no full Łoś theorem.

The following objects are all actual sets obtained by Replacement in this universe:

- `c_i : μ → μ`, the constant map with value `i`, for each `i<μ`.
- The whole function table `⟨c_i : i<μ⟩`.
- `e : μ → μ`, the identity map.

For all `i<μ`, we have `c_i <_U e` because U contains the end segment above `i`. Conversely, any `g <_U e` is regressive on a U-large set, so normality gives `g =_U c_j` for some `j<μ`. Thus `e` is an exact upper bound for the constant sequence, which is strictly increasing modulo U.

Furthermore, if `g <_U c_i` for `i<μ`, μ-completeness applied to the actual family of fiber complements forces `g =_U c_j` for some `j<i`. Therefore, in the actual ordinal collapse of the reduced power, the classes of the constants have ranks exactly `i<μ` and the identity class has rank `μ`. Every actual ordinal-indexed family of ranks **strictly below the identity class** (including every family of length less than μ) has an immediate simultaneous actual representative table: use the constant map indexed by each rank. This does NOT assert the existence of simultaneous representatives for arbitrary ranks above the identity class.

But

```
{a < μ : cf(e(a)) = ω} = E^μ_ω ∈ U,
```

so the assertion that this exact upper bound has pointwise cofinality at least `ω₁` U-almost everywhere is false.

Thus full ordinal reduced-power well-foundedness, full μ-completeness, weak saturation, indecomposability, and even actual simultaneous rank representatives throughout the relevant initial segment do not, in ZF + DC, restore the generic cofinality part of the PCF assertion.

## Consequence for the current repository

This is not a rank-Berkeley counterexample. AD is used solely to exhibit the failure of an inference from the stated order/filter properties alone; the full ASC/RB hypotheses are not claimed to hold in this example. In particular, the theorem `small_rank_family_actual_representative_table` in `Goldberg/Q52RankRepresentatives.lean` covers arbitrary short families under additional ASC-successor hypotheses, whereas the counterexample only needs and verifies constant representatives below the identity class.

If a normal E_omega atom exists on one of our high successors, the same elementary constant-chain argument applies internally; excluding that branch requires precisely an additional RB-specific principle. The existence of exact rank bounds, or even a class whose ordinal cofinality is at least μ, is not a substitute for a genuine local cofinal ladder table.

Accordingly, `minimal_Eomega_club_rounding_supremum` in `Goldberg/Q52MinimalEomega.lean` retains its explicit non-small-cofinality conclusion about the **ordinal rank** only. It deliberately does not infer large cofinalities of a rank representative's pointwise values. A new RB-specific uniformization, or another route avoiding that selection, is needed.
