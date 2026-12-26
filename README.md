# Atomicity on countable subsets under rank Berkeley

[中文证明稿](goldberg-q5-1.md) · [Proof of the internal reduction](Reduction.md) · [Lean statements](Goldberg.lean) · [Axiom audit](Audit.lean)

Gabriel Goldberg asks in [Question 5.1 of *Measurable cardinals and choiceless axioms*](https://arxiv.org/pdf/2106.05916#page=26) whether the existence of a rank Berkeley cardinal implies that some regular $\delta$ has an atomic filter

$$
F_\delta=\left\langle [C]^\omega \mid C\subseteq\delta
\text{ is }\omega\text{-closed and unbounded}\right\rangle
\quad\text{on }[\delta]^\omega.
$$

The [research manuscript](goldberg-q5-1.md) proposes a positive answer for **every sufficiently large regular cardinal**. The argument is open to independent review. No priority claim is made.

**Lean status** — The formal result is conditional. [`Goldberg.Internal.question_of_data`](Goldberg/Reduction.lean) takes a model of ZF, excluded middle and a regular uncountable cardinal equipped with `DataAt`. It produces the space of countably infinite subsets, the family of generators, the least filter containing them, properness and atomicity. **Deriving `DataAt` from a rank Berkeley cardinal is still open in the Lean development.** The natural-language manuscript gives the proposed derivation. The internal common-club theorem and generated-filter properness are now checked, including for arbitrary (possibly nonstandard) ZF models. `question_of_frameData` removes properness from the outstanding assumptions at a regular uncountable cardinal; the frame construction remains conditional. The project makes no claim about the consistency of Reinhardt cardinals.

**Uniform Scott parameters are now proved.** From an ordinary rank Berkeley cardinal, [`quotient_common_theta`](Goldberg/QuotientCommonTheta.lean) chooses one limit ordinal θ above any given bound **before** the regular uncountable δ is chosen. For the actual quotient at each such δ, its exact Scott family lies in Vθ and contains a representative in bijection with the quotient. For every γ<θ and every higher limit rank, there is an upward elementary graph covering every member of that family, and there are parameter-in-range downward witnesses with source height below θ. The latter are not asserted here to have all the closure and common-club properties of a final frame. This result discharges the uniform-parameter stage, not Question 5.1.

## What the proof uses

An atom is a positive set whose adjunction generates an ultrafilter. Atomicity means that every positive set contains an atom. The difficulty in ZF is obtaining a single representative for each quotient class without assuming a well-ordering of all countable subsets.

The argument first obtains a family that meets every class of the quotient. Restricting this family to one common large set makes equivalent representatives literally equal. In the internal proof, a transversal is then reflected to the smaller rank segment. Every pattern realized on the common set has to remain positive. Otherwise a filter member avoiding it reflects down and its image both contains the point and avoids its pattern.

### Formalization map

| File | What is checked |
| --- | --- |
| [Question](Goldberg/Question.lean) | YesMetaZFC's internal equinumerosity, cofinal sequences, regular cardinals, the exact generating family and the least internal filter |
| [Internal](Goldberg/Internal.lean) | Separation gives a transversal and a positive subset whose adjunction is maximal proper |
| [RankMap](Goldberg/RankMap.lean) | Reflection of the transversal, pointwise coverage, and the missing-pattern argument |
| [Bounded](Goldberg/Bounded.lean) and [Reduction](Goldberg/Reduction.lean) | Bounded-formula certificates and the derivation of the transfer rules from `Frame` |
| [ScottFromBerkeley](Goldberg/ScottFromBerkeley.lean) and [CommonScottTheta](Goldberg/CommonScottTheta.lean) | Critical-point regularity, cofinality-calibrated downward embeddings, and a common ordinal for all closed parameters in internal ZF |
| [BerkeleyQuotient](Goldberg/BerkeleyQuotient.lean) and [QuotientCommonTheta](Goldberg/QuotientCommonTheta.lean) | The actual quotient, closure of its Scott representatives, and a threshold independent of the later regular cardinal |
| [InternalClubs](Goldberg/InternalClubs.lean) | The exact intersection of a family indexed by a set whose internal ordinal-valued functions are bounded, actual countably infinite club samples, and properness of the generated filter in the same ZF model |
| [Clubs](Goldberg/Clubs.lean) | Intersection of small families of $\omega$-clubs on an abstract ordinal height with bounded increasing $\omega$-sequences |
| [Basis](Goldberg/Basis.lean), [Reflection](Goldberg/Reflection.lean) and [Partition](Goldberg/Partition.lean) | A separate predicate-level proof of the quotient argument, simultaneous blocks and the order isomorphism with the powerset of the atom classes |
| [YesMeta](Goldberg/YesMeta.lean) | Connection with YesMetaZFC's generated filters and maximal proper filters |

The last three rows use external predicates and ordinary Lean sequences. They do not identify arbitrary external subsets with the sets of an arbitrary ZF model. The [internal proof](Reduction.md) uses actual model sets throughout.

## Reproduce

Install Lean 4.36.0 with Lake and Git. Lake fetches [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5) at the revision recorded in [lake-manifest.json](lake-manifest.json). It is the only external Lean package. The mathematical references are in the manuscript.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh Goldberg
```

Alternatively, run `python check.py --replay` with Python 3.10 or later. Run `lake clean goldberg` first to rebuild the project modules while keeping dependency artifacts. The audit permits only `propext` and `Quot.sound` for the existing endpoints. The six new internal-club endpoints and wrappers additionally permit `Classical.choice`, inherited from the pinned library's metatheoretic proofs, not a model-internal choice assumption. The new Scott/quotient endpoints have their own explicit, per-declaration allowance for that same metatheoretic choice; the exact quotient existence theorem stays on the original two-axiom list. No other extra axioms are admitted. Excluded middle is a visible argument in the core results. Axiom reports do not discharge arguments such as `DataAt`.

## 中文说明

[中文研究稿](goldberg-q5-1.md) 给出对原问题的候选证明，范围为所有充分大的正则基数。Lean 4 使用 [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC) 处理 ZF 模型内部集合、分离公理、滤子生成和极大性。模型内部的主定理以 `DataAt` 为前提，已形式化从这些数据推出原子性的论证。内部 ω-club 公共交集、可数样本和生成滤子适当性已经完成；`question_of_frameData` 不再要求把适当性作为前提。实际商集所需的统一 Scott 秩界和共同阈值 θ 已严格验证；θ 在选择正则 δ 之前确定。由这些数据构造最终 Frame 的工作仍未完成。复核时请同时查看 [Frame 和 DataAt 的字段](Goldberg/Reduction.lean) 及 [构造说明](Reduction.md)。
