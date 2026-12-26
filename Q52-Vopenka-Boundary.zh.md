# Q5.2：Vopěnka 文献路线的真实强度界线

这是纸面文献核查和一个明确的条件推论，不是 Q5.2 的完整证明。原假设仍仅为 ZF 加秩 Berkeley λ。全文的 weak Mahlo 指真实正规数 κ，且 Reg∩κ 在 κ 的普通 club 意义下驻集。

## 近期文献能提供什么

Mohammd, Marwan Salam, [Contributions to the Theory of Large Cardinals Beyond Choice](https://hdl.handle.net/2445/227606)（2025 年博士论文），第一章的原文：[§1.5](https://diposit.ub.edu/server/api/core/bitstreams/22b0024a-9b18-4d69-8fda-edca4e80ff5c/content#page=19)、[§1.6](https://diposit.ub.edu/server/api/core/bitstreams/22b0024a-9b18-4d69-8fda-edca4e80ff5c/content#page=24)。

- Proposition 1.5.6：秩 Berkeley λ 足以推出 VP_λ(OR)。这里签名必须属于 Vλ，类定义允许序数参数。Goldberg [Measurable cardinals and choiceless axioms](https://math.berkeley.edu/~goldberg/Papers/MeasurableCardinalsAndChoicelessAxioms.pdf#page=5), Corollary 2.3 的 finite-type lightface VP 属于这一较弱结论。有限签名不能在 ZF 下无代价替换成任意签名；Mohammd Corollaries 1.5.10–1.5.11 的那种升级明确使用 ZFC。
- Mohammd Theorem 1.6.10 所用 VP(Π_{n+1}) 则是允许任意集合签名和任意集合参数的强版本。它的证明用至少 α-n-choiceless extendible 的 γ，并通过 Proposition 1.6.5 产生实际 Vµ→Vν、crit(j)>α、j(γ)>µ 的图，最后一个固定点段共尾于 γ。Goldberg 2.4 的 (α,∞)-extendible 只要求 j(α)=α，而非 crit(j)>α；后者不能用前者偷换。
- 1.6.10 的类 Mahlo 反面条件也不同：要求一个相应复杂度的可定义 club 类避开**所有 inaccessible**。没有高 weak Mahlo 并不直接排除高的非 Mahlo inaccessible，更不能直接构造这样的类 club。论文中的 inaccessible 还采用无低秩共尾函数的 ZF 定义，不能把任何正规极限未经核验当成它。

## 足以解决 Q5.2 的单个 VP 实例

设 κ 为实际非平凡初等秩段图 j:Vµ→Vν 的临界点，源、靶至少包含各自相关序数的全部低秩集合和有界共尾函数；例如 µ=α+1、ν=α′+1 的源靶中，κ≤α 且 j(κ)≤α′。则 κ 是真实 weak Mahlo。

证明：κ 是极限序数。如果 f:c→κ（c<κ）真实共尾，f 是 Vκ 的子集（以有限有序配对编码，每个点的秩严格低于 κ），所以 f∈Vµ。所有 c 内的指标及 f 的值都被 j 固定，故 j(f) 仍是同一共尾函数，却按初等性应共尾于严格更大的 j(κ)，矛盾。因此 κ 真实正规。任给真实 ordinary club C⊆κ。C∈Vµ，C 的全部点固定，故 C⊆j(C)，闭性推出 κ∈j(C)。源靶都真实计算涉及的正规性，故 κ∈j(Reg∩κ)。由初等性 C∩Reg∩κ 非空。整个证明只选定一个 C 和一个实际函数/图，不使用选择公理。仓库已有 `weaklyMahlo_of_regular_closure_jump`，允许不同源靶秩，故这里不是需要重复编写的又一个证明。

特别地，只要求 Mohammd Proposition 1.5.13 所用的这一类的 VP：
[
\mathcal C_λ=\{(V_{α+1}, (c_ξ=ξ)_{ξ\leq λ}):α>λ\}.
]
这是有 λ+1 个常量的一类结构，由序数 λ 定义（文献指出它属于 Π₁(OR)）。若存在不同成员间的初等图，则最大的序数 α 必被送到不同的 α′，而 ≤λ 的所有序数都被固定。故临界点 κ>λ，上一证明直接推出 Q5.2。不需要另先应用 1.6.10 产生更高秩 Berkeley。

反过来，假如 Q5.2 对 λ 失败，C_λ 就是这个受限 VP 的明确反例，故 ¬VP(Π₁(OR))，也有 ¬VP(Π₂(OR))。结合 1.5.6 和 Corollary 1.5.8，
[
\sup\{θ: VP_θ(Π_2(OR))\}=\sup\{δ:δ\text{ is rank Berkeley}\}=λ,
]
最后一等号用现有结论“若有更高秩 Berkeley，则原 λ 的 5.2 成立”。这精确描述了反例的逻辑边界，却不构成矛盾；该界线正好兼容最后秩 Berkeley 的分支。

## 为什么不能简单把常量都压成有限关系

另一个直接检验：设一个有限签名结构 A 和嵌入名字函数 f:λ↪A 的底集均由序数参数定义。取一个足够高且固定这些序数参数的秩 Berkeley 自图 j，令 crit(j)=κ<λ，并固定 λ。于是 j(A)=A、j(f)=f，而 j(f(κ))=f(j(κ))≠f(κ)。所以 j↾A 是真正的非恒等初等自映射，并在名字函数的像上移动一点。

这说明在本假设下，任何这种**统一 OD 有限语言编码**都不能保证其所有初等自映射逐点固定 λ 多个名字。不能沿着把无限常量签名压成一个关系的想法，不加论证地把已有 VP_λ(OR) 应用于 C_λ。若编码使用非 OD 参数，还要另外取得相应参数版 VP，而非现有结论。

## 结论

真正需要的新桥仍是：从裸秩 Berkeley λ 产生上述有大临界点的实际秩嵌入，或一个独立的高 weak Mahlo 论证。把近年 choiceless VP 的定理引进来并不能免去这座桥，因为它的高临界点／无限签名前提已经远强于当前已证部分。本文没有把这些额外前提接入 Lean 作为 axiom，也未声称反假设已被证明一致。
