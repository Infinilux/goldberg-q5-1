# 可数子集上的 $\omega$-闭无界滤子的原子性

**研究稿，供独立审阅。** 本文提出对 Gabriel Goldberg 的 [Question 5.1](https://arxiv.org/pdf/2106.05916v3#page=26) 的肯定解答。证明在 ZF 中进行。引用的外部大基数结果为该文 [Theorem 2.20](https://arxiv.org/pdf/2106.05916v3#page=11)，即存在秩伯克利基数时正则基数无界。本文不主张优先权。

## 定理

假设存在秩伯克利基数。则存在序数 $\Delta$，使得对每个大于 $\Delta$ 的正则基数 $\delta$，定义

$$
X_\delta=[\delta]^\omega,\qquad
\mathcal C_\delta=\{C\subseteq\delta:C\text{ 是 }\omega\text{-闭无界集}\},
\qquad
F_\delta=\langle [C]^\omega:C\in\mathcal C_\delta\rangle .
$$

此时 $F_\delta$ 是真滤子，且每个 $F_\delta$-正集都包含一个原子。事实上，存在一个 $D\in\mathcal C_\delta$，使 $[D]^\omega$ 有一个由两两不交的正原子组成的分割，且每个商代数原子恰有一个分块代表。

这里 $[A]^\omega$ 是所有可数无限子集。若约定只取序型为 $\omega$ 的子集，证明也适用。$\omega$-闭指对严格递增的 $\omega$ 序列的低于 $\delta$ 的上确界封闭。一个集合为正，指它与每个滤子成员相交。正集 $B$ 是原子，指把 $B$ 加入滤子所生成的滤子是超滤子。

关键是让一次向下反射同时覆盖商集中的**每个元素**。先证明所有这些商集的等势类型都能用同一个幂集里的元素表示，再对每种类型使用固定一个序数的嵌入。反射时把逐点覆盖写成一个一阶断言。最后用同一个闭无界集把模滤子相等变成逐点相等，从而得到代表系。

## 1. 预备事实

固定一个秩伯克利基数 $\lambda$。按 [Goldberg 第 2.2 节](https://arxiv.org/pdf/2106.05916v3#page=5) 的定义，对任意 $a<\lambda\leq\rho$，存在初等嵌入 $e:V_\rho\to V_\rho$ 满足 $a<\operatorname{crit}(e)<\lambda$。下文的嵌入都是集合，$\pi[A]$ 表示逐点像，$\pi(A)$ 表示集合 $A$ 的像。

**秩段的计算。** 若 $\rho$ 是极限序数，$\beta<\rho$，则 $V_\rho$ 正确计算 $V_\beta$。相应的累积层级初段只需 $\beta$ 以上有限的秩。对高度严格小于 $\rho$ 的两个无限极限秩段，给定函数是否是它们之间的初等嵌入也是绝对的。将有限赋值编为以自然数为自变量的有序对集合。对于无限极限高度 $\beta$，到 $V_\beta$ 的每个有限赋值都属于 $V_\beta$。用自然数编码公式，满足关系可编为公式代码与赋值组成的有序对的集合，秩至多为 $\beta$ 加一个固定有限数。Tarski 递归的各子句在两个宇宙中检验的是同一批公式和赋值，故结果一致。特别地，可以在 $V_{\nu+\omega}$ 内检验涉及 $V_\nu$ 的初等性。

**正则性与小指标交。** 对不可数正则 $\delta$，设每个函数 $I\to\delta$ 的值域都在 $\delta$ 中有界。若 $C_i\in\mathcal C_\delta$ 对每个 $i\in I$ 成立，则 $\bigcap_{i\in I} C_i\in\mathcal C_\delta$，空交取 $\delta$。

事实上，从任意 $\xi_0<\delta$ 出发，递归令

$$
m_i(\xi)=\min\{t\in C_i:t>\xi\},\qquad
\xi_{n+1}=\sup\bigl(\{\xi_n+1\}\cup\{m_i(\xi_n)+1:i\in I\}\bigr).
$$

各步都小于 $\delta$，且 $\xi_*=\sup_{n<\omega}\xi_n<\delta$。对每个 $i$，序列 $m_i(\xi_n)$ 严格递增并以 $\xi_*$ 为上确界，故 $\xi_*\in C_i$。交的闭性逐项成立。这里用的是序数的最小元，无需对任意非空集合族作选择。

特别地，有限交仍为 $\omega$-闭无界集。每个这样的集合都含有一个严格递增的 $\omega$ 序列，故 $F_\delta$ 为真滤子，且

$$
T\in F_\delta\quad\Longleftrightarrow\quad
\exists C\in\mathcal C_\delta\ \bigl([C]^\omega\subseteq T\subseteq X_\delta\bigr).
$$

对 $A,B\subseteq X_\delta$ 记 $A\sim_F B$ 当且仅当存在 $T\in F_\delta$ 使 $A\cap T=B\cap T$。记 $Q_\delta=\mathcal P(X_\delta)/{\sim_F}$，其元素就是等价类本身。这是按 $F_\delta$ 的对偶理想所作的商。$X_\delta,\mathcal C_\delta,F_\delta,Q_\delta$ 在包含 $\delta$ 的任何极限秩段内均计算正确，因为所有涉及的子集、可数枚举、等价类及其全体只需 $\delta$ 以上有限的秩。

## 2. 固定一个序数的跳跃嵌入

以下论证借鉴 [Goldberg 引理 2.4 至 2.6](https://arxiv.org/pdf/2106.05916v3#page=6) 的最小失败高度方法。我们只需要固定单个序数参数。

**引理 2.1（标记高度）。** 给定序数 $\gamma$，有任意高的极限序数 $\rho$，使每个初等自嵌入 $e:V_\rho\to V_\rho$ 都固定 $\gamma$。

**证明。** 取任意充分大的无限初始序数 $\Lambda>\gamma$，令

$$
\rho=\Lambda+\omega\cdot(\gamma+1).
$$

$\Lambda$ 是 $V_\rho$ 中最大的初始序数。确实，$\rho$ 的势为 $\Lambda$，这里仅用到良序集的无限基数算术。对于 $\Lambda<\xi<\rho$，见证 $\xi$ 与 $\Lambda$ 等势的双射图属于 $V_\rho$。而 $\gamma$ 是使序数和 $\Lambda+\omega\cdot\xi$ 在 $V_\rho$ 内存在的最大 $\xi$。这可直接表为相应良序与某个序数同构。同构图只多用有限秩，若和不小于 $\rho$ 则不存在这样的内部序数。因此 $\gamma$ 在 $V_\rho$ 中无参可定义。证毕。

**引理 2.2（跳跃）。** 对每个序数 $\gamma$，存在 $\sigma>\gamma+\omega$，使得对任意极限序数 $\nu>\sigma$，存在极限序数 $\nu'$ 和初等嵌入

$$
h:V_{\nu+\omega}\longrightarrow V_{\nu'+\omega},
\qquad h(\gamma)=\gamma,\quad h(\nu)=\nu',\quad h(\sigma)>\nu.
$$

记最小的这样的 $\sigma$ 为 $u(\gamma)$。

**证明。** 假设对某个 $\gamma$ 不成立。递归定义长度 $\lambda$ 的序列。令 $\sigma_i$ 为严格大于 $\gamma+\omega$ 及一切先前 $\nu_j$（$j<i$）的最小序数，令 $\nu_i$ 是大于 $\sigma_i$ 的最小失败极限高度。这里失败指不存在上式所需的 $\nu',h$，其中 $\sigma=\sigma_i$，$\nu=\nu_i$。

对每个 $i<\lambda$ 和每个满足 $\sigma_i<\nu<\nu_i$ 的极限序数 $\nu$，都有最小的成功目标高度 $\nu'$。用替换收集这些序数。按引理 2.1 选标记 $\gamma$ 的 $\rho$，使它高于 $\lambda$、所有 $\nu_i+\omega$ 和上述全部 $\nu'+\omega$ 所成集合的上确界。

于是 $V_\rho$ 正确计算此递归的每个长度至多 $\lambda$ 的初段。对每一步，较早高度的成功见证都在 $V_\rho$ 中，因为相应嵌入图的秩只比两个秩段的高度最大值多有限量。真正的失败高度也不可能在 $V_\rho$ 中得到伪见证，检验时明确要求两个序数 $\nu+\omega,\nu'+\omega$ 及相应秩段作为集合存在，再应用第 1 节的绝对性。对指标归纳即得。这里收集的是最小目标序数，未同时选取嵌入。

取 $e:V_\rho\to V_\rho$，临界点 $k<\lambda$。把 $e$ 应用于直到指标 $k$ 为止的递归初段。所得序列在 $V_\rho$ 中服从相同递归，因为 $e(\gamma)=\gamma$。由唯一性，它与原序列在指标 $k$ 及以前一致。又 $e(k)>k$，故新序列在指标 $e(k)$ 的第一坐标满足

$$
e(\sigma_k)>\nu_k.
$$

不需要 $e(\lambda)=\lambda$。现在令 $\nu'=e(\nu_k)$。限制 $e\upharpoonright V_{\nu_k+\omega}$ 是到 $V_{\nu'+\omega}$ 的初等嵌入，这是将各公式相对化到相应秩段所得。它固定 $\gamma$，且把 $\sigma_k$ 搬过 $\nu_k$，与 $\nu_k$ 的失败性矛盾。证毕。

**引理 2.3（带逐点覆盖的反射）。** 取引理 2.2 中的 $\gamma,\sigma,\nu,\nu',h$。设 $p$ 是 $V_\nu$ 中的一个有限参数组，$A\in V_\nu$ 满足 $h(A)=h[A]$。则存在极限序数 $\bar\nu<\sigma$ 和初等嵌入

$$
\pi:V_{\bar\nu}\longrightarrow V_\nu
$$

使 $\pi(\gamma)=\gamma$，$p$ 的每个分量及 $A$ 本身属于 $\operatorname{ran}(\pi)$，且 $A\subseteq\operatorname{ran}(\pi)$。

**证明。** 在 $V_{\nu'+\omega}$ 中考虑下列一阶断言。存在无限极限序数 $\beta<h(\sigma)$ 和初等嵌入 $i:V_\beta\to V_{h(\nu)}$，它固定 $h(\gamma)$，其值域包含 $h(p)$ 的每个分量和 $h(A)$，且

$$
\forall q\in h(A)\ \exists x\in V_\beta\quad i(x)=q .
$$

见证就是 $\beta=\nu$ 和 $i=h\upharpoonright V_\nu$。因为 $\nu<h(\sigma)<h(\nu)=\nu'$，该限制的图只需要 $\nu'$ 以上有限的秩，属于 $V_{\nu'+\omega}$，最后一个条件由 $h(A)=h[A]$ 得到。由 $h$ 的初等性，相应断言在 $V_{\nu+\omega}$ 中对原参数成立。第 1 节的绝对性保证所得 $\pi$ 在宇宙中仍为所需的初等嵌入。若只需要参数落在值域内，可令 $A=\varnothing$。证毕。

## 3. 商集的统一 Scott 秩界

**引理 3.1（固定商）。** 设 $\delta$ 是不可数正则基数，$h:V_\alpha\to V_{\alpha'}$ 是两个极限秩段之间的初等嵌入，$\delta<\alpha$ 且 $h(\delta)=\delta$。则 $h(Q_\delta)=Q_\delta$，并且 $h(q)=q$ 对所有 $q\in Q_\delta$ 成立。

**证明。** 第 1 节的绝对性和参数 $\delta$ 的固定给出四个集合 $X_\delta,\mathcal C_\delta,F_\delta,Q_\delta$ 的固定。考察

$$
C=\{\xi<\delta:h(\xi)=\xi\}.
$$

$h$ 在严格递增的可数序列的上确界处连续。这样的序列的图属于源秩段，且 $h$ 固定 $\omega$ 及其每个元素，所以像序列正是逐项取像。由此 $C$ 是 $\omega$-闭的。任给 $\xi<\delta$，从 $\xi+1$ 开始反复施行 $h$。由于序数上的初等嵌入不减小任何序数，所得序列或者在有限步后不变，或者严格递增。后一情形由正则性和连续性得到一个低于 $\delta$ 的不动点。因此 $C$ 无界。

对任意 $x\in[C]^\omega$，用一条从 $\omega$ 到 $x$ 的满射可知 $h(x)=x$。于是对 $B\subseteq X_\delta$ 和这样的 $x$ 有 $x\in B\iff x\in h(B)$。从而 $B\sim_F h(B)$，即 $h([B])=[h(B)]=[B]$。证毕。

记

$$
s(A)=\min\{\xi:\text{存在单射 }A\to V_\xi\},\qquad
S(A)=\{s(B):B\subseteq A\}.
$$

这是 [Goldberg 引理 2.11](https://arxiv.org/pdf/2106.05916v3#page=8) 中的 Scott 秩方法。下文给出用引理 2.3 实现统一界的细节。若 $A$ 属于某个极限秩段 $V_\tau$，则 $s(A)\leq\operatorname{rank}(A)<\tau$。检验其最小值只需考察到该界以内各层的单射图，故 $s(A)$ 绝对。对 $A$ 的所有子集也有同一个界。

**引理 3.2。** 对每个不可数正则 $\delta$ 有 $\operatorname{otp}(S(Q_\delta))<\lambda$。

**证明。** 令 $Q=Q_\delta$，$S=S(Q)$。借助引理 2.1 标记 $\delta$，选 $\rho$ 充分高到包含 $S$、其序型 $t$ 和递增枚举 $f:t\to S$，并且 $\rho>\lambda$。取 $e:V_\rho\to V_\rho$，临界点为 $k<\lambda$。由引理 3.1，$e(Q)=Q$ 且 $e$ 逐点固定 $Q$。从 $e(B)\subseteq Q$ 和逐点检验可见，每个 $B\subseteq Q$ 都满足 $e(B)=B$。因此 $e(S)=S$，且 $e$ 固定 $S$ 的每个元素。由唯一性 $e(t)=t$ 且 $e(f)=f$，于是对 $\xi<t$ 有

$$
f(e(\xi))=e(f(\xi))=f(\xi).
$$

所以 $t$ 以下所有序数均被固定，$t$ 本身也被固定，故 $t<k<\lambda$。证毕。

**引理 3.3。** 存在单个序数 $\kappa$，使得对每个不可数正则 $\delta$ 都有 $s(Q_\delta)<\kappa$。

**证明。** 由 Goldberg 定理 2.20 取正则基数 $\mu>\lambda$。构造长度 $\mu$ 的严格递增连续序列，起点取 $\mu$，每个后继项严格大于前项 $\xi$ 和 $\sup_{\gamma<\xi}u(\gamma)$，取满足此条件的最小序数。令 $\kappa$ 为整列的上确界。由替换和 $\mu$ 的正则性，

$$
\operatorname{cf}(\kappa)=\mu,\qquad
\forall\gamma<\kappa\quad u(\gamma)<\kappa .
$$

固定 $Q=Q_\delta$。由引理 3.2 可取

$$
\gamma=\sup(S(Q)\cap\kappa)+1<\kappa .
$$

令 $\sigma=u(\gamma)<\kappa$，取充分高的极限 $\nu>\sigma$ 使 $Q\in V_\nu$。用引理 2.2 和 2.3，取 $p=(Q)$、$A=\varnothing$，得到 $\pi:V_{\bar\nu}\to V_\nu$，其中 $\bar\nu<\sigma$，$\pi(\gamma)=\gamma$，且有 $\bar Q\in V_{\bar\nu}$ 满足 $\pi(\bar Q)=Q$。

逐点像 $\pi[\bar Q]\subseteq Q$ 与 $\bar Q$ 等势，故

$$
s(\bar Q)=s(\pi[\bar Q])\in S(Q),\qquad
s(\bar Q)<\bar\nu<\kappa .
$$

因此 $s(\bar Q)<\gamma$。由 Scott 秩的绝对性和初等性，

$$
s(Q)=\pi(s(\bar Q))<\pi(\gamma)=\gamma<\kappa .
$$

此处只用到 $\pi[\bar Q]\subseteq Q$。逐点像等于整个商集的结论将在下一步取得。证毕。

## 4. 同时覆盖整个商集

**引理 4.1。** 存在序数 $\Theta$，使每个不可数正则 $\delta$ 都有充分高的极限 $\nu$、极限 $\bar\nu<\Theta$ 和初等嵌入 $\pi:V_{\bar\nu}\to V_\nu$，满足

$$
X_\delta,F_\delta,\mathcal C_\delta,Q_\delta\in\operatorname{ran}(\pi),
\qquad Q_\delta\subseteq\operatorname{ran}(\pi).
$$

**证明。** 由引理 3.3，每个 $Q_\delta$ 都与 $V_\kappa$ 的某个子集等势。用分离从 $\mathcal P(V_\kappa)$ 中取出所有与某个这样的商集等势的 $Z$，形成集合 $\mathcal Z$。对 $Z\in\mathcal Z$，令 $d(Z)$ 为满足 $Q_{d(Z)}$ 与 $Z$ 等势的最小不可数正则基数。由替换可取

$$
\Theta=\sup\{u(d(Z))+1:Z\in\mathcal Z\}.
$$

这里没有为各 $Z$ 同时选取双射。

现在固定 $\delta$，取一个与 $Q_\delta$ 等势的 $Z\in\mathcal Z$，写 $\delta_0=d(Z)$，取一条双射 $b:Q_{\delta_0}\to Q_\delta$。令 $\sigma=u(\delta_0)<\Theta$。取充分高的极限 $\nu>\sigma$，使 $V_\nu$ 包含 $\delta,b$ 和所需的所有参数。由引理 2.2 取得固定 $\delta_0$ 的 $h$。引理 3.1 给出 $h(Q_{\delta_0})=Q_{\delta_0}$，且该集合的每个元素都被固定。因此

$$
\begin{aligned}
h(Q_\delta)
 &= h(b)[h(Q_{\delta_0})]\\
 &= \{h(b)(h(q)):q\in Q_{\delta_0}\}\\
 &= \{h(b(q)):q\in Q_{\delta_0}\}=h[Q_\delta].
\end{aligned}
$$

此处不要求 $h$ 固定 $\delta$。在引理 2.3 中取 $A=Q_\delta$ 和参数组 $p=(X_\delta,F_\delta,\mathcal C_\delta)$，即得结论。特别地，$Q_\delta\in\operatorname{ran}(\pi)$ 和 $Q_\delta\subseteq\operatorname{ran}(\pi)$ 是同时得到的两个断言。证毕。

记 $\operatorname{htg}(W)$ 为不能单射到 $W$ 的最小序数。取

$$
\Delta=\max\{\Theta,\operatorname{htg}(\mathcal P(V_\Theta))\}.
$$

从现在起固定正则基数 $\delta>\Delta$。若 $I\subseteq V_\Theta$，则任何函数 $f:I\to\delta$ 的值域都有界。否则值域按升序的序型就是 $\delta$，因为 $\delta$ 正则。依次取每个值的非空原像便得到从 $\delta$ 到 $\mathcal P(V_\Theta)$ 的单射，矛盾。整个论证只取纤维，无须从各纤维中选点。

## 5. 一个共同的大集与一个代表系

简记 $X=X_\delta$，$F=F_\delta$，$\mathcal C=\mathcal C_\delta$，$Q=Q_\delta$。取引理 4.1 的 $\pi$，写

$$
\pi(Y)=X,\qquad \pi(E)=F,\qquad
\pi(\bar{\mathcal C})=\mathcal C,\qquad \pi(\bar Q)=Q .
$$

两端是极限秩段，因而对其中每个集合都包含其所有子集和幂集。下面所有关于等价、代表系和成员关系的检验只用这些集合及其有限次幂集。无需另外证明下方的 $Y,E$ 是某个具体基数上的空间和滤子。

**共同大集。** 因 $\bar{\mathcal C}\subseteq V_{\bar\nu}\subseteq V_\Theta$，由第 1 节及第 4 节末的有界性，

$$
D=\bigcap_{C\in\bar{\mathcal C}}\pi(C)\in\mathcal C,
\qquad K=[D]^\omega\in F.
$$

对每个 $T\in E$ 都有 $K\subseteq\pi(T)$。事实上，$\pi(T)\in F$，所以下式在目标秩段成立。

$$
\exists C\in\mathcal C\ \forall x\in X\
   (x\subseteq C\ \Longrightarrow\ x\in\pi(T)).
$$

将其反射到源秩段，取见证 $C_0\in\bar{\mathcal C}$，再把带见证的公式送回去。由 $D\subseteq\pi(C_0)$ 得到所需包含关系。这个论证只逐个处理 $T$，不要求同时选择一族 $C_0$。

**覆盖。** 令 $\mathcal H=\{\pi(A):A\subseteq Y\}$。逐个考虑 $q\in Q$。由引理 4.1，取 $q_0$ 满足 $\pi(q_0)=q$。目标中有 $B\in q$ 满足 $B\subseteq X$，反射给出 $A\in q_0$ 满足 $A\subseteq Y$，所以 $\pi(A)\in q$。因此 $\mathcal H$ 与每一个等价类都有非空交。

**一致性。** 若 $\pi(A)\sim_F\pi(B)$，则下方有 $T\in E$ 使 $A\cap T=B\cap T$。将这条等式送回上方，用 $K\subseteq\pi(T)$ 得

$$
\pi(A)\cap K=\pi(B)\cap K .
$$

而每个 $H\in\mathcal H$ 都与 $H\cap K$ 等价。因此

$$
R=\{H\cap K:H\in\mathcal H\}
$$

与每个等价类恰有一个公共元素。$R$ 在宇宙中由集合图 $\pi$ 构造，且 $R\subseteq\mathcal P(X)$，从而 $R\in V_\nu$。这个秩估计保证下一步能反射代表系的存在。

**反射代表系。** 目标秩段满足存在 $R\subseteq\mathcal P(X)$，对每个 $q\in Q$，$R\cap q$ 恰有一个元素。反射得下方的一个代表系 $\bar R$。令 $R^*=\pi(\bar R)$，它仍是上方的代表系。我们断言

$$
R^*=\pi[\bar R].
$$

任取 $B\in R^*$，令 $q=[B]$。再用逐点覆盖取 $\pi(q_0)=q$，则 $q_0\in\bar Q$。取 $A\in\bar R\cap q_0$，有 $\pi(A)\in R^*\cap q$。由唯一性 $\pi(A)=B$。反向包含由初等性立即成立。这里无需 $R^*=R$。

## 6. 在共同大集上得到正原子

固定 $x\in K$。定义

$$
L_x=\{A\in\bar R:x\in\pi(A)\}.
$$

虽然 $x$ 和 $\pi$ 未必属于源秩段，但 $L_x\subseteq\bar R$，故 $L_x\in V_{\bar\nu}$。由 $R^*=\pi[\bar R]$ 和成员关系的反射，

$$
\forall B\in R^*\quad B\in\pi(L_x)\ \Longleftrightarrow\ x\in B .
$$

令

$$
P_x=\{y\in X:\forall B\in R^*\ (y\in B\ \Longleftrightarrow\ B\in\pi(L_x))\}.
$$

即 $P_x$ 是在所有代表集上与 $x$ 有相同成员模式的点集。

**正性。** 假设 $P_x$ 非正。则目标秩段满足下式。

$$
\exists T\in F\ \forall y\in T\
  \neg\bigl[\forall B\in R^*\ (y\in B\ \Longleftrightarrow\ B\in\pi(L_x))\bigr].
$$

这个断言的参数只有 $\pi(E),\pi(\bar R),\pi(L_x)$。反射到下方得到见证 $T_0\in E$。把带见证的公式送回去，$\pi(T_0)$ 避开 $P_x$。但 $x\in K\subseteq\pi(T_0)$ 且 $x\in P_x$，矛盾。这证明 $P_x$ 为正。

**原子性。** 任给 $A\subseteq X$，取唯一的 $B\in R^*$ 满足 $A\sim_F B$，并取 $T\in F$ 使 $A\cap T=B\cap T$。由定义，$P_x$ 整个包含于 $B$ 或整个与 $B$ 不交。因此 $P_x\cap T$ 包含于 $A$ 或包含于 $X\setminus A$。这说明 $F\cup\{P_x\}$ 生成的真滤子决定每个子集，故为超滤子。

若 $A$ 为正，在上一步的记号下取 $x\in A\cap T\cap K$。此时 $x\in B$，所以 $P_x\cap T\subseteq A$。这个交仍为正，且与 $P_x$ 生成同一个滤子，因此是 $A$ 内的一个原子。

**同时分割。** 在 $K$ 上按属于 $R^*$ 中哪些集合定义等价关系。其等价类恰为 $P_x\cap K$，$x\in K$。它们组成一个集合 $\mathcal B$，其中每个分块都是正原子。不同分块不交，从而给出不同的商原子。若 $[A]$ 是任意商原子，按上一段取 $x$，则

$$
0<[P_x\cap K]=[P_x\cap T]\leq[A],
$$

故相等。这证明了定理中的分割结论。

作为推论，$Q$ 同构于 $\mathcal P(\mathcal B)$。将 $[A]$ 送到所有满足 $[B]\leq[A]$ 的分块 $B\in\mathcal B$ 所成的集合。原子性使此映射反映序关系，因为若 $[A]\not\leq[A']$，正集 $A\setminus A'$ 中有原子。对任意 $\mathcal U\subseteq\mathcal B$，集合 $\bigcup\mathcal U$ 恰好实现这些分块，由分块两两不交可知映射满射。这里先在 $X$ 上取实际集合的并，无需预设商代数完备。

最后再用 Goldberg 定理 2.20，存在正则基数 $\delta>\Delta$。于是上述全称结论给出问题 5.1 所要求的存在性。$\square$

## 引用与范围

Gabriel Goldberg, [*Measurable cardinals and choiceless axioms*, arXiv:2106.05916v3](https://arxiv.org/abs/2106.05916v3)。秩伯克利定义见第 5 页，最小失败高度和反射方法见第 6 至 7 页，Scott 秩方法见第 8 页，正则基数无界见第 11 页定理 2.20，问题 5.1 见第 26 页。

本文只讨论上述滤子的原子性。证明没有假定商集可良序、依赖选择或莱茵哈特嵌入，也不对 $\mathrm{ZF}(j)$ 的一致性及强分划性质作出结论。
