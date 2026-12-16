# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dense zeros of derivative subsequences of an entire function (Erdős Problem 906)

## Original statement

    Does there exist a transcendental entire function $f:\mathbb{C}\to\mathbb{C}$ such that for every strictly increasing infinite sequence $n_1<n_2<\cdots$ of derivative orders, the set
    $$
    \bigcup_{k\ge 1}\{z\in\mathbb{C}: f^{(n_k)}(z)=0\}
    $$
    is dense in $\mathbb{C}$?
    
    Equivalently, for every $z_0\in\mathbb{C}$ and $r>0$ there is a threshold $N=N(z_0,r)\in\mathbb{N}$ such that each derivative $f^{(n)}$ with $n\ge N$ has at least one zero in the open disk $|z-z_0|<r$.

## Source or original work

    Paul Erdős, Megjegyzések Kőváry Tamás egy dolgozatához, Mat. Lapok 7 (1956), 214–217. Printed p. 216, question 1 and its disk reformulation. Printed p. 217, English summary, question 2.

## Definitions and assumptions

    Here transcendental entire means holomorphic on all of $\mathbb{C}$ and nonpolynomial. Derivative orders are nonnegative integers, with $f^{(0)}=f$.

## Source attribution

Authors: Paul Erdős

Location: Printed p. 216, question 1 and its disk reformulation. Printed p. 217, English summary, question 2.

Paul Erdős posed the question in 1956 and reported an earlier affirmative solution in 1982 without identifying a proof of this item. Eric Hou supplied a complete bounded random series proof of the transcendental version in arXiv:2607.20816v1, Theorem 1.2, and a public Lean formalization.

Previous manuscript commit: `152ad89644cdd41d6e560b5772924e9da1d097f3`

## 中文题名

整函数导数子序列零点的稠密性（埃尔德什问题 906）

## 中文题面

是否存在一个超越整函数 $f:\mathbb{C}\to\mathbb{C}$，使得对任意严格递增的无限导数阶数序列 $n_1<n_2<\cdots$，零点并集
$$
\bigcup_{k\ge 1}\{z\in\mathbb{C}: f^{(n_k)}(z)=0\}
$$
在 $\mathbb{C}$ 中稠密？

等价地，对每个 $z_0\in\mathbb{C}$ 和 $r>0$，都存在阈值 $N=N(z_0,r)\in\mathbb{N}$，使得对每个 $n\ge N$，导数 $f^{(n)}$ 在开圆盘 $|z-z_0|<r$ 内至少有一个零点。

## 中文假设

超越整函数指在整个 $\mathbb{C}$ 上全纯且并非多项式的函数。导数阶数取非负整数，约定 $f^{(0)}=f$。

## 中文来源说明

Paul Erdős，《Megjegyzések Kőváry Tamás egy dolgozatához》，Mat. Lapok 7（1956），214–217 页。第 216 页正文第 1 问及其开圆盘等价表述。第 217 页英文摘要第 2 问。
