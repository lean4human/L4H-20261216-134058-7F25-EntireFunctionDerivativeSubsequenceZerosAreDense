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
