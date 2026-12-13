# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Courtiel et al.’s Conjecture 22 on linear independence of shifted orthant walk counts

## Original statement

    For any dimension $d$ and finite step set $S\subseteq\mathbb{Z}^d$, suppose a family of real constants $(\mu_s)_{s\in S}$ satisfies
    
    $$\sum_{s\in S}\mu_s\,w_{i_1-\pi_1(s),\ldots,i_d-\pi_d(s)}(n-1)=0\tag{37}$$
    
    for every endpoint $(i_1,\ldots,i_d)\in\mathbb{N}^d$ and every $n\in\mathbb{N}$. Then $\mu_s=0$ for every $s\in S$.

## Source or original work

    Julien Courtiel, Stephen Melczer, Marni Mishna, Kilian Raschel, Weighted Lattice Walks and Universality Classes, arXiv:1609.05839v2, 2017. Printed page 30, Section 5.6.1, Conjecture 22, equation (37).

## Definitions and assumptions

    Write $\pi_k(s)$ for the $k$th coordinate of $s$. For an integer length $m\ge 0$, let $w_{j_1,\ldots,j_d}(m)$ count the walks of $m$ steps in $S$ that start at the origin, end at $(j_1,\ldots,j_d)$ and stay in the nonnegative orthant at every vertex. Set the count to zero if any endpoint coordinate is negative or if $m<0$. The empty walk gives count one at the origin for $m=0$ and zero at all other endpoints. Thus the $n=0$ row of equation (37) is identically zero.
