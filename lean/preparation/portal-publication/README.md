# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asymptotic mean non-hitting indices in finite projective planes

## Original statement

    Let $q$ be a prime power and write $\mathrm{PG}(2,q)$ for the projective plane over $\mathbb F_q$. For a point set $D$ in this plane, let $u_0(D)$ count the projective lines disjoint from $D$.
    
    Consider two random samples:
    
    1. A set $D_q$ chosen uniformly from all subsets of $\mathrm{PG}(2,q)$ with exactly $q+1$ points.
    2. The set $S_f=\{[x:f(x):1]\mid x\in\mathbb F_q\}\cup\{[0:1:0]\}$, with $f$ chosen uniformly from all functions $\mathbb F_q\to\mathbb F_q$.
    
    As $q\to\infty$ through prime powers, do $\mathbb E[u_0(D_q)]/\binom{q}{2}$ and $\mathbb E[u_0(S_f)]/\binom{q}{2}$ converge? Determine the limiting constant for each model and whether the constants agree.

## Source or original work

    Sophie Huczynska, Lukas Klawuhn, and Maura B. Paterson. The Intersection Distribution: New Results and Perspectives. arXiv:2510.04675v2, 2025. Section Five, Open Problem Three, page thirty-four.

## Definitions and assumptions

    The first law is uniform on unordered sets of distinct points. The second law gives each of the $q^q$ functions the same probability. Both expectations count all projective lines. In the second model every vertical line and the line at infinity contain $[0:1:0]$.
