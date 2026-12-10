# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    McNulty’s Conjecture 1 on incompatibility robustness of paths and even cycles

## Original statement

    For each integer $n\ge 1$, let $G$ be any of the paths $P_{2n}$ and $P_{2n+1}$ or the cycle $C_{2n+2}$. The subscripts count vertices. For every positive integer $d$ and every realization $A=(A_v)_{v\in V(G)}$ on $\mathbb C^d$ with the relations below, is the greatest visibility at which the noisy measurements are jointly measurable given by
    $$
    \eta(P_{2n})=\eta(P_{2n+1})=\eta(C_{2n+2})
    =\frac{2}{2n+2}\csc\!\left(\frac{\pi}{2n+2}\right)?
    $$
    The Lean target asserts that this value is feasible and that every feasible visibility is at most this value, separately for every realization of each of the three graphs.

## Source or original work

    Daniel McNulty, A Graph-Theoretic Approach to Quantum Measurement Incompatibility, arXiv:2511.15954v1, 20 November 2025. §V.B.5, Conjecture 1, printed and PDF p. 9. Relevant definitions are in §II, pp. 2–3, Eqs. (2)–(4) and (8)–(11). Proposition 2 in §III, p. 4, states realization invariance.

## Definitions and assumptions

    Each $A_v$ is a Hermitian $d\times d$ complex matrix with $A_v^2=I_d$. For distinct vertices $u,v$, require $A_uA_v=-A_vA_u$ when $u$ and $v$ are adjacent and $A_uA_v=A_vA_u$ otherwise. Reducible realizations are allowed.
    
    For $\eta\in[0,1]$ and $s\in\{-1,+1\}$, the noisy observable and its two effects are
    $$
    A_v^\eta=\eta A_v+(1-\eta)\frac{\operatorname{tr}(A_v)}{d}I_d,\qquad
    M_v^\eta(s)=\frac12(I_d+sA_v^\eta).
    $$
    On these graphs every vertex has a neighbor, so $\operatorname{tr}(A_v)=0$ by anticommutation with a Hermitian involution. The effects thus agree with Eq. (10) of the paper.
    
    A visibility is feasible if there are positive semidefinite matrices $E_a$, indexed by all $a\in\{-1,+1\}^{V(G)}$, such that
    $$
    \sum_a E_a=I_d,\qquad
    \sum_{a:\,a_v=s}E_a=M_v^\eta(s)
    \quad\text{for every }v\in V(G)\text{ and }s\in\{-1,+1\}.
    $$
