# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Byun–Poznanović Conjecture 1.1(a) on unimodality of generalized Glasby–Paseman sequences

## Original statement

    For positive integers $m$ and $\ell$ and a positive real number $a$, define the sequence
    
    $$
    R_{m,\ell,a}(r)
    =\frac{\displaystyle\sum_{i=0}^{r}\bigl(\binom{m}{i}a^i\bigr)^\ell}
           {\displaystyle\sum_{i=0}^{r}\bigl(\binom{r}{i}a^i\bigr)^\ell},
    \qquad r=0,1,\ldots,m.
    $$
    
    Conjecture 1.1(a) asserts that for every such $m$, $\ell$, and $a$, this sequence is unimodal. In other words, there is an index $k\in\{0,\ldots,m\}$ such that
    
    $$
    R_{m,\ell,a}(0)\le\cdots\le R_{m,\ell,a}(k)
    \ge\cdots\ge R_{m,\ell,a}(m).
    $$

## Source or original work

    Seok Hyun Byun and Svetlana Poznanović, Unimodality and Log-Concavity of Generalized Glasby-Paseman Sequences, arXiv:2604.14639v1 (16 April 2026). §1, p. 2, equation (1.4) and Conjecture 1.1(a). The definition of unimodality is in §1, p. 1.

## Definitions and assumptions

    The index $r$ runs through all integers from $0$ to $m$. For $a>0$, all denominator terms are positive, with the $i=0$ term equal to $1$. The inequalities on both sides of the peak are weak.
