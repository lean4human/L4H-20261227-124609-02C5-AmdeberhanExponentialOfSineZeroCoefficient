# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the cubic term the only vanishing Taylor coefficient of the exponential of the sine?

## Original statement

    Define the real numbers $b_n$ by the Taylor expansion at zero
    $$e^{\sin x}=\sum_{n=0}^{\infty} b_n\frac{x^n}{n!}.$$
    Is it true that for every integer $n\ge0$, $b_n=0$ if and only if $n=3$?

## Source or original work

    T. Amdeberhan posed the question. Arsenii Sagdeev identified the sequence as OEIS A002017. Franklin T. Adams-Watters and Alapan Das described signed counts of set partitions. T. D. Noe supplied the table. The Formal Papers Team provides the formal power series identities used in the background.

## Definitions and assumptions

    Equivalently $b_n$ is the value at zero of the $n$th derivative of $x\mapsto e^{\sin x}$. In particular $b_0=1$.
