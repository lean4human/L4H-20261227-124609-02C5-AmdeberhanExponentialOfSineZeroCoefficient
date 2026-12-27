# Is the cubic term the only vanishing Taylor coefficient of the exponential of the sine?

## Original statement

Define the real numbers $b_n$ by the Taylor expansion at zero
$$e^{\sin x}=\sum_{n=0}^{\infty} b_n\frac{x^n}{n!}.$$
Is it true that for every integer $n\ge0$, $b_n=0$ if and only if $n=3$?

## Source or original work

T. Amdeberhan posed the question. Arsenii Sagdeev identified the sequence as OEIS A002017. Franklin T. Adams-Watters and Alapan Das described signed counts of set partitions. T. D. Noe supplied the table. The Formal Papers Team provides the formal power series identities used in the background.

## Definitions and assumptions

Equivalently $b_n$ is the value at zero of the $n$th derivative of $x\mapsto e^{\sin x}$. In particular $b_0=1$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

When does a Taylor coefficient of the exponential of the sine vanish?

https://api.stackexchange.com/2.3/revisions/6080B44C-0911-41B2-8E99-FA931376DF46?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b3103cb952872d42b6601ae / 3 / root

SHA-256: 10c776136605840068dcff359634b1677557ffa80483ee1fe349586bc41600ca

MathOverflow question 426432, first revision, paragraph choosing the sine followed by the entire block quotation asking about the zero coefficients.

Consider now the choice of $f(x)=\sin x$. I would like to ask:
QUESTION. Is it true that $b_n=0$ iff $n=3$ when $e^{\sin x}=\sum_{n\geq0}\frac{b_n}{n!}x^n$?
