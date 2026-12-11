# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting weak ascent sequences avoiding the zero one zero pattern

## Original statement

    For every nonnegative integer $n$, let $w_{010}(n)$ be the number of length-$n$ weak ascent sequences that avoid the pattern $010$. Determine $w_{010}(n)$ for all $n$.
    
    Verify the following explicit recurrence for the enumeration. For a binary word $s=s_1\cdots s_m$ and $1\le i\le m$, let $u_i$ be the word obtained by retaining the zeros in $s_1\cdots s_{i-1}$. Set $\varepsilon_i=1$ if $s_1\cdots s_i$ contains a one and $\varepsilon_i=0$ otherwise. Define
    $$
    F_0(s)=1,\qquad
    F_{d+1}(s)=\sum_{i=1}^{m} F_d\bigl(u_i\,1\,s_{i+1}\cdots s_m\,0^{\varepsilon_i}\bigr)\qquad(d\ge 0).
    $$
    Juxtaposition denotes concatenation, $0^0$ is the empty word, and $0^1$ is a single zero. Show that
    $$
    w_{010}(0)=1,\qquad w_{010}(n)=F_{n-1}(10)\quad(n\ge 1),
    $$
    where $10$ is the two-letter binary word consisting of one followed by zero.

## Source or original work

    Beáta Bényi, Toufik Mansour, José L. Ramírez. Pattern Avoidance in Weak Ascent Sequences. Discrete Mathematics & Theoretical Computer Science, volume twenty-six, issue one, 2024. Opening paragraph of Section Three and the entry for the zero one zero pattern in Table Two, on page fifteen. Definitions are in Section One on pages one and two.

## Definitions and assumptions

    A nonempty word $x=x_1\cdots x_n$ of nonnegative integers is a weak ascent sequence if $x_1=0$ and
    $$
    x_i\le 1+\operatorname{wasc}(x_1\cdots x_{i-1})\qquad(2\le i\le n),
    $$
    where $\operatorname{wasc}(x_1\cdots x_\ell)=\#\{j\mid 1\le j<\ell,\ x_j\le x_{j+1}\}$. The empty word is the unique weak ascent sequence of length zero.
    
    A word avoids $010$ if there are no indices $1\le i<j<k\le n$ with $x_i=x_k<x_j$. The indices may be nonconsecutive.
