# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bourin’s Question 1 on positive linear maps and matrix subadditivity

## Original statement

    For each positive integer $j$, let $M_j(\mathbb C)$ be the algebra of complex $j\times j$ matrices and let $F_j=\{X\in M_j(\mathbb C):0\preceq X\preceq I_j\}$, using the Löwner order. A symmetric norm is a norm with $\|UXV\|=\|X\|$ for all matrices $X$ and all unitaries $U,V$ of the same size.
    
    Let $n,k$ be positive integers and let $\Phi:M_n(\mathbb C)\to M_k(\mathbb C)$ be a positive complex-linear map. Suppose that $\Phi^{-1}(F_k)\subseteq F_n$, with the preimage taken over all of $M_n(\mathbb C)$. Does
    $$\bigl\|f(\Phi(M))\bigr\|\ \le\ \bigl\|\Phi(f(M))\bigr\|$$
    hold for every $M\succeq 0$ in $M_n(\mathbb C)$, every symmetric norm on $M_k(\mathbb C)$, and every concave function $f:[0,\infty)\to[0,\infty)$? On positive semidefinite matrices, $f$ acts by applying it to the eigenvalues.

## Source or original work

    Jean-Christophe Bourin, Matrix Subadditivity Inequalities and Block-Matrices, arXiv:0805.1954v1 (14 May 2008). Section 1, Question 1, PDF p. 3. The introduction on PDF p. 1 specifies complex matrices and two-sided unitary invariance.

## Definitions and assumptions

    The complex-linear map $\Phi$ sends positive semidefinite matrices to positive semidefinite matrices and satisfies $\Phi^{-1}(F_k)\subseteq F_n$. The matrix $M$ is positive semidefinite, the norm is symmetric, and $f$ is nonnegative and concave on $[0,\infty)$.
