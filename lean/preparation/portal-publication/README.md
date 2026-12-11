# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Higher grade projections of same-order rotor loops

## Original statement

    Put
    $$
    c_i=\cos(\theta_i/2),\qquad s_i=\sin(\theta_i/2),\qquad U_i=c_i+s_i B_i .
    $$
    
    Write $\widetilde U_i$ for Clifford reversion. Both products in the same-order loop use increasing indices.
    $$
    \Theta_k=(U_1\cdots U_k)(\widetilde U_1\cdots\widetilde U_k).
    $$
    
    Determine the bivector component of $\Theta_k$ for arbitrary $k$, and give a closed formula for its higher even-grade components. Write $\langle x\rangle_r$ for the homogeneous grade-$r$ component in the Clifford algebra. The following finite formula is the target to be verified. For $D=\{i_1<\cdots<i_m\}\subseteq\{1,\ldots,k\}$, put $B_D=B_{i_1}\cdots B_{i_m}$, with $B_\varnothing=1$. Define
    $$
    M_i(D)=
    \begin{cases}
    c_i s_i\begin{pmatrix}1&-1\\-1&-1\end{pmatrix}, & i\in D,\\[4pt]
    \begin{pmatrix}c_i^2&s_i^2\\-s_i^2&c_i^2\end{pmatrix}, & i\notin D,
    \end{cases}
    \qquad
    a(D)=
    \begin{pmatrix}1&0\end{pmatrix}
    M_1(D)\cdots M_k(D)
    \begin{pmatrix}1\\1\end{pmatrix}.
    $$
    
    Show that for every even integer $r\ge 2$, the grade-$r$ component is given by
    $$
    \langle\Theta_k\rangle_r =
    \sum_{\substack{D\subseteq\{1,\ldots,k\}\\ |D|\in\{r-1,r\}}} a(D)B_D .
    $$
    
    The case $r=2$ gives the requested bivector component.

## Source or original work

    Nik Jenzer, Star-Ordered Rotor Loops in Clifford Algebras (2026), Section Eight, subsection Four, Open Front Two, pages thirty-one and thirty-two.

## Definitions and assumptions

    Let $V$ be a finite-dimensional real vector space with a nondegenerate quadratic form $q$ of arbitrary signature, and write $\mathcal C=\operatorname{Cl}(V,q)$. Let $k\ge 1$ and let $B_1,\ldots,B_k\in\mathcal C$ be homogeneous bivectors satisfying
    $$
    B_i^2=-1 \quad (1\le i\le k),\qquad
    B_iB_j=-B_jB_i \quad (i\ne j).
    $$
    Take arbitrary real angles $\theta_1,\ldots,\theta_k$.
