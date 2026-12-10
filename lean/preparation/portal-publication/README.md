# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Projections of common level components in the KdV reduction

## Original statement

    Fix real values $h_\ast$ and $f_\ast$ of the two integrals in the KdV reduction. Restrict their common level set to the region $\Delta=w^2-4z<0$. Compute and plot the projection onto the original $(w,z)$-plane of each connected component of this restricted level set.
    
    Compare these projections with those of the connected components over $\Delta>0$ for the same polynomial and the same values $h_\ast,f_\ast$. Give the exact planar region of each projection, including the multiplicity when distinct components have coincident projections.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, and Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 28 November 2026. Section 4.2, KdV equation, Problem 10, PDF page 30.

## Definitions and assumptions

    Use the two-degree-of-freedom system of Sections 4.1 and 4.2 with $N=2$, $n=1$, $d=0$ and $m(\lambda)=1$. Let $c\in\mathbb R[\lambda]$ be monic of degree five with five distinct real roots. The phase space is $T^*\mathbb R^2$ with canonical coordinates $(w,z,p_w,p_z)$ and the projection is $\pi(w,z,p_w,p_z)=(w,z)$.
    
    The operator and the potentials are defined by
    $$
    M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},\qquad
    c(M)=g_1M+g_2\operatorname{Id}.
    $$
    Equivalently, $g_1\lambda+g_2$ is the remainder of $c(\lambda)$ modulo $\lambda^2+w\lambda+z$. The two integrals are
    $$
    \begin{aligned}
    h&=\tfrac12(2p_wp_z+wp_z^2)+g_1,\\
    f&=\tfrac12\bigl(-p_w^2-2wp_wp_z+(z-w^2)p_z^2\bigr)-g_2.
    \end{aligned}
    $$
    For each of the two strict regions the level equations are $h=h_\ast$ and $f=f_\ast$. Allow arbitrary real $h_\ast,f_\ast$, including singular levels. The separation coordinates are the roots $\lambda_1,\lambda_2$ of $\lambda^2+w\lambda+z=0$, ordered $\lambda_1>\lambda_2$ in the real region and conjugate in the complex region. To compare the plots in the original plane, use $w=-(\lambda_1+\lambda_2)$ and $z=\lambda_1\lambda_2$. The flat coordinates $\mu_1=w$, $\mu_2=z-\tfrac14w^2$ are also available for numerical plotting.
