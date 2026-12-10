# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bluhm et al.’s determinant product question for the two Appendix A branches

## Original statement

    Does
    
    $$
    \det\!\bigl(C_{6,-}(\theta)\bigr)\,\det\!\bigl(C_{6,+}(\theta)\bigr)\le 0
    $$
    
    hold for every $\theta\in[0,\pi/2]$?
    
    Each branch has $\operatorname{tr}(C_{6,\pm}(\theta))=\alpha_\pm(\theta)(1+\beta_\pm(\theta)^2)\ge 0$. The inequality would therefore ensure that at each angle at least one of the two matrices is positive semidefinite.

## Source or original work

    Andreas Bluhm, Eric Evert, Igor Klep, Victor Magron, and Ion Nechita. Inclusion constants for free spectrahedra with applications to quantum incompatibility. arXiv:2512.17706v1 (2025). Appendix A, Remark A.2, first paragraph, second sentence, p. 57. The authors report the determinant product inequality over the full interval as a numerical observation. The branch formulas are on pp. 54–55.

## Definitions and assumptions

    Set $r=\sqrt{3}$, $\eta_1=12+7r$, and $\eta_2=54+31r$. For $\theta\in[0,\pi/2]$, define
    
    $$
    \begin{aligned}
    R(\theta)&=8\eta_1\sin\theta+6\eta_1\sin(2\theta)+6\eta_2\cos\theta\\
    &\quad+6(2+r)\cos(2\theta)+181r+318,\\
    \zeta_1(\theta)&=12(2+r)\sin\theta-4r,\\
    \zeta_2(\theta)&=\sqrt{6}\sqrt{R(\theta)},\\
    \zeta_3(\theta)&=-6\sin\theta+12(2+r)\cos\theta+14r+21,\\
    \beta_\pm(\theta)&=\frac{\zeta_1(\theta)\pm\zeta_2(\theta)}{\zeta_3(\theta)},\\
    \alpha_\pm(\theta)&=\frac{2}{6+4r+r\beta_\pm(\theta)^2}.
    \end{aligned}
    $$
    
    At the same angle, write $\alpha_\pm=\alpha_\pm(\theta)$ and $\beta_\pm=\beta_\pm(\theta)$. The two real symmetric matrices are given by
    
    $$
    C_{6,\pm}(\theta)=\frac12
    \begin{pmatrix}
    -\cos\theta+2\alpha_\pm+1 & -\sin\theta+2\alpha_\pm\beta_\pm+2/r-1\\
    -\sin\theta+2\alpha_\pm\beta_\pm+2/r-1 & \cos\theta+2\alpha_\pm\beta_\pm^2-1
    \end{pmatrix}.
    $$
