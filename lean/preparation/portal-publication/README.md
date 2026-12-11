# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the pure-state sector-length range for six qubits a polytope?

## Original statement

    Let $\psi$ be a unit vector in $(\mathbb{C}^2)^{\otimes 6}$. For $\mu\in\{0,1,2,3\}^6$, put $\sigma_\mu=\bigotimes_{i=1}^{6}\sigma_{\mu_i}$, where $\sigma_0$ is the identity and $\sigma_1,\sigma_2,\sigma_3$ are the Pauli matrices $X,Y,Z$. The weight $\operatorname{wt}(\mu)$ counts the nonzero entries of $\mu$. For $m=1,\ldots,6$, define
    $$
    S_m(\psi)=\sum_{\substack{\mu\in\{0,1,2,3\}^6\\\operatorname{wt}(\mu)=m}}
    \left|\langle\psi,\sigma_\mu\psi\rangle\right|^2.
    $$
    Let $\mathcal{S}_6$ be the set of all $(S_1(\psi),\ldots,S_6(\psi))$ as $\psi$ ranges over all unit vectors in $(\mathbb{C}^2)^{\otimes 6}$.
    
    Is $\mathcal{S}_6$ a polytope? Equivalently, does there exist a finite set $V\subseteq\mathbb{R}^6$ such that $\mathcal{S}_6=\operatorname{conv}(V)$?

## Source or original work

    Serrano-Ensástiga, Giraud and Martin, Multiqubit monogamy relations beyond shadow inequalities, arXiv:2507.12680v2. Page eight, Section Four, Six Qubits subsection, paragraph immediately after Equation Sixty-Six.

## Definitions and assumptions

    The state is a normalized pure state of the full six-qubit system. Each sector length sums over all Pauli strings of the specified weight on that system.
