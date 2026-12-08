# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Operational interpretation of classical subentropy (Datta–Dorlas–Jozsa–Benatti)

## Original statement

    Let \(X\) have law \(p=(p_i)_{i\in\mathbb Z/N\mathbb Z}\) on an alphabet of size \(N\ge 1\). Draw \(T=(T_a)_{a\in\mathbb Z/N\mathbb Z}\) independently of \(X\), uniformly from the probability simplex \(\Delta_N\). Given \(X=i\) and \(T=t\), draw \(Y=j\) with probability \(t_{j-i}\), with indices taken modulo \(N\). The channel output is \(W(X)=(T,Y)\).
    
    Prove that the classical subentropy of \(X\) is the mutual information
    \[
    Q(X)=I(X;W(X)).
    \]
    With \(H(q)=-\sum_j q_j\log q_j\) and \(r_t(j)=\sum_i p_i t_{j-i}\), the mutual information in the Lean target is
    \[
    \int_{\Delta_N}\left[H(r_t)-\sum_i p_i H\bigl((t_{j-i})_j\bigr)\right]d\nu_N(t).
    \]

## Source or original work

    Nilanjana Datta, Tony Dorlas, Richard Jozsa and Fabio Benatti, Properties of subentropy, arXiv:1310.1312v1 (4 October 2013). §1, p. 4.
    
    > The expression for subentropy given by the function F in eq.(1) may be applied to any probability distribution, and it is interesting to ask whether it can be given an operational meaning within classical information theory.
    
    §2.6, pp. 10–12, restates the question and proves the identity in equation (30).

## Definitions and assumptions

    The probabilities satisfy \(p_i\ge 0\) and \(\sum_i p_i=1\). Zero and repeated probabilities are included. Logarithms are natural, with \(0\log 0=0\). The law \(\nu_N\) is normalized Lebesgue measure in the first \(N-1\) simplex coordinates, with density factor \((N-1)!\) and last coordinate \(1-\sum_{i=0}^{N-2} t_i\). With \(\eta(x)=-x\log x\), the Lean target uses the paper's formula \(Q(X)=N\int_{\Delta_N}\eta(\sum_i p_i t_i)\,d\nu_N(t)-\sum_{k=2}^N 1/k\), equivalent to the continuously extended definition in equations (1) and (20).
