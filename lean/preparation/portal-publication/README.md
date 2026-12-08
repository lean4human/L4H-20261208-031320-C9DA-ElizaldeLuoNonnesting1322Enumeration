# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Elizalde–Luo’s Table 4 conjecture on nonnesting permutations avoiding 1322

## Original statement

    Let $c_n(\{1322\})$ count the nonnesting permutations of the doubled multiset $\{1,1,2,2,\ldots,n,n\}$ that avoid $1322$. Prove that for every positive integer $n$,
    
    $$c_n(\{1322\})=\frac{1}{n}\sum_{k=0}^{n-1}\binom{3n}{k}\binom{2n-k-2}{n-1}.$$

## Source or original work

    Sergi Elizalde and Amya Luo, Pattern avoidance in nonnesting permutations, arXiv:2412.00336v6, §4 (Further research), Table 4, first row. This row is labelled $\Lambda=\{1322\}$ and A007297. The authors report that the Table 4 conjectures were checked through $n=8$.

## Definitions and assumptions

    Each label $1$ through $n$ occurs exactly twice. A word is nonnesting if no subsequence has the form $a,b,b,a$ with $a\ne b$, equivalently if it avoids $1221$ and $2112$. A $1322$ occurrence is a subsequence of the form $a,c,b,b$ with $a<b<c$. Each subsequence uses four strictly increasing positions, which may be nonconsecutive. Since $n\ge1$, the formal target multiplies the equality by $n$.
