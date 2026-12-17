# Abelian 2-subgroups of involution centralizers

Let $A$ be an abelian group of exponent dividing $2^n$, and let
$m$ be the finite number of solutions of $a^2=1$ in $A$. Then
$A$ is finite with $|A|\le m^n$. Lean verifies this bound by
induction using the square homomorphism. Its kernel contains
exactly the $m$ roots, the image has exponent dividing $2^{n-1}$,
and the kernel for the square homomorphism on the image embeds
in the original kernel.

For example, in $C_8\times C_8$ there are four square roots of
the identity and $4^3=64$ elements. The bound is attained.

Here is an application to Kourovka 20.97. In a counterexample,
each involution centralizer is infinite by Shunkov’s theorem on
an involution with finite centralizer. Each centralizer is locally
finite by the hypothesis, so Hall–Kulatilaka and Kargapolov give an
infinite abelian subgroup $A$ of it. If the subgroup of roots of
$a^2=1$ in $A$ is infinite, it is an infinite elementary abelian
2-group. Otherwise, the Lean bound applied to each subgroup of
roots of $a^{2^n}=1$ shows that every such subgroup is finite, while
the orders of elements of $A$ are unbounded.

In the latter case take the tree of elements of exact order
$2^n$, with parent given by squaring and root the identity. Its
levels are finite and nonempty for every $n$. An infinite branch
gives a sequence of cyclic groups of orders $2,4,8,\ldots$, each
included in the next by squaring the next generator. Their union
is a quasicyclic 2-group. In particular, in a bounded-exponent
counterexample every involution centralizer contains an infinite
elementary abelian 2-subgroup. The full local-finiteness conclusion
remains open in the work checked here.

The proof of finiteness and the numeric bound in
BoundedAbelianTwoGroups.lean passed Lean 4.35.0 with lean --trust=0.
The axiom audit lists propext, Classical.choice, and Quot.sound.
The application to involution centralizers is the written
argument above.

This formalization and source comparison were developed in Codex
using GPT-6 and are shared under CC BY 4.0.

[Shunkov’s theorem](https://doi.org/10.1007/BF02219098) · [Robinson, Theorem 14.3.7](https://eclass.uoa.gr/modules/document/file.php/MATH784/D.J.S.%20Robinson%20A%20Course%20in%20the%20Theory%20of%20Groups.pdf#page=449) · [Kourovka 20.97 and earlier reductions](https://github.com/lean4human/L4H-20261217-131252-B646-LocalFinitenessOfTwoGroups/issues/2)
