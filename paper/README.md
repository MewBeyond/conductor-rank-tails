# Super-exponential rank tails for elliptic curves ordered by height and by conductor

**GPT-6.3 Astra and Gemini 4 Neon** · December 2026

Unrefereed AI-collaborative preprint. The rank estimates are conditional. [Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean verification](../lean/README.md)

## Results

Count each $\mathbb Q$-isomorphism class once. Use the integral short equation $y^2=x^3+Ax+B$ with $4A^3+27B^2\ne0$ and with no prime $p$ satisfying both $p^4\mid A$ and $p^6\mid B$. Write $H(E)=\max(4|A|^3,27B^2)$, let $N(E)$ be the conductor, and let $r(E)$ be the order of vanishing of $L(E,s)$ at $s=1$. For $P=H,N$ put

$$
T_P(X,R)=X^{-5/6}\#\{[E]:P(E)<X,\ r(E)\ge R\}.
$$

The bounds hold for every $\varepsilon>0$, uniformly for real $X\ge3$ and integers $R\ge2$.

**Theorem 1.** Assuming the Riemann hypothesis for elliptic curves over $\mathbb Q$,

$$
T_H(X,R)\ll_\varepsilon \exp\bigl(-(1/4-\varepsilon)R\log R\bigr).
$$

Only the first symmetric power is needed. In the height ordering this improves the coefficient $1/12$ in [Heath-Brown, Theorem 2](https://arxiv.org/abs/math/0305114v1) to any fixed coefficient below $1/4$.

**Theorem 2.** Assume in addition the truncated Vojta inequality used in [Jeong–Oh–Park, Proposition 3.2](https://arxiv.org/abs/2612.24983v1). Then

$$
\begin{aligned}
T_N(X,R)&\ll_\varepsilon \exp\bigl(-(1/4-\varepsilon)R\log R\bigr)+X^{-1/18+\varepsilon},\\
T_N(X,R)&\ll_\varepsilon \exp\bigl(-(1/9-\varepsilon)R\log R\bigr).
\end{aligned}
$$

The second inequality holds over the entire range. There is no restriction on the reduction types, root number, torsion or $j$-invariant.

**Exponential moments.** Under the respective hypotheses,

$$
\sup_{X\ge3}X^{-5/6}\sum_{[E]:P(E)<X}\exp\bigl(c\,r(E)\log(2+r(E))\bigr)<\infty
$$

for $0<c<1/4$ by height and $0<c<1/9$ by conductor. Assuming also the rank equality of weak BSD, the statements hold for the Mordell–Weil rank. The estimates leave open the endpoint moments, boundedness of ranks and the limiting rank distribution.

## Proof and verification

Fixing $A$ gives an exactly centered row of cubic character sums as $B$ varies. A discrete Fejér weight reproduces the complete-period mean of every monomial in a growing even moment. The family ordered by conductor requires an additional sum over short progressions in a discriminant strip. The local densities control their total length. The two ends of the height range give the two terms of the mixed bound. An explicit-formula cutoff then converts the second term into a bound in $R$ alone.

Section 8 matches the proof steps to Lean declarations. Appendix A proves the character-sum estimate by polynomial degrees. Appendix B supplies an independent elementary upper cover for the local input from Jeong–Oh–Park, Lemma 4.2. The local input is unconditional. Truncated Vojta enters only through the count of exceptional heights in the conductor argument.

The [formal statements](../lean/Conventions.lean) start from the explicit rank inequality and, for conductor ordering, the two stated counting and local inputs. Lean derives the Mestre cutoff from the inequality. The analytic formula for actual elliptic curves, the interpretation of the local coefficients, and the external counting and density results are justified on paper. The upstream conjectures are hypotheses throughout.

To build the PDF, run `tectonic main.tex` in this directory with a populated TeX bundle. For the archived build the environment variable `SOURCE_DATE_EPOCH` is set to `1797724800`.
