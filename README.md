<div align="center">

# Super-exponential rank tails for elliptic curves ordered by height and by conductor

*Conditional on elliptic RH (and truncated Vojta via Jeong–Oh–Park for conductor ordering; weak BSD for algebraic ranks) — 16-page paper & Lean 4 formalization*

</div>

## 协作说明 / Credits

> 本仓库的 16 页零警告论文与 49 个 Lean 4 文件（4,369 行，284 条核验证明，657 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 16-page warning-free paper and 49 Lean 4 files (4,369 lines, 284 audited proofs, 657 kernel-replayed declarations).*

**Unrefereed AI-collaborative preprint.** No priority claim is implied.

All rank tail and exponential-moment estimates are conditional:
- **Height ordering (Theorem 1):** assumes only the Riemann hypothesis for elliptic curves over $`\mathbb{Q}`$ (the first symmetric power $`m = 1`$, with no higher symmetric powers, twists, or Vojta input).
- **Conductor ordering (Theorem 2):** assumes elliptic RH together with the exceptional-height tail bound of Jeong–Oh–Park ([arXiv:2612.24983v1](https://arxiv.org/abs/2612.24983v1), Proposition 3.2), which is conditional on truncated Vojta over $`\mathbb{Q}`$. The local diagonal density input is unconditional (with an independent elementary upper cover proved in Appendix B of the paper).
- **Algebraic ranks (Corollary 2):** assumes in addition weak BSD ($`r_{\mathrm{alg}}(E) = r_{\mathrm{an}}(E)`$ for every $`E/\mathbb{Q}`$). No leading-coefficient formula is used.
- No boundedness of ranks, endpoint exponential moments, or limiting rank distributions are claimed.

---

## Quick links

- **Paper (PDF, 16 pages A4):** [`paper/main.pdf`](paper/main.pdf)
- **Paper (LaTeX source):** [`paper/main.tex`](paper/main.tex) · [`paper/README.md`](paper/README.md)
- **Lean 4.24.0 formalization:** [`lean/README.md`](lean/README.md) · [`lean/Conventions.lean`](lean/Conventions.lean) · [`lean/Check.lean`](lean/Check.lean) · [`lean/Kernel.lean`](lean/Kernel.lean) · [`lean/verify.log`](lean/verify.log)

---

## Main results

Count each $`\mathbb{Q}`$-isomorphism class $`[E]`$ of elliptic curves over $`\mathbb{Q}`$ once via its unique primitive short Weierstrass model $`y^2 = x^3 + Ax + B`$ ($`4A^3 + 27B^2 \ne 0`$, no prime $`p`$ with $`p^4 \mid A`$ and $`p^6 \mid B`$). Set

```math
H(E) = \max(4|A|^3, 27B^2), \qquad N(E) = N_E, \qquad r(E) = \operatorname{ord}_{s=1} L(E, s),
```

and for $`P \in \{H, N\}`$ define the normalized high-rank tail count

```math
T_P(X, R) = X^{-5/6} \#\{[E] : P(E) < X,\ r(E) \ge R\}.
```

There are no exclusions by reduction type, torsion, root number, or $`j`$-invariant.

### Theorem 1 (Height ordering — improving Heath-Brown's constant $`1/12`$ by a factor approaching $`3`$)

Assuming elliptic RH over $`\mathbb{Q}`$, for every $`\varepsilon > 0`$, uniformly for all real $`X \ge 3`$ and all integers $`R \ge 2`$,

```math
T_H(X, R) \ll_\varepsilon \exp\bigl(-(1/4 - \varepsilon) R \log R\bigr).
```

In naive height ordering this improves the coefficient $`1/12`$ in Heath-Brown ([arXiv:math/0305114v1](https://arxiv.org/abs/math/0305114v1), Theorem 2) to $`1/4 - \varepsilon`$ for any fixed $`\varepsilon > 0`$ (a ratio of $`3 - 12\varepsilon`$, arbitrarily close to $`3`$).

### Theorem 2 (Conductor ordering — full family with no restrictions)

Assuming elliptic RH and truncated Vojta (via the height-tail bound of Jeong–Oh–Park, Proposition 3.2), for every $`\varepsilon > 0`$, uniformly for all real $`X \ge 3`$ and all integers $`R \ge 2`$,

```math
T_N(X, R) \ll_\varepsilon \exp\bigl(-(1/4 - \varepsilon) R \log R\bigr) + X^{-1/18 + \varepsilon},
```

and uniformly over the entire range $`X \ge 3, R \ge 2`$,

```math
T_N(X, R) \ll_\varepsilon \exp\bigl(-(1/9 - \varepsilon) R \log R\bigr).
```

### Corollary 1 (Uniform super-exponential moments)

Under the respective hypotheses of Theorems 1 and 2, with $`\gamma_H = 1/4`$ and $`\gamma_N = 1/9`$, every $`0 < c < \gamma_P`$ satisfies

```math
\sup_{X \ge 3} X^{-5/6} \sum_{P(E) < X} \exp\bigl(c\, r(E) \log(2 + r(E))\bigr) < \infty.
```

### Corollary 2 (Algebraic ranks)

Assuming in addition weak BSD ($`r_{\mathrm{alg}}(E) = r_{\mathrm{an}}(E)`$), Theorems 1–2 and Corollary 1 hold with $`r_{\mathrm{alg}}(E) = \operatorname{rank} E(\mathbb{Q})`$ throughout.

---

## Proof overview

- **Row cancellation on the longer side:** Fixing $`A`$, the normalized cubic character sum $`\lambda_p(A, B) = -p^{-1/2} \sum_{x \in \mathbb{F}_p} \chi_p(x^3 + Ax + B)`$ ($`p \ge 5`$) has exact mean zero over $`B \in \mathbb{F}_p`$, satisfies $`|\lambda_p(A, B)| \le 2`$ for every pair $`(A, B) \in \mathbb{F}_p^2`$ (including singular cubics, with an elementary polynomial-degree proof in Appendix A), and agrees identically with $`a_p(E)/\sqrt{p}`$ for every primitive model at every prime $`p \ge 5`$ (good or bad).
- **Exact short-progression orthogonality via a discrete Fejér weight:** A nonnegative discrete Fejér-squared weight majorizes the indicator of a short arithmetic progression of index diameter $`J`$ with total mass $`O(J)`$, while its nonzero Fourier frequencies strictly miss those of every $`s`$-periodic monomial with $`s \le z^{2k} \le J`$. Consequently, the weighted $`2k`$-th moment on a short progression equals its exact full-period CRT moment with zero boundary error per monomial, allowing $`k`$ to grow linearly with $`R`$.
- **Conductor stratification & endpoint optimization:** Stratifying $`H/N_E \asymp U \in [1, X^{1/3}]`$ and $`d = 16|4A^3+27B^2|/N_E \le 64U`$ covers $`B`$ in short progressions inside the discriminant strip $`|4A^3 + 27B^2| \le dX/16`$, whose total count is controlled by local periodic densities (Appendix B gives an independent elementary proof of an adequate diagonal upper cover). Optimizing the resulting affine log-bound on $`u = \log U / \log X \in [0, 1/3]`$ produces the mixed bound ($`1/4 - \varepsilon`$ and $`X^{-1/18 + \varepsilon}`$), and the Mestre cutoff (derived directly from the explicit rank inequality at $`z = R^2`$) absorbs $`X^{-1/18 + \varepsilon}`$ into $`1/9 - \varepsilon`$ across all $`R \ge 2`$.

---

## Lean 4.24.0 formalization & verification scope

- **Repository layout (`lean/`):** 55 files total — **49 Lean source files** (**4,369 lines**), comprising 46 `Tails/` proof modules, `Conventions.lean`, `Check.lean`, and `Kernel.lean`, plus `verify.ps1`, `files.sha256`, `verify.log`, `lean-toolchain`, `.gitattributes`, and `README.md`.
- **Transparent external boundary (`lean/Conventions.lean`):**
  - `Tails.Standard.by_height` takes a single explicit `Prop` hypothesis `Formula N r` (the explicit rank inequality for primitive models; `Tails/Mestre.lean` derives the Mestre cutoff with constant $`1/2 + \nu`$ inside the Lean kernel by taking $`z = R^2`$).
  - `Tails.Standard.by_conductor` additionally takes two rank-free arithmetic propositions: `JOPHeightTail N` (the exceptional-height and axis counts from Jeong–Oh–Park, Proposition 3.2) and `JOPLocalDensity N` (the local congruence covering and $`\sum d^{1-\eta} \rho_d < \infty`$ from Lemma 4.2).
  - `Tails.Standard.rank_equality` / `WeakBSD` enters solely for the algebraic-rank corollaries.
  - Proved directly inside Lean 4.24.0 against Mathlib `v4.24.0`: Manin's polynomial proof of the Hasse bound `traceSquare`, exact singular formulas `singularTrace`, full-row zero mean `rowZero`, CRT independence `crtIndependent`, finite real-weighted probability moment bounds `weightedMoment`, explicit complex Fejér-kernel orthogonality `periodic_orthogonality` & `fejer_kernel`, arbitrary integer-indexed short progressions `shortInterval`, Mestre cutoff `mestre`, conductor strip geometry & period budgets, dyadic summations, endpoint optimization, absorption, and partial summation to uniform exponential moments.
  - Paper-only scope: identification of primitive short models with $`\mathbb{Q}`$-isomorphism classes, Ogg–Saito reduction theory, derivation of the explicit rank formula from elliptic RH, and the two Jeong–Oh–Park counting/local inputs (with Appendix B proving an independent elementary local cover on paper).
- **Kernel & integrity checks:**
  - Verified from a fresh empty directory under **Lean 4.24.0** and **Mathlib v4.24.0** with `--trust=0 -DwarningAsError=true`, zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero forbidden tokens.
  - All **284** named proofs checked in `Check.lean` depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
  - `Kernel.lean` replays all **657** distinct project declarations (**546** theorem entries, **0** repeats) via `Lean.Environment.replay` at trust level 0.
  - All **54** relative-path SHA-256 entries in [`lean/files.sha256`](lean/files.sha256) and the full [`lean/verify.log`](lean/verify.log) (`41,161` bytes, `587` lines) match byte-for-byte across clean rebuilds.

### Reproducing locally

**Paper (Tectonic):**

```sh
cd paper
SOURCE_DATE_EPOCH=1797724800 tectonic --outdir out main.tex
```

**Lean 4.24.0 formalization** (requires PowerShell, Lean `4.24.0`, and compiled Mathlib `v4.24.0` on `LEAN_PATH`):

```powershell
cd lean
./verify.ps1 -HashesOnly
./verify.ps1
```

See [`lean/README.md`](lean/README.md) for the full declaration map and `-Lean` / `-MathlibPath` options.

---

## Key references

- D. R. Heath-Brown, *The average analytic rank of elliptic curves*, Duke Math. J. **122** (2004), 591–623 ([arXiv:math/0305114v1](https://arxiv.org/abs/math/0305114v1), Theorem 2).
- K. Jeong, G. Oh, and J. Park, *Counting elliptic curves over $`\mathbb{Q}`$ by conductor*, 2026 ([arXiv:2612.24983v1](https://arxiv.org/abs/2612.24983v1)).
- P. J. Cho and K. Jeong, *On the distribution of analytic ranks of elliptic curves*, 2020 ([arXiv:2003.09102v2](https://arxiv.org/abs/2003.09102v2)).
- M. Bhargava and A. Shankar, *The average size of the 5-Selmer group of elliptic curves is 6, and the average rank is less than 1*, 2013 ([arXiv:1312.7859v1](https://arxiv.org/abs/1312.7859v1)).
- A. N. Shankar, A. Shankar, and X. Wang, *Large families of elliptic curves ordered by conductor*, Compos. Math. **157** (2021), 1538–1583.
- A. Cowan, *Conductor distributions of elliptic curves*, 2024 ([arXiv:2408.09745v3](https://arxiv.org/abs/2408.09745v3)).
- Yu. I. Manin, *On cubic congruences to a prime modulus*, Izv. Akad. Nauk SSSR Ser. Mat. **20** (1956), 673–678.
- J.-F. Mestre, *Formules explicites et minorations de conducteurs de variétés algébriques*, Compos. Math. **58** (1986), 209–232.
- A. P. Ogg, *Elliptic curves and wild ramification*, Amer. J. Math. **89** (1967), 1–21; T. Saito, *Conductor, discriminant, and the Noether formula of arithmetic surfaces*, Duke Math. J. **57** (1988), 151–173.
- OpenAI, *Vojta's conjecture and strong Bombieri–Lang* (Dec 11, 2026), *On the Birch and Swinnerton-Dyer conjecture for elliptic curves over $`\mathbb{Q}`$* (Dec 19, 2026), and *The Riemann hypothesis for elliptic curves over $`\mathbb{Q}`$ and their symmetric powers* (Dec 19, 2026) ([`openai/math`](https://github.com/openai/math), commit `25d68c071b48`).
