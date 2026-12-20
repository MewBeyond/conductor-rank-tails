# Rank tails in Lean 4

This directory verifies finite and analytic implications for short Weierstrass models. It uses **Lean 4.24.0** and **Mathlib v4.24.0**. The project imports only library modules and the proof files listed by the verifier.

## Statements

An integral pair $(A,B)$ represents $y^2=x^3+Ax+B$. The domain requires $4A^3+27B^2\ne0$ and excludes every simultaneous divisibility $p^4\mid A$, $p^6\mid B$. Put

$$
H=\max(4|A|^3,27B^2),\qquad
T_P(X,R)=X^{-5/6}\#\{E:P(E)<X,\ r(E)\ge R\}.
$$

The conclusions quantify uniformly over real $X\ge3$ and integers $R\ge2$. For every $\varepsilon>0$,

$$
\begin{aligned}
T_H(X,R)&\ll_\varepsilon e^{-(1/4-\varepsilon)R\log R},\\
T_N(X,R)&\ll_\varepsilon e^{-(1/4-\varepsilon)R\log R}+X^{-1/18+\varepsilon},\\
T_N(X,R)&\ll_\varepsilon e^{-(1/9-\varepsilon)R\log R}.
\end{aligned}
$$

The corresponding normalized sums of $\exp(c r\log(2+r))$ are uniformly bounded for $0<c<1/4$ by height and $0<c<1/9$ by conductor.

All declarations below have prefix `Tails.`. [Conventions.lean](Conventions.lean) checks the statements with integer height, the ordinary Legendre symbol, direct sets of pairs and real powers. The two top-level entry points are `Standard.by_height` and `Standard.by_conductor`. [Check.lean](Check.lean) displays the input definitions, selected theorem types and the logical dependencies of every explicitly named proof.

| Conclusion | Formal entry points |
| --- | --- |
| Height tail and moment | `heightTail`, `heightMoment` |
| Mixed and uniform conductor tails | `conductorMixed`, `conductorTail` |
| Conductor moment | `conductorMoment` |
| Algebraic-rank versions | `algebraicHeight`, `algebraicConductor` |

## Precise mathematical boundary

The rank is integer-valued and nonnegative. The conductor datum assigns each valid pair a **positive divisor of $16|4A^3+27B^2|$**. This is visible in the dependent type `Conductor` and in `Standard.conductor_data`. Values away from the valid domain do not affect the ordering. The paper supplies the correspondence with isomorphism classes and the justification of this divisibility from reduction theory.

* [Models.lean](Tails/Models.lean) defines `EllipticRHExplicitBound`. The first clause is the explicit rank inequality for every cutoff $z\ge2$, with a common error constant. The second is the Mestre cutoff with arbitrary positive slack. [Mestre.lean](Tails/Mestre.lean) proves the second from the first by taking $z=R^2$. Thus `Standard.formula_iff` reduces the input to one inequality with an elementary Legendre sum. The paper derives it under elliptic RH, using only the first symmetric power.
* The conductor arguments add `JOPHeightTail` and `JOPLocalDensity`, defined in [Local.lean](Tails/Local.lean). The former is the exceptional-height and axis count from Jeong–Oh–Park, Proposition 3.2. Only the large-height part uses truncated Vojta. The latter is an arithmetic covering statement from their Lemma 4.2. It uses residues modulo $6^{10}d^2$, fractions of period $6^{10}d$, and convergence of $\sum_{d\ge1}d^{1-\eta}\rho_d$ for $0<\eta<1$. See `Standard.exceptional_iff` and `Standard.local_iff`. Neither input mentions rank. Appendix B also gives an independent elementary construction of a sufficient local cover on paper.
* `WeakBSD` is pointwise equality on valid pairs. Only the algebraic-rank transfer needs it.

The upstream RH, Vojta and BSD claims, the explicit formula for actual elliptic curves, the reduction-type interpretation of local traces and the two Jeong–Oh–Park inputs are outside the verified implications. The proofs include the Hasse inequality for the cubic character sum, exact singular formulas, CRT independence, finite orthogonality and all subsequent estimates. No elliptic curve tables or numerical computations enter these proofs.

## Reading the proof

| Step | Files and declarations |
| --- | --- |
| Polynomial degree argument | `Height`, `Kummer`, `Descent`, `Frobenius`, `Roots`, `Trace`. The conclusion is `traceSquare`. |
| Complete rows | `Rows`, `Period`, `CRT`. See `rowZero`, `rowBound`, `crtIndependent` and `Standard.legendre_period`. |
| Rank detector | `Chebyshev`, `PrimeSums`, `Score`, `Detect`. Includes `variance`, `omitted`, `detect`. |
| Positive weight | `Phase`, `Weight`, `Fejer`, `Transfer`. See `weightMajor`, `weightMass`, `massBound` and `Standard.fejer_kernel`. The last result gives the explicit squared modulus and orthogonality for complex functions on the integers. |
| Growing moment order | `Laplace`, `Moment`, `Short`, `Order`, `Markov`, `Rate`, `Progression`. `weightedMoment` allows arbitrary finite real probability weights and includes zero order and zero variance. Its uniform specialization `moment` enters `shortMoment`. See `shortInterval` for an arbitrary finite set of integer indices, including negative indices. |
| Boxes and normalization | `Count`, `Line`, `Boxes`, `HeightOrder`, `Tails`. The intermediate `Count` bounds every finite subset. `Count.finite` and `Count.ncard` pass to the full set. |
| Conductor geometry | `Strip`, `Width`, `Periods`, `Blocks`, `Budget`. Here $x=\log X$, $q=\log U$ and $0\le3q\le x$. |
| Summation and absorption | `Endpoints`, `StripEstimate`, `DyadicHeight`, `Discard`, `DyadicConductor`, `Absorb`. The internal slack $\eta$ gives a mixed saving $1/18-2\eta$ and a pure rate $1/9-16\eta$. |
| Moments and rank equality | `Partial`, `Exponential`, `Conclusions`. See `partialSummation` and `WeakBSD.transfer`. |

## Independent verification

Use a clean checkout with LF line endings. Supply an installed Lean 4.24.0 executable and the compiled Mathlib v4.24.0 module search path, including its packages. For example, from this directory, if `$MathlibRoot` names the matching Mathlib checkout with its cache already populated, run in PowerShell:

```powershell
$tool = (Get-Command lean -CommandType Application | Select-Object -First 1).Source
$paths = @((Join-Path $MathlibRoot '.lake/build/lib/lean'))
$paths += Get-ChildItem (Join-Path $MathlibRoot '.lake/packages') -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
& ./verify.ps1 -Lean $tool -MathlibPath ($paths -join [IO.Path]::PathSeparator)
```

Alternatively set `LEAN_PATH` to the library paths and use `./verify.ps1`. The search path must exclude previously built project objects. `./verify.ps1 -HashesOnly` checks the relative SHA-256 manifest without invoking Lean.

The normal run checks [files.sha256](files.sha256), creates a new empty directory under the sibling `work/` directory, and compiles 46 proof modules plus `Conventions.lean` with `--trust=0 -DwarningAsError=true`. It compiles `Check.lean` with the same flags, checks all 284 dependency reports against the source inventory, and runs [Kernel.lean](Kernel.lean). Temporary output is removed after the run.

The replay loads the library imports at trust level zero in a separate process, rejects project definitions already present there, and replays the 657 distinct project declarations, including 546 theorem entries with generated auxiliaries. The allowed logical foundations are `propext`, `Classical.choice` and `Quot.sound`. The resulting transcript must match [verify.log](verify.log) byte for byte. The two checking programs themselves are outside the 47 mathematical modules. The manifest covers every file here except itself. The `-Refresh` switch regenerates the reference log and manifest for maintainers and is unnecessary for independent verification.
