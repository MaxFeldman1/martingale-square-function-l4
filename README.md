# The sharp martingale square-function inequality in $`L^4`$

For real discrete-time martingales, the smallest constant in $`\|S_n\|_4\le K\|X_n\|_4`$ is **$`K=\sqrt{1+\sqrt 2}`$**. This repository proves both the inequality and sharpness in Lean 4.

[Theorem in Lean](P4/Final.lean) · [Detailed informal proof](PROOF.md) · [Build instructions](#verifying)

## The problem

Let $`(X_j)_{j\ge0}`$ be a real martingale on a probability space $`(\Omega,\mathcal A,\mathbb P)`$ with respect to any filtration $`(\mathcal F_j)`$. Write $`d_j=X_j-X_{j-1}`$ for the increments. Define the accumulated squared increments, including the initial value, by

```math
T_n := X_0^2 + \sum_{j=1}^{n} d_j^2.
```

The martingale square function is $`S_n=\sqrt{T_n}`$. The question is the best constant $`C`$ in

```math
\mathbb E T_n^2  \le  C \mathbb E X_n^4 .
```

## Statement

**Theorem.** For every martingale with $`X_n\in L^4`$,

```math
\boxed{ \mathbb E T_n^2 \le (1+\sqrt2)^2 \mathbb E X_n^4 },\qquad (1+\sqrt2)^2=3+2\sqrt2 .
```

The constant is sharp. For every $`C<(1+\sqrt2)^2`$ there is a martingale $`X`$ on a finite probability space with $`X_0=0`$ and $`\mathbb E\,T_N^2>C\,\mathbb E\,X_N^4`$.

No symmetry is assumed on the increments. The upper bound holds for arbitrary martingales, so the jumps may be asymmetric and of any size. The extremal examples use exactly such jumps: a small outward step $`x\mapsto (1+h)x`$ taken with probability $`\frac{2}{2+h}`$, and a rare reversal $`x\mapsto -x`$ (a jump of $`-2x`$) taken with probability $`\frac{h}{2+h}`$.

## Intuition

* **Upper bound.** Use the potential $`U(x,t)=t^2-2tx^2-x^4`$ which is quadratic in $`t`$ and $`x^2`$. Evaluated at $`(X_j,T_j)`$, it is a supermartingale. One exact identity shows its drift is the sum of a term with conditional mean zero and a nonpositive term. A second identity, $`\big(1+\tfrac1{\sqrt2}\big)U-(t^2-c^2x^4)=\tfrac1{\sqrt2}(t-cx^2)^2`$ with $`c=1+\sqrt2`$, turns $`\mathbb E\,U\le0`$ into the inequality.
* **Sharpness.** The two squares in the proof suggest how to make the inequality nearly tight. A sign flip makes the one-step loss vanish, but it increases $`T/X^2`$ by four. Between flips, small outward steps bring that ratio back down. We freeze the process when the ratio first falls below a threshold close to $`1+\sqrt2`$. The key is to prove that the fourth moment grows without bound, making the cost of entering this regime negligible.

## Informal proof

Throughout $`c=1+\sqrt2`$. A fully detailed version with every computation is in [PROOF.md](PROOF.md).

### Upper bound

Since $`X_j=\mathbb E[X_n\mid\mathcal F_j]`$, Jensen gives $`X_j\in L^4`$ for all $`j\le n`$, so $`T_j\in L^2`$. Put $`U(x,t)=t^2-2tx^2-x^4`$. Direct expansion gives, for all reals $`x,t,d`$,

```math
U(x+d,t+d^2)-U(x,t)=-4x(t+x^2) d-2d^2(2x+d)^2 .
```

Apply this with $`x=X_{j-1}`$, $`t=T_{j-1}`$, $`d=d_j`$. The factor $`X_{j-1}(T_{j-1}+X_{j-1}^2)`$ is $`\mathcal F_{j-1}`$-measurable and in $`L^{4/3}`$, while $`d_j\in L^4`$ has zero conditional mean. So the first term has expectation $`0`$ and the second is $`\le0`$. Hence $`\mathbb E\,U(X_n,T_n)\le \mathbb E\,U(X_0,X_0^2)=-2\mathbb E X_0^4\le0`$. Finally

```math
\mathbb E\big[T_n^2-c^2X_n^4\big]=\Big(1+\tfrac1{\sqrt2}\Big)\mathbb E U(X_n,T_n)-\tfrac1{\sqrt2} \mathbb E (T_n-cX_n^2)^2\le0 .
```

### Sharpness

Fix $`0<h<1/4`$. Consider the Markov dynamics on states $`(x,t)`$ (current value, current $`T`$):

```math
\text{up: }(x,t)\to\big((1+h)x,\ t+h^2x^2\big)\ \text{w.p. }\tfrac2{2+h},\qquad
\text{flip: }(x,t)\to\big(-x,\ t+4x^2\big)\ \text{w.p. }\tfrac h{2+h}.
```

The first coordinate is a martingale. Set $`\delta=\frac{2h(2+h)}{2+2h+h^2}`$, $`b=1+\sqrt{2-\delta}`$ and $`a=b/(1+h)^2`$, so $`a\to c`$ as $`h\to0`$. Declare a state *frozen* if $`t\le bx^2`$ and *active* otherwise, and stop moving at frozen states.

Start the subtree at $`(x_0,5)`$ with $`|x_0|=1`$. Two facts control its evolution.

1. The modified potential $`V=U+\delta x^4`$ is a **martingale** on active states, because $`\mathbb E[x'^4]-x^4=kx^4`$ with $`k=2((1+h)^4-1)/(2+h)`$ and $`\delta k=4h^2(2+h)`$, which cancels the drift $`-4h^2(2+h)x^4`$ of $`U`$. On frozen states $`V\le0`$ (a quadratic in $`t/x^2`$ with negative smaller root), and always $`\tfrac12t^2-3x^4\le V\le t^2`$.
2. Every state reached has $`t\ge ax^2`$. A node becomes frozen only by moving from an active parent with $`t>bx^2`$, and one step of the dynamics loses at most the factor $`(1+h)^2`$ in this comparison. Therefore $`T\ge aX^2`$ and $`\mathbb E\,T_n^2\ge a^2\,\mathbb E X_n^4`$ along the whole process.

**Unboundedness of $`\mathbb E X_n^4`$.** Let $`F_n=\mathbb E X_n^4`$, $`G_n=\mathbb E T_n^2`$ and $`A_n=\{\text{depth-}n\text{ node active}\}`$. Then $`F_n`$ and $`G_n`$ are nondecreasing, because $`T_n`$ only grows and $`F_{n+1}-F_n=k\,\mathbb E[\mathbf 1_{A_n}X_n^4]\ge0`$. Suppose $`F_n`$ stayed bounded. We derive a contradiction in three steps, using only bounded monotone sequences.

* The series $`\sum_n k\,\mathbb E[\mathbf 1_{A_n}X_n^4]`$ converges. Since $`|X_n|\ge1`$, this gives $`\mathbb P(A_n)\to0`$.
* The bound $`14+\delta=\mathbb E V\ge\tfrac12G_n-3F_n`$ shows $`G_n`$ is bounded, so $`G_n\uparrow G_\infty<\infty`$.
* Since $`V\le0`$ on frozen states and $`V\le t^2`$, we get $`14+\delta=\mathbb E V\le\mathbb E[\mathbf 1_{A_n}T_n^2]`$. For $`n\ge m`$ this is at most $`(G_n-G_m)+M_m\,\mathbb P(A_n)`$, where $`M_m`$ is the largest value of $`T_m^2`$ among the finitely many depth-$`m`$ nodes. Letting $`n\to\infty`$ and then $`m\to\infty`$ gives $`14+\delta\le0`$, which is absurd.

So $`F_n\to\infty`$. (No optional stopping and no infinite tree are used. Everything lives on finite trees, which is what the formalization needs.)

**Conclusion.** Attach this subtree, run for $`n`$ steps, to a short fixed prefix ($`X_0=0`$, $`X_1=\pm1`$, then $`X_2\in\{-X_1,3X_1\}`$ with probability $`\tfrac12`$ each, $`T_2=5`$, with the $`3X_1`$ branch frozen). Then

```math
\frac{\mathbb E T^2}{\mathbb E X^4}=\frac{25+G_n}{81+F_n}\ge\frac{25+a^2F_n}{81+F_n}\xrightarrow[n\to\infty]{}a^2 .
```

Letting $`h\downarrow0`$ gives $`a\to1+\sqrt2`$, so no constant below $`(1+\sqrt2)^2`$ works.

## The Lean formalization

The final theorem is `P4.main` in [`P4/Final.lean`](P4/Final.lean), stating both directions. The first conjunct is the inequality for martingales in Mathlib's sense with `MemLp (X n) 4 μ`, and the second is sharpness on a finite product space `Fin N → Bool` with the prefix filtration.

| File | Content |
|---|---|
| [`P4/Poly.lean`](P4/Poly.lean) | Polynomial identities for $`U`$ |
| [`P4/Upper.lean`](P4/Upper.lean) | Integrability and the upper bound (`upper_bound`) |
| [`P4/Indep.lean`](P4/Indep.lean) | Product Bernoulli measure on `Fin N → Bool` |
| [`P4/Proc.lean`](P4/Proc.lean), [`P4/Proc2.lean`](P4/Proc2.lean), [`P4/Gen.lean`](P4/Gen.lean) | Finite-tree processes, filtration, martingale property, expectation operators |
| [`P4/Tail.lean`](P4/Tail.lean) | The dynamics, constants $`\delta,k,b`$ and the potential $`V`$ |
| [`P4/Prop5.lean`](P4/Prop5.lean) | Unboundedness of $`\mathbb E X_n^4`$ (`F_unbounded`) |
| [`P4/Full.lean`](P4/Full.lean), [`P4/Main.lean`](P4/Main.lean) | Embedding into a finite martingale and the sharpness theorem (`sharp`) |
| [`P4/Final.lean`](P4/Final.lean) | Combined statement `main` and axiom check |

## Verifying

Requires [`elan`](https://github.com/leanprover/elan). The toolchain ([`lean-toolchain`](lean-toolchain)) and the Mathlib revision ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)) are pinned.

```sh
lake exe cache get              # download prebuilt Mathlib
lake build                      # build TauCeti and P4
lake env lean P4/Final.lean     # re-check the main theorem and print its axioms
```

The last command should print
```
'P4.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```
which is the standard axiom set of Lean and Mathlib, with no `sorryAx`.

## Vendored dependency

The directory [`TauCeti/`](TauCeti) holds three unmodified source files taken from [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) at commit `d5573ad059a8028aea4cb19c15fa53e5197803b2`:

* `TauCeti/Probability/Moments/CondVar.lean`
* `TauCeti/Probability/Martingale/Basic.lean`
* `TauCeti/Probability/Process/Filtration/Comp.lean`

They are distributed under the Apache License 2.0, see [`TauCeti/LICENSE`](TauCeti/LICENSE).
