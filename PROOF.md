# Sharp constant in $`\mathbb E\,T_n^2\le C\,\mathbb E X_n^4`$

This note gives the complete informal proof that the optimal constant is $`C=(1+\sqrt2)^2=3+2\sqrt2`$. The formalization in Lean 4 follows the same route (see the [README](README.md)).

**Theorem.** Let $`(X_j)_{0\le j\le n}`$ be a real martingale on a probability space with any filtration, and assume $`X_n\in L^4`$. Put $`d_j=X_j-X_{j-1}`$ and

```math
T_j=X_0^2+\sum_{i=1}^{j} d_i^2 .
```

Then

```math
\mathbb E T_n^2\le(1+\sqrt2)^2 \mathbb E X_n^4 .
```

The constant cannot be lowered. For every $`\varepsilon>0`$ there are a finite probability space, a prefix filtration and a martingale with $`X_0=0`$ and $`\mathbb E\,T_N^2>\big((1+\sqrt2)^2-\varepsilon\big)\,\mathbb E\,X_N^4`$.

Throughout, $`c=1+\sqrt2`$, so $`c^2=3+2\sqrt2`$.

---

## 1. Upper bound

**Integrability.** Since $`X_j=\mathbb E[X_n\mid\mathcal F_j]`$, conditional Jensen gives $`\mathbb E X_j^4\le \mathbb E X_n^4<\infty`$. Hence every $`d_j\in L^4`$, so $`d_j^2\in L^2`$, $`T_j\in L^2`$ and $`T_j^2\in L^1`$.

**Potential.** Define

```math
U(x,t)=t^2-2tx^2-x^4 .
```

**Lemma 1.** For all reals $`x,t,d`$,

```math
U(x+d, t+d^2)-U(x,t)=-4x(t+x^2) d-2d^2(2x+d)^2 .
```

*Proof.* Expanding,
$`(t+d^2)^2=t^2+2td^2+d^4`$,
$`-2(t+d^2)(x+d)^2=-2tx^2-4txd-2td^2-2d^2x^2-4xd^3-2d^4`$, and
$`-(x+d)^4=-x^4-4x^3d-6x^2d^2-4xd^3-d^4`$.
Subtracting $`U(x,t)`$ and collecting terms leaves $`-4txd-4x^3d-8x^2d^2-8xd^3-2d^4`$. This equals $`-4x(t+x^2)d-2d^2(2x+d)^2`$. ∎

**Step.** Fix $`j`$ and put $`x=X_{j-1}`$, $`t=T_{j-1}`$, $`d=d_j`$. The variable $`Y:=X_{j-1}(T_{j-1}+X_{j-1}^2)`$ is $`\mathcal F_{j-1}`$-measurable and lies in $`L^{4/3}`$ by Hölder, since $`X_{j-1}\in L^4`$, $`T_{j-1}+X_{j-1}^2\in L^2`$ and $`\tfrac14+\tfrac12=\tfrac34`$. As $`d_j\in L^4`$ we get $`Yd_j\in L^1`$ and

```math
\mathbb E[Yd_j]=\mathbb E\big[Y \mathbb E[d_j\mid\mathcal F_{j-1}]\big]=0 .
```

The other term in Lemma 1 is $`\le 0`$. So $`\mathbb E\,U(X_j,T_j)\le \mathbb E\,U(X_{j-1},T_{j-1})`$, with all terms integrable. At the start $`T_0=X_0^2`$, so $`U(X_0,T_0)=-2X_0^4\le0`$. Therefore

```math
\mathbb E U(X_n,T_n)\le -2 \mathbb E X_0^4\le 0. \tag{1}
```

**Lemma 2.** For all reals $`x,t`$,

```math
\Big(1+\tfrac1{\sqrt2}\Big)U(x,t)-\big(t^2-c^2x^4\big)=\tfrac1{\sqrt2} (t-cx^2)^2 .
```

*Proof.* Compare coefficients. For $`t^2`$: $`1+\frac1{\sqrt2}-1=\frac1{\sqrt2}`$. For $`tx^2`$: $`-2-\sqrt2`$ on the left and $`-\frac{2c}{\sqrt2}=-\sqrt2-2`$ on the right. For $`x^4`$: using $`c^2=3+2\sqrt2`$ and $`2\sqrt2=4/\sqrt2`$, the left side is $`-1-\frac1{\sqrt2}+c^2=2+\frac3{\sqrt2}`$ and the right side is $`\frac{c^2}{\sqrt2}=\frac3{\sqrt2}+2`$. ∎

Take expectations in Lemma 2 at $`(x,t)=(X_n,T_n)`$ and use (1):

```math
\mathbb E\big[T_n^2-c^2X_n^4\big]=\Big(1+\tfrac1{\sqrt2}\Big)\mathbb E U(X_n,T_n)-\tfrac1{\sqrt2} \mathbb E (T_n-cX_n^2)^2\le0 .\qquad\blacksquare
```

---

## 2. Sharpness

### 2.1 Tree martingales on a finite space

Let $`\Omega_N=\{0,1\}^N`$ with the prefix filtration $`\mathcal F_j=\sigma(\omega_1,\dots,\omega_j)`$. A *tree martingale* is specified by a start value $`x_\varnothing`$ and, for each node $`v\in\{0,1\}^j`$ with $`j<N`$, a probability $`p_v\in[0,1]`$ and two child values $`x_{v1},x_{v0}`$ with

```math
p_v x_{v1}+(1-p_v) x_{v0}=x_v .
```

Give a leaf $`\omega`$ the weight $`P(\omega)=\prod_j q_j`$, where $`q_j=p_{\omega_{<j}}`$ if $`\omega_j=1`$ and $`q_j=1-p_{\omega_{<j}}`$ if $`\omega_j=0`$. These weights sum to $`1`$, and $`X_j(\omega)=x_{\omega_{\le j}}`$ is a martingale for $`\mathcal F_j`$ because the conditional law of $`\omega_{j+1}`$ given the prefix is $`(p,1-p)`$. Everything is bounded, so $`L^4`$ is automatic. A node to be *frozen* keeps the same branch probabilities as other nodes at that depth and gets duplicated values $`x_{v1}=x_{v0}=x_v`$. A subtree may be hung at any node, and leaf weights multiply along paths.

We also track $`T_j`$ along the tree. A function $`\Phi(X_j,T_j)`$ has expectation computed recursively by averaging over the two children at each node.

### 2.2 The dynamics

Fix $`0<h<\tfrac14`$. From a state $`(x,t)`$ with $`x\neq0`$ and $`t\ge0`$ there are two moves:

```math
\text{up: }\ \big((1+h)x,\ t+h^2x^2\big)\ \text{ with probability }\tfrac{2}{2+h},\qquad
\text{flip: }\ \big(-x,\ t+4x^2\big)\ \text{ with probability }\tfrac{h}{2+h}.
```

The jumps are asymmetric: a small outward move $`hx`$ is likely, and a large reversal $`-2x`$ is rare. The new first coordinate has mean $`\frac{2(1+h)x-hx}{2+h}=x`$, so this is a martingale move, and the squared increments are $`h^2x^2`$ and $`(-2x)^2=4x^2`$, which matches the update of $`t`$.

Define the constants

```math
\delta=\frac{2h(2+h)}{2+2h+h^2},\quad k=\frac{2\big((1+h)^4-1\big)}{2+h},\quad V=U+\delta x^4,\quad b=1+\sqrt{2-\delta},\quad a=\frac{b}{(1+h)^2}.
```

Because $`h<\tfrac14<\sqrt3-1`$ we have $`0<\delta<1`$. Also $`b<1+\sqrt2<5`$, hence $`a<5`$.

**Lemma 3 (mean increments).** Let $`(x',t')`$ be the new state. Then
(i) $`\mathbb E[x'^4]-x^4=k\,x^4`$,
(ii) $`\mathbb E[U(x',t')]-U(x,t)=-4h^2(2+h)\,x^4`$,
(iii) $`\delta k=4h^2(2+h)`$, and hence $`\mathbb E[V(x',t')]=V(x,t)`$.

*Proof.* (i) $`\frac{2(1+h)^4+h}{2+h}-1=\frac{2(1+h)^4-2}{2+h}`$.
(ii) Apply Lemma 1. The up move has $`d=hx`$ and contributes $`-4hx^2(t+x^2)-2h^2x^4(2+h)^2`$. The flip has $`d=-2x`$, so $`2x+d=0`$, and contributes $`+8x^2(t+x^2)`$. Weighting by $`\frac2{2+h}`$ and $`\frac h{2+h}`$, the linear parts cancel ($`\frac{-8h+8h}{2+h}=0`$) and the quadratic part is $`\frac{2}{2+h}\cdot(-2h^2(2+h)^2x^4)=-4h^2(2+h)x^4`$.
(iii) $`(1+h)^4-1=\big((1+h)^2-1\big)\big((1+h)^2+1\big)=h(2+h)(2+2h+h^2)`$, so
$`\delta k=\frac{2h(2+h)}{2+2h+h^2}\cdot\frac{2h(2+h)(2+2h+h^2)}{2+h}=4h^2(2+h)`$. Then (i) and (ii) give $`\mathbb E V'-V=-4h^2(2+h)x^4+\delta k x^4=0`$. ∎

**Lemma 4 (frozen region).** If $`x\ne0`$ and $`0\le t\le bx^2`$ then $`V(x,t)\le0`$. Moreover for all $`x,t`$ we have $`V\le t^2`$ and $`V\ge \tfrac12t^2-3x^4`$.

*Proof.* Write $`r=t/x^2`$. Then $`V=x^4\big(r^2-2r-(1-\delta)\big)`$, a quadratic in $`r`$ with roots $`1\pm\sqrt{2-\delta}`$. Since $`\delta<1`$ the smaller root is negative, so $`V\le0`$ for $`0\le r\le b`$. Next, $`V\le t^2`$ because $`-2tx^2-(1-\delta)x^4\le0`$. Finally $`-2tx^2\ge-\tfrac12t^2-2x^4`$ gives $`V\ge t^2-\tfrac12t^2-2x^4-x^4`$. ∎

### 2.3 The subtree $`\mathcal S(x_0)`$ for $`|x_0|=1`$

The root is the state $`(x_0,5)`$ at depth $`0`$. A node $`(x,t)`$ is *active* if $`t>bx^2`$ and *frozen* otherwise. Active nodes branch by the two moves of 2.2. Frozen nodes get a single duplicated child with the same state. The root is active because $`b<5`$. Truncating at depth $`n`$ gives a tree martingale as in 2.1. Let $`A_n`$ be the event that the depth-$`n`$ node is active, and put $`F_n=\mathbb E X_n^4`$ and $`G_n=\mathbb E T_n^2`$. Since $`|x|`$ is only ever multiplied by $`1+h`$ or kept, $`|X_n|\ge1`$ throughout.

**Facts.**

* **(a)** $`\mathbb E\,V(X_n,T_n)=V(x_0,5)=14+\delta`$ for every $`n`$. Active nodes preserve the mean of $`V`$ by Lemma 3(iii) and frozen nodes are constant. Here $`V(x_0,5)=25-10-1+\delta`$.
* **(b)** $`F_{n+1}-F_n=k\,\mathbb E[\mathbf 1_{A_n}X_n^4]\ge0`$ by Lemma 3(i), so $`F_n`$ is nondecreasing.
* **(c)** $`T_n\ge aX_n^2`$ at every node, hence $`G_n\ge a^2F_n`$. An active node has $`t>bx^2\ge ax^2`$. A newly frozen node is a child of an active parent $`(x,t)`$ with $`t>bx^2`$. Its up child $`(x',t')`$ has $`t'\ge t>bx^2=a\,(1+h)^2x^2=ax'^2`$, and its flip child has $`t'>t>bx^2=bx'^2\ge ax'^2`$. Frozen nodes then stay constant.
* **(d)** $`G_n`$ is nondecreasing, since $`T_n`$ is pathwise nondecreasing.

**Proposition 5.** $`F_n\to\infty`$ as $`n\to\infty`$.

*Proof.* Suppose not. Since $`F_n`$ is nondecreasing it is then bounded and converges.

*Step 1.* By (b), $`\sum_n k\,\mathbb E[\mathbf 1_{A_n}X_n^4]<\infty`$, so $`\mathbb E[\mathbf 1_{A_n}X_n^4]\to0`$. As $`X_n^4\ge1`$, this gives $`P(A_n)\to0`$.

*Step 2.* By (a) and Lemma 4, $`14+\delta=\mathbb E V\ge \tfrac12G_n-3F_n`$. So $`G_n\le 2(14+\delta+3F_n)`$ is bounded, and by (d) it converges to some $`G_\infty<\infty`$.

*Step 3.* By (a), Lemma 4 ($`V\le0`$ at frozen nodes, $`V\le t^2`$ everywhere),

```math
14+\delta=\mathbb E V(X_n,T_n)\le \mathbb E[\mathbf 1_{A_n}V]\le \mathbb E[\mathbf 1_{A_n}T_n^2].
```

For $`n\ge m`$ we have $`T_n^2\ge T_m^2`$ pathwise, so

```math
\mathbb E[\mathbf 1_{A_n}T_n^2]\le \mathbb E[\mathbf 1_{A_n}(T_n^2-T_m^2)]+\mathbb E[\mathbf 1_{A_n}T_m^2]\le (G_n-G_m)+M_m P(A_n),
```

where $`M_m`$ is the maximum of $`T_m^2`$ over the finitely many depth-$`m`$ nodes. Let $`n\to\infty`$ and use Step 1 to get $`14+\delta\le G_\infty-G_m`$. Now let $`m\to\infty`$. Since $`G_m\to G_\infty`$ this gives $`14+\delta\le0`$, a contradiction. ∎

The argument uses only bounded monotone sequences on finite trees. No infinite tree, optional stopping theorem or limiting measure is needed.

### 2.4 Embedding and conclusion

Build a tree martingale on $`\Omega_{n+2}`$ as follows. Start with $`X_0=0`$, $`T_0=0`$. Let $`X_1=s\in\{\pm1\}`$ with probability $`\tfrac12`$ each, so $`T_1=1`$. Then $`X_2\in\{-s,\,3s\}`$ with probability $`\tfrac12`$ each (the mean is $`s`$), and both have $`T_2=1+4=5`$. On the branch $`3s`$ freeze, so $`X=3s`$ and $`T=5`$ until the end. On the branch $`-s`$ hang the subtree $`\mathcal S(-s)`$, whose root state is $`(-s,5)`$ with $`|{-s}|=1`$, run for $`n`$ further steps. All dynamics depend on $`x`$ only through $`x^2`$ and the sign, so both values of $`s`$ give the same numbers $`F_n,G_n`$. Therefore

```math
\mathbb E X_{n+2}^4=\tfrac12\big(81+F_n\big),\qquad \mathbb E T_{n+2}^2=\tfrac12\big(25+G_n\big),
```

and by (c) and Proposition 5

```math
\frac{\mathbb E T_{n+2}^2}{\mathbb E X_{n+2}^4}=\frac{25+G_n}{81+F_n}\ge\frac{25+a^2F_n}{81+F_n}\xrightarrow[n\to\infty]{}a^2 .
```

So any admissible constant $`C`$ satisfies $`C\ge a(h)^2`$ for every $`h\in(0,\tfrac14)`$. As $`h\downarrow0`$ we have $`\delta\to0`$, $`b\to1+\sqrt2`$ and $`a=b/(1+h)^2\to1+\sqrt2`$. Hence $`C\ge(1+\sqrt2)^2`$. ∎

Together with Section 1, the optimal constant is exactly $`(1+\sqrt2)^2`$.

*Remark.* The hypothesis $`h<\tfrac14`$ is used only to ensure $`0<\delta<1`$ (which holds whenever $`h<\sqrt3-1`$) for $`h>0`$. The root is active because $`b<5`$.
