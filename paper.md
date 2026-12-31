---
title: "Reflected p-Sine Domination and Sharp Conditional Eigenvalue Ratio Curves for the Repulsive Dirichlet-Robin 1D p-Laplacian with Nonnegative Potentials"
description: "For the 1D p-Laplacian on the unit interval with Dirichlet left end, positive repulsive Robin parameter, and nonnegative L^1 potential, we determine the sharp supremum of the j-th eigenvalue above the free ground threshold via reflected p-sine domination, proving unattainment above threshold, barrier sharpness, monotonicity, and the Dirichlet jump."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
  - \def\UrlBreaks{\do\/\do-\do_}
  - \setlength{\emergencystretch}{1.5em}
header_title: "Repulsive Dirichlet-Robin 1D p-Laplacian"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Consider the one-dimensional $p$-Laplacian eigenvalue problem on $[0,1]$ ($p\in(1,\infty)$) with a Dirichlet condition $u(0)=0$, a repulsive Robin condition $|u'(1)|^{p-2}u'(1)+\alpha |u(1)|^{p-2}u(1)=0$ ($\alpha>0$), and a nonnegative potential $V\in L^1_+([0,1])$. Unlike the attractive or Dirichlet regimes, positive $\alpha$ pushes the generalized $p$-Prüfer endpoint phase into the second quadrant $(\pi_p/2,\pi_p)$, where standard first-quadrant sine-chord bounds fail. We prove a reflected $p$-sine domination lemma, $|\sin_p(rx)|\le r\sin_p(x)$ for all $p>1$, every integer $j\ge 2$, every real $r\ge j$, and all $x\in[0,j\pi_p/r]$, with strict inequality on $(0,j\pi_p/r)$ when $r>1$. Combining this with an integrable Lipschitz comparison of $p$-Prüfer phases determines the exact sharp conditional supremum at fixed ground eigenvalue $\lambda_1(V)=L=(p-1)k^p>\lambda_1(0;\alpha,p)$: for every integer $j\ge 2$, $\sup\{\lambda_j(V):\lambda_1(V)=L\}=L\,r_*(k;\alpha,p,j)^p$, where $r_*\in(j,2j-1)$ is the unique positive root of $rF(k)=(j-1)\pi_p+F(rk)$ and $F(k)=\pi_p-\arctan_p(k/\alpha^{1/(p-1)})$. The supremum is unattained in $L^1_+([0,1])$ and sharply approached by left step barriers $H\mathbf{1}_{[0,b_H]}$ as $H\to\infty$. Moreover, $r_*$ increases strictly with $k$ toward $2j-1$ at rate $O(k^{1-p})$, yielding the unrestricted ratio supremum $(2j-1)^p$ for every finite $\alpha\ge 0$ and a discontinuous drop to $j^p$ at the Dirichlet limit $\alpha=\infty$. The core structural lemmas are formalized in Lean 4 (`lean/RepulsivePLaplacian/Basic.lean`) without `sorry`, backed by a zero-libm C99 rational interval certifier, and numerical checks.

**Keywords.** $p$-Laplacian, eigenvalue ratios, Dirichlet-Robin boundary conditions, generalized Prüfer phase, reflected sine domination, Lean 4.

**MSC 2020.** 34L15 (primary); 34B15, 34L40, 47J10 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822569](https://doi.org/10.5281/zenodo.25822569). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Problem formulation and boundary geometry {#sec.problem}

Fix $p\in(1,\infty)$, a repulsive boundary stiffness $\alpha>0$, and a nonnegative potential $V\in L^1_+([0,1])$. We study the one-dimensional $p$-Laplacian eigenvalue problem on $[0,1]$,
$$-(|u'|^{p-2}u')' + V(x)|u|^{p-2}u = \lambda|u|^{p-2}u, \qquad x\in(0,1), \tag{1}$$
subject to the mixed Dirichlet-Robin boundary conditions
$$u(0)=0, \qquad |u'(1)|^{p-2}u'(1)+\alpha |u(1)|^{p-2}u(1)=0. \tag{2}$$
By a weak solution of (1)-(2) we mean $u\in W^{1,p}(0,1)$ with $u(0)=0$ and $u\not\equiv 0$ satisfying
$$\int_0^1 |u'|^{p-2}u'\varphi'\,dx + \int_0^1 V|u|^{p-2}u\varphi\,dx + \alpha|u(1)|^{p-2}u(1)\varphi(1) = \lambda\int_0^1 |u|^{p-2}u\varphi\,dx \tag{3}$$
for all $\varphi\in W^{1,p}(0,1)$ with $\varphi(0)=0$. Since $V\in L^1_+([0,1])$, any eigenfunction satisfies $u\in C^1([0,1])$ with $|u'|^{p-2}u'\in W^{1,1}(0,1)$. Following the half-linear framework of Elbert [Elb79], the Sturm-Liouville and Prüfer oscillation theory of Binding and Drábek [BD03], and the global bifurcation perspective of del Pino and Manásevich [DM91], Lemma \ref{lem:prufer} below establishes directly for (1)-(2) with $V\in L^1_+([0,1])$ an unbounded, strictly increasing sequence of simple variational eigenvalues
$$0 < \lambda_1(V;\alpha,p) < \lambda_2(V;\alpha,p) < \cdots < \lambda_j(V;\alpha,p) < \cdots,$$
where the $j$-th eigenfunction $u_j$ has exactly $j-1$ simple zeros in $(0,1)$ and satisfies $u_j(1)\neq 0$.

For $p>1$, let $\sin_p$ be the unique $C^1$ solution of the half-linear initial value problem
$$-(|\sin_p'|^{p-2}\sin_p')' = (p-1)|\sin_p|^{p-2}\sin_p, \qquad \sin_p(0)=0,\quad \sin_p'(0)=1, \tag{4}$$
and write $\cos_p(x):=\sin_p'(x)$. Define the $p$-arctan function and the generalized half-period by
$$\arctan_p(t) := \int_0^t \frac{ds}{1+s^p}\quad(t\ge 0), \qquad \pi_p := 2\arctan_p(\infty) = \frac{2\pi/p}{\sin(\pi/p)}. \tag{5}$$
Set $A := \alpha^{1/(p-1)} > 0$, write each positive eigenvalue in wavenumber coordinates $\lambda = (p-1)k^p$ with $k>0$, and introduce the repulsive endpoint phase
$$F(k) := \pi_p - \arctan_p\!\left(\frac{k}{A}\right) \in \left(\frac{\pi_p}{2},\, \pi_p\right). \tag{6}$$
In the attractive regime ($\alpha < 0$), the endpoint phase falls in $(0,\pi_p/2)$, where the chord concavity bound $\sin_p(rx)\le r\sin_p(x)$ holds on $[0,\pi_p/2]$ whenever $rx\le\pi_p/2$ or simply by $|\sin_p|\le 1$. Here $\alpha>0$ pushes the ground endpoint phase $\theta_1(1)=F(k)$ strictly into the second quadrant $(\pi_p/2,\pi_p)$, where $\sin_p(x)$ decreases back toward zero and elementary first-quadrant concavity fails near $x=\pi_p$. Overcoming this obstruction requires a reflected comparison across $x=\pi_p/2$.

## Main results {#sec.results}

Our first theorem resolves the second-quadrant bottleneck uniformly for all $p>1$ and all $r\ge j\ge 2$.

```{=latex}
\begin{theorem}[Reflected $p$-sine domination]\label{thm:domination}
```

For every $p\in(1,\infty)$, every integer $j\ge 2$, every real $r\ge j$, and every $x\in[0, j\pi_p/r]$,
$$|\sin_p(rx)| \le r\,\sin_p(x). \tag{7}$$
Moreover, whenever $r>1$, the inequality is strict for all $x\in(0, j\pi_p/r)$; if $r>j$, it is also strict at $x=j\pi_p/r$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.domination
label: PROVED
-->

Using Theorem \ref{thm:domination} inside a generalized $p$-Prüfer phase comparison yields the exact fixed-ground conditional supremum curve above the unperturbed free ground eigenvalue $\lambda_1(0;\alpha,p) = (p-1)k_{1,0}^p$ (where $k_{1,0}=k_{1,0}(\alpha,p)>0$ solves $k_{1,0}=F(k_{1,0})$) for every integer eigenvalue index $j\ge 2$.

```{=latex}
\begin{theorem}[Sharp fixed-ground conditional curve]\label{thm:conditional}
```

Let $p\in(1,\infty)$, $\alpha>0$, $A=\alpha^{1/(p-1)}$, and let $j\ge 2$ be an integer. Fix any ground eigenvalue level $L=(p-1)k^p > \lambda_1(0;\alpha,p) = (p-1)k_{1,0}^p$, so that $k>k_{1,0}$, $k>F(k)$, and $F(k)/k\in(0,1)$. Then:

1. The transcendental equation
   $$r\,F(k) = (j-1)\pi_p + F(rk) \tag{8}$$
   admits a unique positive root $r_* = r_*(k;\alpha,p,j)$, and this root lies strictly in $(j,\, 2j-1)$.
2. Every potential $V\in L^1_+([0,1])$ with $\lambda_1(V;\alpha,p)=L$ satisfies the strict bound
   $$\lambda_j(V;\alpha,p) < L\,r_*(k;\alpha,p,j)^p. \tag{9}$$
3. The supremum is sharp and unattained in $L^1_+([0,1])$:
   $$\sup\big\{\lambda_j(V;\alpha,p) : V\in L^1_+([0,1]),\ \lambda_1(V;\alpha,p)=L\big\} = L\,r_*(k;\alpha,p,j)^p. \tag{10}$$
   Specifically, for each sufficiently large $H>0$ there exists a unique $b_H\in(1-F(k)/k,1)$ such that the left step barrier $V_H := H\mathbf{1}_{[0,b_H]}$ satisfies $\lambda_1(V_H;\alpha,p)=L$, and as $H\to\infty$,
   $$b_H = 1 - \frac{F(k)}{k} + O(H^{-1/p}), \qquad \lambda_j(V_H;\alpha,p) = L\,r_*(k;\alpha,p,j)^p - O(H^{-1/p}). \tag{11}$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.conditional
label: PROVED
-->

At the lower threshold $L=\lambda_1(0;\alpha,p)$, nonnegativity of $V$ and positivity of the ground state on $(0,1]$ force $V=0$ a.e., so $\lambda_j(V)=\lambda_j(0)=L\,r_*(k_{1,0};\alpha,p,j)^p$ is attained uniquely by the zero potential. For every $L>\lambda_1(0;\alpha,p)$, the supremum is strictly unattained in $L^1_+([0,1])$, while our constructed left step barriers $V_H$ form one maximizing family whose support approaches $[0, 1-F(k)/k]$ and pushes the $j$-th eigenfunction onto the surviving free interval $[1-F(k)/k,1]$ of length $F(k)/k$.

Next we establish exact monotonicity of the conditional ratio curve with respect to the ground energy and boundary stiffness, together with its high-energy asymptotic rate and the discontinuous jump at the Dirichlet endpoint.

```{=latex}
\begin{theorem}[Monotonicity, asymptotics, and parameter dependence]\label{thm:monotonicity}
```

For fixed $p\in(1,\infty)$ and integer $j\ge 2$:

1. For fixed $\alpha>0$, the root $k\mapsto r_*(k;\alpha,p,j)$ is strictly increasing on $(k_{1,0},\infty)$ and satisfies, as $k\to\infty$,
   $$(2j-1) - r_*(k;\alpha,p,j) = \frac{2\alpha\big((2j-1)-(2j-1)^{1-p}\big)}{(p-1)\pi_p}\,k^{1-p} + O(k^{2-2p}). \tag{12}$$
2. For fixed $k>0$, the root $\alpha\mapsto r_*(k;\alpha,p,j)$ is strictly decreasing on $(0,\infty)$, interpolating continuously from the Neumann limit $2j-1$ as $\alpha\to 0^+$ to the Dirichlet limit $j$ as $\alpha\to\infty$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.monotonicity
label: PROVED
-->

Taking $k\to\infty$ in Theorems \ref{thm:conditional} and \ref{thm:monotonicity} determines the unrestricted ratio supremum across all finite $\alpha\ge 0$ and exposes its discontinuous jump at Dirichlet ($\alpha=\infty$).

```{=latex}
\begin{corollary}[Unrestricted ratio supremum and Dirichlet jump]\label{cor:unrestricted}
```

For every $p\in(1,\infty)$ and every integer $j\ge 2$:
$$\sup_{V\in L^1_+([0,1])} \frac{\lambda_j(V;\alpha,p)}{\lambda_1(V;\alpha,p)} = \begin{cases} (2j-1)^p & \text{if } 0\le \alpha < \infty, \\ j^p & \text{if } \alpha = \infty\text{ (Dirichlet)}. \end{cases} \tag{13}$$
For $\alpha=0$ (Neumann at $x=1$), the supremum $(2j-1)^p$ is attained at $V\equiv 0$; for every finite $\alpha>0$, it is unattained; for Dirichlet ($\alpha=\infty$), $j^p$ is likewise unattained for $V\in L^1_+([0,1])$ with $V\not\equiv 0$ (and attained only at $V\equiv 0$).

```{=latex}
\end{corollary}
```

<!-- statement
id: cor.unrestricted
label: PROVED
-->

## Relation to prior work {#sec.literature}

Optimal bounds for eigenvalue ratios of one-dimensional Schrödinger and $p$-Laplacian operators have a substantial literature beginning with Ashbaugh and Benguria [AB89] on optimal lower bounds for the first spectral gap $\lambda_2-\lambda_1$ under symmetric single-well potentials. For one-dimensional $p$-Laplacian equations, Elbert [Elb79] developed the half-linear framework and generalized trigonometric functions $\sin_p,\cos_p,\pi_p$, del Pino and Manásevich [DM91] established global bifurcation from eigenvalues of the 1D Dirichlet $p$-Laplacian, and Binding and Drábek [BD03] developed Sturm-Liouville Prüfer and oscillation theory for the $p$-Laplacian. Under Dirichlet and Neumann boundary conditions, Chen, Law, Lian, and Wang [CLLW13] established optimal upper bounds for eigenvalue ratios of the one-dimensional $p$-Laplacian with nonnegative potentials (including sharper refinements for symmetric single-well Dirichlet potentials), and Hedhly and Bouazizi [HB26] recently analyzed Dirichlet eigenvalue ratios and eigenvalue gaps with single-well density weights. (For our mixed Dirichlet-Robin boundary conditions at $\alpha=0$ and $\alpha=\infty$ with general $V\in L^1_+([0,1])$, Corollary \ref{cor:unrestricted} provides a self-contained Prüfer proof of $(2j-1)^p$ and $j^p$.)

By contrast, the present paper resolves the full mixed Dirichlet-Robin repulsive regime ($\alpha>0$) across all exponents $p\in(1,\infty)$ with the ground eigenvalue $\lambda_1(V)=L$ held fixed. The second-quadrant location of $F(k)\in(\pi_p/2,\pi_p)$ changes both the domination geometry (requiring the reflected bound of Theorem \ref{thm:domination}) and the qualitative monotonicity in Theorem \ref{thm:monotonicity}: here $r_*(k)$ climbs strictly toward $2j-1$ as the ground energy increases, whereas in the attractive regime ($\alpha<0$) the endpoint phase lies in $(0,\pi_p/2)$ and $r_*(k)$ decreases with $k$.

# Generalized $p$-trigonometric functions and Prüfer phase {#sec.prufer}

We collect the exact properties of the generalized sine and Prüfer phase needed in Sections \ref{sec.domination} and \ref{sec.conditional}, following [Elb79; BD03]. Multiplying (4) by $\sin_p'$ and integrating from $0$ shows that
$$|\cos_p(x)|^p + |\sin_p(x)|^p = 1 \qquad \text{for all } x\in\mathbb R. \tag{14}$$
On $[0,\pi_p/2]$, $\sin_p$ increases strictly from $0$ to $1$ with $\sin_p'(x)=\cos_p(x)=(1-\sin_p(x)^p)^{1/p}>0$ on $[0,\pi_p/2)$, and satisfies the inverse integral
$$x = \int_0^{\sin_p(x)} \frac{ds}{(1-s^p)^{1/p}} = \arctan_p\!\left(\frac{\sin_p(x)}{\cos_p(x)}\right), \qquad x\in\Big[0,\frac{\pi_p}{2}\Big), \tag{15}$$
verified by the substitution $s=t(1+t^p)^{-1/p}$, which gives $(1-s^p)^{-1/p}ds = (1+t^p)^{-1}dt$. Taking $\sin_p(x)\uparrow 1$ gives $\pi_p/2 = \int_0^\infty (1+t^p)^{-1}dt = (\pi/p)/\sin(\pi/p)$. Differentiating $\sin_p'(x)=\cos_p(x)$ on $(0,\pi_p/2)$ via (14) yields
$$\sin_p''(x) = -\frac{\sin_p(x)^{p-1}}{\cos_p(x)^{p-2}} < 0 \qquad \text{for all } x\in\Big(0,\frac{\pi_p}{2}\Big), \tag{16}$$
so $\sin_p$ is strictly concave on $[0,\pi_p/2]$. By uniqueness of the ODE (4) under reflection $x\mapsto \pi_p-x$ and antiperiodicity $x\mapsto x+\pi_p$,
$$\sin_p(\pi_p-x) = \sin_p(x), \qquad \sin_p(x+\pi_p) = -\sin_p(x), \qquad \cos_p(x+\pi_p) = -\cos_p(x) \tag{17}$$
for all $x\in\mathbb R$. Defining $\tan_p(x):=\sin_p(x)/\cos_p(x)$ where $\cos_p(x)\neq 0$, we record the following standard Prüfer transformation.

```{=latex}
\begin{lemma}[Generalized $p$-Prüfer equation]\label{lem:prufer}
```

Let $V\in L^1_+([0,1])$, $\alpha>0$, and let $u$ be a nontrivial solution of (1) with $\lambda=(p-1)k^p>0$ ($k>0$), normalized so that $u(0)=0$ and $u'(0)>0$. Then there exist $\rho\in W^{1,1}([0,1];(0,\infty))$ and $\theta\in W^{1,1}([0,1];\mathbb R)$ with $\theta(0)=0$ such that
$$u(x)=\rho(x)\sin_p(\theta(x)), \qquad u'(x)=k\rho(x)\cos_p(\theta(x)), \tag{18}$$
and $\theta$ satisfies the Carathéodory differential equation
$$\theta'(x) = k - \frac{V(x)}{(p-1)k^{p-1}}\,|\sin_p(\theta(x))|^p \qquad \text{for a.e. } x\in[0,1]. \tag{19}$$
Moreover, $\theta$ can cross any integer multiple $m\pi_p$ ($m\in\mathbb Z$) only strictly upwards, and $u$ is the $j$-th eigenfunction ($j\ge 1$) of (1)-(2) if and only if
$$\theta(1) = (j-1)\pi_p + F(k), \tag{20}$$
where $F(k)=\pi_p-\arctan_p(k/A)\in(\pi_p/2,\pi_p)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.prufer
label: PROVED
-->

*Proof of Lemma \ref{lem:prufer}.* Let $v:=|u'|^{p-2}u'$ and $q:=p/(p-1)$. In one dimension $u\in C([0,1])$ is bounded, so $v'=(V-\lambda)|u|^{p-2}u\in L^1(0,1)$, whence $v\in W^{1,1}(0,1)$ and $u'=|v|^{q-2}v\in C([0,1])$. Setting $w:=v/k^{p-1}$ and $E:=|u|^p + |w|^q$, we have $E(0)=|u'(0)/k|^p>0$ and, differentiating a.e.,
$$E' = p|u|^{p-2}u u' + q|w|^{q-2}w w' = q\frac{V}{k^p}|u|^{p-2}u u' \qquad\text{a.e. on }[0,1]$$
because $u'=k|w|^{q-2}w$ and $v'=(V-(p-1)k^p)|u|^{p-2}u$ cancel the $\lambda$-term. By Young's inequality, $|E'|\le C_0 V E$ a.e. for a constant $C_0=C_0(p,k)$, so Gronwall's inequality keeps $E(x)>0$ on $[0,1]$ and $\rho:=E^{1/p}\in W^{1,1}([0,1];(0,\infty))$. Moreover, the polar map $\Phi(\rho,\theta):=(\rho\sin_p\theta,\, \rho^{p-1}|\cos_p\theta|^{p-2}\cos_p\theta)$ is $C^1$ on $(0,\infty)\times\mathbb R$ with Jacobian determinant $-(p-1)\rho^{p-1}(|\sin_p\theta|^p+|\cos_p\theta|^p)=-(p-1)\rho^{p-1}\neq 0$ by (14), so local $C^1$ inverses yield a unique lifted angle $\theta\in W^{1,1}([0,1];\mathbb R)$ with $\theta(0)=0$ satisfying (18).

Differentiating $u=\rho\sin_p(\theta)$ gives
$$\rho'\sin_p(\theta) + \rho\cos_p(\theta)(\theta'-k) = 0, \tag{21}$$
and differentiating $v = k^{p-1}\rho^{p-1}|\cos_p(\theta)|^{p-2}\cos_p(\theta)$ using $(|\cos_p|^{p-2}\cos_p)' = -(p-1)|\sin_p|^{p-2}\sin_p$ yields
$$(p-1)k^{p-1}\rho^{p-2}\big[\rho'|\cos_p(\theta)|^{p-2}\cos_p(\theta) - \rho|\sin_p(\theta)|^{p-2}\sin_p(\theta)\theta'\big] = (V-\lambda)\rho^{p-1}|\sin_p(\theta)|^{p-2}\sin_p(\theta).$$
Multiplying by $\sin_p(\theta)$, substituting $\rho'\sin_p(\theta)=-\rho\cos_p(\theta)(\theta'-k)$ from (21), and dividing by $(p-1)k^{p-1}\rho^{p-1}>0$ using (14) gives
$$-|\cos_p(\theta)|^p(\theta'-k) - |\sin_p(\theta)|^p\theta' = \frac{V}{(p-1)k^{p-1}}|\sin_p(\theta)|^p - k|\sin_p(\theta)|^p,$$
which simplifies directly to (19) by $|\cos_p|^p+|\sin_p|^p=1$.

At any point $x_0\in[0,1]$ where $\theta(x_0)=m\pi_p$, we have $u(x_0)=0$, and since $u\in C^1([0,1])$ and $\rho$ is bounded below by a positive constant, $|\sin_p(\theta(x))|=|u(x)|/\rho(x) \le C_1 |x-x_0|$ near $x_0$. Integrating (19) over $[x_0, x_0+h]$ (with $h>0$ or $h<0$ inside $[0,1]$) therefore gives
$$\theta(x_0+h) - \theta(x_0) = k h + O\Big(|h|^p \int_{\min(x_0,x_0+h)}^{\max(x_0,x_0+h)} V(s)\,ds\Big) = kh + o(|h|),$$
forcing $\theta$ to cross $m\pi_p$ strictly upwards (and one-sidedly upward at $x_0=0$ or $x_0=1$); in particular $\theta(x)>0$ on $(0,1]$. At $x=1$, (2) reads
$$k^{p-1}|\cos_p(\theta(1))|^{p-2}\cos_p(\theta(1)) + A^{p-1}|\sin_p(\theta(1))|^{p-2}\sin_p(\theta(1)) = 0,$$
so $\tan_p(\theta(1)) = -k/A < 0$, which forces $\theta(1) = m\pi_p - \arctan_p(k/A) = (m-1)\pi_p + F(k)$ for some integer $m\ge 1$. Because upward crossings of $\{n\pi_p: n\ge 1\}$ correspond bijectively to interior zeros of $u$ on $(0,1)$, $u$ has $j-1$ interior zeros if and only if $\theta(1)\in((j-1)\pi_p, j\pi_p)$, i.e., $m=j$, giving (20). For spectral enumeration at fixed $V\in L^1_+$, notice that for $k_2>k_1>0$ the drift (19) increases pointwise by at least $k_2-k_1$, so an integrating factor makes the endpoint angle $\theta(1;k)$ strictly increasing and continuous in $k$, bounded above by $k$ for small $k$ and below by $k-\|V\|_1/((p-1)k^{p-1})$ for large $k$; hence $\theta(1;k)$ crosses each decreasing target $(j-1)\pi_p+F(k)$ at a unique wavenumber $k_j>0$. Conversely, integrating the linear radial ODE $\rho'/\rho = V|\sin_p(\theta)|^{p-2}\sin_p(\theta)\cos_p(\theta)/((p-1)k^{p-1})$ from $\rho(0)=1$ and setting $u=\rho\sin_p(\theta)$ reconstructs an eigenfunction satisfying (1)-(2), unique up to nonzero scalar multiples by Carathéodory uniqueness of $(\theta,\rho)$. $\square$

Notice two immediate consequences of Lemma \ref{lem:prufer} for the ground state ($j=1$): since $\theta_1(1)=F(k)<\pi_p$ and $\theta_1$ cannot cross $\pi_p$ downwards, $0<\theta_1(x)<\pi_p$ for all $x\in(0,1]$. Furthermore, when $V\equiv 0$ the free ground wavenumber $k_{1,0}$ solves $k_{1,0}=F(k_{1,0})$. Because $k\mapsto k-F(k)$ is strictly increasing and $\lambda_1(V;\alpha,p)>\lambda_1(0;\alpha,p)$ implies $k>k_{1,0}$ and $V\not\equiv 0$, every level $L=(p-1)k^p>\lambda_1(0;\alpha,p)$ satisfies $k>F(k)$, so $F(k)/k\in(0,1)$.

# Reflected $p$-sine domination {#sec.domination}

We now prove Theorem \ref{thm:domination}, covering both the first quadrant $[0,\pi_p/2]$ and the repulsive second quadrant $(\pi_p/2, j\pi_p/r]$.

*Proof of Theorem \ref{thm:domination}.* Let $P:=\pi_p>0$. For $t\in[0,P]$, define the folded distance $d(t):=\min(t, P-t)\in[0,P/2]$, and for all $t\in\mathbb R$, define the periodic distance to $P\mathbb Z$ by
$$d_{\mathrm{per}}(t) := \min_{m\in\mathbb Z} |t - mP| \in \Big[0,\frac{P}{2}\Big].$$
By the reflection and antiperiodicity identities (17), $\sin_p(x)=\sin_p(d(x))$ for every $x\in[0,P]$, and $|\sin_p(t)| = \sin_p(d_{\mathrm{per}}(t))$ for every $t\in\mathbb R$. Since $r\ge j\ge 2$, the domain $[0, jP/r]$ is contained in $[0, P]$, so $d(x)\in[0,P/2]$ for all $x\in[0,jP/r]$.

We claim that
$$d_{\mathrm{per}}(rx) \le r\,d(x) \qquad \text{for all } x\in\Big[0,\frac{jP}{r}\Big]. \tag{22}$$
Indeed, split at $x=P/2$:
- If $x\in[0,P/2]\cap[0,jP/r]$, then $d(x)=x$, and taking $m=0$ in the definition of $d_{\mathrm{per}}(rx)$ yields $d_{\mathrm{per}}(rx)\le |rx-0|=rx=r\,d(x)$.
- If $x\in(P/2, jP/r]$, then $d(x)=P-x\ge 0$ and $rx\le jP$. Taking $m=j$ gives
  $$d_{\mathrm{per}}(rx) \le |rx - jP| = jP - rx \le rP - rx = r(P-x) = r\,d(x), \tag{23}$$
  where $jP\le rP$ holds precisely because $r\ge j$. Moreover, when $r>j$, the middle inequality in (23) is strict.

Now let $z:=d_{\mathrm{per}}(rx)\in[0,P/2]$ and $d_0:=d(x)\in[0,P/2]$, so (22) reads $z\le r d_0$. At $x=0$, both sides of (7) are zero. At $x=jP/r$, $rx=jP$ gives $|\sin_p(rx)|=0$; if $r>j$ then $jP/r<P$, so $r\sin_p(jP/r)>0$ (strict), while if $r=j$ then $x=P$ and both sides equal zero.

For any $x\in(0,jP/r)$ and $r>1$, we have $x\in(0,P)$, hence $d_0>0$ and $\sin_p(d_0)>0$. If $z\le d_0$, then monotonicity of $\sin_p$ on $[0,P/2]$ gives
$$|\sin_p(rx)| = \sin_p(z) \le \sin_p(d_0) < r\sin_p(d_0) = r\sin_p(x).$$
If instead $d_0 < z \le r d_0$, then strict concavity (16) of $\sin_p$ on $[0,P/2]$ with $\sin_p(0)=0$ implies that $t\mapsto \sin_p(t)/t$ is strictly decreasing on $(0,P/2]$. Since $0<d_0<z\le P/2$,
$$\frac{\sin_p(z)}{z} < \frac{\sin_p(d_0)}{d_0} \implies |\sin_p(rx)| = \sin_p(z) < \frac{z}{d_0}\,\sin_p(d_0) \le r\sin_p(d_0) = r\sin_p(x).$$
In every case (7) holds, with strict inequality on $(0,jP/r)$ for $r>1$ and at $jP/r$ when $r>j$. $\square$

Figure \ref{fig:domination} illustrates Theorem \ref{thm:domination} at $p=3$, $j=2$, and $r=2.6$, showing both the amplitude bound (7) and the underlying reflected distance inequality (22) across the repulsive second-quadrant band $(\pi_3/2,\, j\pi_3/r]$.

![Reflected $p$-sine domination for $p=3$, $j=2$, and $r=2.6$. (a) Amplitude comparison $|\sin_3(rx)|\le r\sin_3(x)$ on $[0, j\pi_3/r]$, highlighting the second-quadrant repulsive band $(\pi_3/2, j\pi_3/r]$. (b) Reflected distance bound $d_{\mathrm{per}}(rx)\le r\,d(x)$ driving the concave chord step.\label{fig:domination}](figures/fig1_reflected_domination.png){width=88%}

<!-- audio-description
Figure 1 has two side-by-side panels for p=3, j=2, r=2.6 against normalized coordinate x/pi_3 in [0, 1]. Panel (a) plots r*sin_3(x) (blue arch peaking at 2.6 at x/pi_3=0.5) at or above |sin_3(rx)| (orange two-lobe curve reaching zero at x/pi_3=j/r=0.769, strictly below the blue arch on (0, j/r]), with translucent light-blue shading across the repulsive band (0.5, j/r]. Panel (b) plots r*d(x)/pi_3 (blue tent peaking at 1.3 at 0.5) at or above d_per(rx)/pi_3 (green piecewise-linear sawtooth coinciding with the blue tent on the initial interval 0 <= x/pi_3 <= 1/(2r) = 0.1923 and strictly below it on (1/(2r), j/r], reaching zero at j/r).
-->

As panel (b) confirms visually, equality in $d_{\mathrm{per}}(rx)\le r d(x)$ holds on the short initial ramp $[0, \pi_3/(2r)]$ (where strict concavity of $\sin_3$ preserves strict amplitude domination) and yields a strict distance separation across the second-quadrant repulsive band $(\pi_3/2, j\pi_3/r]$, guaranteeing strict interior domination throughout the range needed for Theorem \ref{thm:conditional}.

# Proof of the fixed-ground conditional curve {#sec.conditional}

We now prove Theorem \ref{thm:conditional} in three steps: existence and uniqueness of $r_*$, strict upper bound via Prüfer ODE comparison, and sharpness via left step barriers.

*Proof of Theorem \ref{thm:conditional}.* Set $P:=\pi_p$ and define
$$G(r) := r\,F(k) - (j-1)P - F(rk), \qquad r\ge 0.$$
Step 1 (Existence and uniqueness of $r_*$). Since $F(s)=P-\arctan_p(s/A)$, we have $F'(s)=-A^{-1}(1+(s/A)^p)^{-1}<0$ and $F''(s)>0$ on $(0,\infty)$. Hence
$$G'(r) = F(k) - kF'(rk) = F(k) + \frac{k/A}{1+(rk/A)^p} > \frac{P}{2} > 0$$
for all $r\ge 0$, so $G$ is continuous and strictly increasing. Because $\arctan_p$ is strictly concave on $[0,\infty)$ with $\arctan_p(0)=0$, it is strictly subadditive: $\arctan_p(jt)<j\arctan_p(t)$ for all $t>0$ and $j\ge 2$. Taking $t=k/A$ gives
$$G(j) = \big(\arctan_p(jk/A)-\arctan_p(k/A)\big) - (j-1)\arctan_p(k/A) = \arctan_p(jk/A) - j\arctan_p(k/A) < 0.$$
At the upper endpoint $r=2j-1$, using $F(k)>P/2$ and $F((2j-1)k)<F(k)$ (as $(2j-1)k>k$) yields
$$G(2j-1) = (2j-1)\Big(F(k)-\frac{P}{2}\Big) - \Big(F((2j-1)k)-\frac{P}{2}\Big) > (2j-2)\Big(F(k)-\frac{P}{2}\Big) > 0.$$
By the intermediate value theorem and strict monotonicity of $G$, there exists a unique root $r_*\in(j, 2j-1)$.

Step 2 (Strict upper bound for every $V\in L^1_+([0,1])$). Suppose $V\in L^1_+([0,1])$ has $\lambda_1(V;\alpha,p)=L=(p-1)k^p>\lambda_1(0;\alpha,p)$, and write $\lambda_j(V;\alpha,p)=(p-1)(rk)^p$ with $r>0$. If $r\le j$, then $r<r_*$ and (9) holds immediately. Assume therefore that $r>j\ge 2$.

Let $\theta_1$ and $\theta_j$ be the Prüfer phases of $u_1$ and $u_j$ from Lemma \ref{lem:prufer}, with $\theta_1(0)=\theta_j(0)=0$, $\theta_1(1)=F(k)$, and $\theta_j(1)=(j-1)P+F(rk)<jP$. Define $\psi(x):=r\theta_1(x)$. Let $x_*:=\inf\{x\in[0,1]: \psi(x)\ge jP\}$, setting $x_*=1$ if $\psi<jP$ on $[0,1]$. Since $\theta_1(x)\in(0,P)$ on $(0,1]$ and $\psi(x)\le jP$ on $[0,x_*]$, Theorem \ref{thm:domination} applies to $\theta_1(x)\in[0,jP/r]$ on $[0,x_*]$ and gives $|\sin_p(r\theta_1(x))|\le r\sin_p(\theta_1(x))$, with strict inequality on $(0,x_*)$ because $\theta_1(x)\in(0,jP/r)$ there and $r>1$. Raising to power $p>1$ and dividing by $(rk)^{p-1}$ yields, for a.e. $x\in[0,x_*]$,
$$\psi'(x) = r\left(k - \frac{V(x)}{(p-1)k^{p-1}}\sin_p(\theta_1(x))^p\right) \le rk - \frac{V(x)}{(p-1)(rk)^{p-1}}|\sin_p(\psi(x))|^p =: \mathcal F(x, \psi(x)), \tag{24}$$
with strict inequality at a.e. $x\in(0,x_*)$ where $V(x)>0$. Meanwhile $\theta_j'(x)=\mathcal F(x,\theta_j(x))$ with $\psi(0)=\theta_j(0)=0$. Since $\frac{d}{d\theta}|\sin_p(\theta)|^p = p|\sin_p(\theta)|^{p-2}\sin_p(\theta)\cos_p(\theta)$ is bounded in magnitude by $p$, $\mathcal F(x,\theta)$ is Lipschitz in $\theta$ with integrable constant $C V(x)$, where $C:=p/((p-1)(rk)^{p-1})$. Writing $w(x):=(\psi(x)-\theta_j(x))_+$, we have $w(0)=0$ and $w'(x)\le CV(x)w(x)$ a.e. on $[0,x_*]$, so $\exp(-C\int_0^x V)w(x)$ is nonincreasing and hence $\psi(x)\le\theta_j(x)$ on $[0,x_*]$.

If $x_*<1$, then $\psi(x_*)=jP$, so $\theta_j(x_*)\ge jP$. Because $\theta_j$ can never cross $jP$ downwards (Lemma \ref{lem:prufer}), this would force $\theta_j(1)\ge jP$, contradicting $\theta_j(1)=(j-1)P+F(rk)<jP$. Thus $x_*=1$ and $\psi(x)<jP$ on $[0,1]$, so $\theta_1(x)\in(0,jP/r)$ for all $x\in(0,1]$. Since $L>\lambda_1(0;\alpha,p)$, the set $E:=\{x\in(0,1]: V(x)>0\}$ has positive Lebesgue measure, and on $E$ the inequality in (24) is strict. Setting $y(x):=\theta_j(x)-\psi(x)\ge 0$ and $g(x):=\mathcal F(x,\psi(x))-\psi'(x)\ge 0$ (strictly positive on $E$), we obtain $y'(x)\ge -CV(x)y(x)+g(x)$ with $y(0)=0$. Integrating with $\mu(x):=\exp(C\int_0^x V(s)\,ds)\ge 1$ gives
$$\mu(1)y(1) \ge \int_0^1 \mu(x)g(x)\,dx > 0 \implies \psi(1) < \theta_j(1).$$
Substituting $\psi(1)=rF(k)$ and $\theta_j(1)=(j-1)P+F(rk)$ yields $G(r)<0$, whence $r<r_*$ and $\lambda_j(V)<L\,r_*^p$.

Step 3 (Sharpness via left step barriers). For $H>L$ and $b\in[0,1]$, set $V_{H,b}:=H\mathbf{1}_{[0,b]}$. By variational monotonicity and continuity, $\lambda_1(V_{H,0})=\lambda_1(0)<L$ and $\lambda_1(V_{H,1})=H+\lambda_1(0)>L$, while $b\mapsto\lambda_1(V_{H,b})$ is strictly increasing, so there is a unique $b_H\in(0,1)$ with $\lambda_1(V_{H,b_H})=L$.

Let $u$ be any eigenfunction of $V_{H,b_H}$ with eigenvalue $\lambda\in(0, L r_*^p]$ (taking $H>L r_*^p$) normalized by $u(0)=0$, $u'(0)=1$. On $[0,b_H]$, $(|u'|^{p-2}u')'=(H-\lambda)|u|^{p-2}u\ge 0$ keeps $u(x)>0$ and $u'(x)\ge 1$ on $(0,b_H]$, so $\theta(b_H)\in(0,P/2)$. Multiplying by $u'$ and integrating over $[0,b_H]$ gives the autonomous first integral
$$\frac{p-1}{p}\big(u'(b_H)^p - 1\big) = \frac{H-\lambda}{p}\,u(b_H)^p \implies \frac{u(b_H)}{u'(b_H)} \le \left(\frac{p-1}{H-\lambda}\right)^{1/p}. \tag{25}$$
For the ground state ($\lambda=L$, wavenumber $k$), on $[b_H,1]$ the potential vanishes, so $\theta_1'(x)=k$ and $\theta_1(1)-\theta_1(b_H)=k(1-b_H)$. Since $\theta_1(1)=F(k)$ and $\theta_1(b_H)\in(0,P/2)$, we have $k(1-b_H)<F(k)$, i.e., $b_H>b_*:=1-F(k)/k>0$. Moreover, by (18) and (25),
$$\tan_p(\theta_1(b_H)) = \frac{k\,u_1(b_H)}{u_1'(b_H)} \le k\left(\frac{p-1}{H-L}\right)^{1/p} = O(H^{-1/p}),$$
so $\theta_1(b_H)=O(H^{-1/p})\to 0$ and $b_H = 1 - (F(k)-\theta_1(b_H))/k = b_* + O(H^{-1/p})$.

For the $j$-th eigenfunction ($\lambda_j=(p-1)(r_H k)^p < L r_*^p$), when $H>L r_*^p$, the same first integral (25) gives $\theta_j(b_H)\in(0,P/2)$ and
$$\tan_p(\theta_j(b_H)) = \frac{r_H k\,u_j(b_H)}{u_j'(b_H)} \le r_* k\left(\frac{p-1}{H-L r_*^p}\right)^{1/p} = O(H^{-1/p}).$$
Integrating $\theta_j'(x)=r_H k$ over $[b_H,1]$ yields
$$(j-1)P + F(r_H k) = \theta_j(1) = \theta_j(b_H) + r_H k(1-b_H) = r_H F(k) + O(H^{-1/p}),$$
so $G(r_H)=O(H^{-1/p})$. Because $G'(r)>P/2$ everywhere and $r_H<r_*$, we obtain $r_*-r_H = O(H^{-1/p})$ and $\lambda_j(V_{H,b_H}) = L r_H^p = L r_*^p - O(H^{-1/p})$. $\square$

Writing $k_1:=(\lambda_1(V)/(p-1))^{1/p}$ for the wavenumber of any admissible potential and $L_2^{\sup} := L\,r_*(k;\alpha,p,2)^p$ for the $j=2$ conditional supremum at fixed $\lambda_1=L$, Figure \ref{fig:curve} displays the conditional curve $r_*(k;\alpha,p,j)$ across eigenvalue indices $j\in\{2,3,4\}$ (starting from $k_{1,0}(1,3)=1.426820\dots$) and feasible exponents $p\in[2.0,5.0]$ (where $k_{1,0}(1,p)\le k_{1,0}(1,2)=2.028758\dots < 4.0$), highlighting the exact benchmark point $p=3$, $\alpha=1$, $k=4$, $j=2$ ($r_*=2.927817\dots$, $L_2^{\sup}=3212.490634\dots$).

![Exact fixed-ground conditional root $r_*(k;\alpha,p,j)$ at $\alpha=1$. (a) Strict increase with normalized wavenumber $k/k_{1,0}$ (covering $k$ up to $60$, so $k/k_{1,0}\le 42.052$) at $p=3$ for $j=2,3,4$ (from $2.57, 4.25, 5.94$ at $k=1.001\,k_{1,0}$ toward the dashed ceilings $2j-1=3,5,7$), above the Dirichlet lines $j=2,3,4$. (b) Dependence on $p\in[2.0,5.0]$ at $j=2$ for $k\in\{4.0,8.0,20.0\}$, with the benchmark $(p=3,k=4)$ marked.\label{fig:curve}](figures/fig2_conditional_curve.png){width=88%}

<!-- audio-description
Figure 2 has two side-by-side panels for alpha=1 with legends placed clear of the curves. Panel (a) plots r_*(k; 1, 3, j) against log-scaled k/k_{1,0} from 1 to 43 (covering k up to 60, k/k_{1,0} = 42.052) for j=2 (blue, rising from 2.57 to 2.9997 toward dashed line 3), j=3 (orange, rising from 4.25 to 4.9994 toward dashed line 5), and j=4 (green, rising from 5.94 to 6.9992 toward dashed line 7), with an arrow pointing to the k=4 benchmark at r_*=2.9278. Panel (b) plots r_*(k; 1, p, 2) against feasible exponents p in [2.0, 5.0] for k=4.0 (blue, 2.6471 to 2.9973), k=8.0 (sky blue, 2.8062 to 2.9998), and k=20.0 (green, 2.9181 to 3.0000), all strictly increasing toward 3.0 above the dotted Dirichlet line 2.0, with an orange dot and arrow at (p=3, k=4).
-->

For the plotted wavenumber and exponent slices in Figure \ref{fig:curve}, $r_*$ climbs smoothly toward $2j-1$ as $k$ or $p$ increases. To confirm the sharpness and admissibility parts of Theorem \ref{thm:conditional} numerically for $p=3$, $\alpha=1$, $j=2$, panel (a) of Figure \ref{fig:barrier} plots the nonlinear monotone approach of left step barriers $\lambda_2(V_{H,b_H})$ up to $L_2^{\sup}=3212.49$ at $\lambda_1=128$ against $H^{-1/3}$ ($H\in[700,40000]$), while panel (b) compares all 24 generated nonnegative potentials spanning approximately $\lambda_1\in[6.558,84.135]$ above $\lambda_1(0)\approx 5.8095$ (whose ratios span approximately $[1.8314, 23.0412]$) against the conditional curve $r_*(k_1)^3$.

![Barrier convergence and sampled potentials for $p=3$, $\alpha=1$, $j=2$. (a) Left step barriers $V_{H,b_H}$ tuned to $\lambda_1=128$ climb monotonically toward the dashed ceiling $L_2^{\sup}=3212.49$ while staying within an $O(H^{-1/3})$ gap. (b) Eigenvalue ratios $\lambda_2(V)/\lambda_1(V)$ for all 24 sampled $V\in L^1_+([0,1])$ lie strictly below the conditional curve $r_*(k_1)^3$ (inset resolves the near-coincident pair near $\lambda_1\approx 25.5$).\label{fig:barrier}](figures/fig3_barrier_convergence.png){width=88%}

<!-- audio-description
Figure 3 has two side-by-side panels for p=3, alpha=1, j=2. Panel (a) plots lambda_2(V_{H, b_H}) versus H^{-1/3} for six barrier heights H=700, 1200, 2500, 6000, 15000, 40000 as a blue curve with circular markers rising nonlinearly from 749.31 to 3204.94 toward an orange star and horizontal dashed line at L_2^sup=3212.49. Panel (b) plots lambda_2/lambda_1 versus lambda_1 from 4.65 to 135, showing the orange conditional curve r_*(k_1)^3 rising toward the dashed ceiling 27, with all 24 blue scatter dots (ratios spanning approximately 1.8314 to 23.0412 over lambda_1 from 6.558 to 84.135, including a zoom inset resolving the two close points around lambda_1 = 25.31 and 25.75) visibly plotted strictly below the curve.
-->

Collectively, these shooting experiments verify that every sampled $V\in L^1_+([0,1])$ stays strictly below the conditional threshold curve while tuned left step barriers approach the ceiling curve as $H\to\infty$ in accordance with Theorem \ref{thm:conditional} (illustrated by the six barrier heights at $\lambda_1=128$). We now establish the monotonic parameter dependence and high-energy asymptotics of $r_*$.

# Monotonicity, asymptotics, and the Dirichlet jump {#sec.monotonicity}

*Proof of Theorem \ref{thm:monotonicity}.* Let $G(r,k,A):=rF_A(k)-(j-1)P-F_A(rk)$, where $F_A(s):=P-\arctan_p(s/A)$ and $A=\alpha^{1/(p-1)}>0$. Since $G$ is $C^1$ in $(r,k,A)$ on $(0,\infty)^3$ with $\partial G/\partial r > P/2 > 0$, the implicit function theorem guarantees that $r_*(k,\alpha,p,j)$ is $C^1$ in $k$ and $A$.

1. Differentiating $G(r_*,k,A)=0$ with respect to $k$ gives
$$\frac{\partial G}{\partial k} = r_*\big(F_A'(k) - F_A'(r_* k)\big) = \frac{r_*}{A}\left[\frac{1}{1+(r_* k/A)^p} - \frac{1}{1+(k/A)^p}\right] < 0$$
because $r_*>j\ge 2>1$ and $k,A>0$. Hence $\frac{\partial r_*}{\partial k} = -(\partial G/\partial k)/(\partial G/\partial r_*) > 0$.

For $k\to\infty$, write $D_A(s):=F_A(s)-P/2 = \int_{s/A}^\infty (1+t^p)^{-1}dt$. Expanding $(1+t^p)^{-1} = t^{-p} + O(t^{-2p})$ gives
$$D_A(s) = \frac{(s/A)^{1-p}}{p-1} + O(s^{1-2p}) = \frac{\alpha}{p-1}\,s^{1-p} + O(s^{1-2p}), \qquad s\to\infty.$$
Set $T:=2j-1$, $B:=2\alpha/((p-1)P)$, $h(r):=r-r^{1-p}$, and $\delta:=T-r_*$. Rewriting $r_* F_A(k) = (j-1)P + F_A(r_* k)$ as $\delta\frac{P}{2} = r_* D_A(k) - D_A(r_* k)$ yields $0 < \delta \le T\frac{2}{P} D_A(k) = O(k^{1-p})$. Substituting $r_*=T-\delta$ into $\delta = B h(r_*) k^{1-p} + O(k^{1-2p})$ gives
$$\delta = B h(T) k^{1-p} - B^2 h(T) h'(T) k^{2-2p} + O(k^{3-3p} + k^{1-2p}) = B h(T) k^{1-p} + O(k^{2-2p}),$$
since $k^{3-3p} = o(k^{2-2p})$ and $k^{1-2p} = k^{-1} k^{2-2p} = o(k^{2-2p})$ for all $p>1$, establishing (12). Note that $h'(T)=1+(p-1)T^{-p}>0$, so the leading $O(k^{2-2p})$ correction is strictly negative.

2. Differentiating $G(r_*,k,A)=0$ with respect to $A$ gives
$$\frac{\partial G}{\partial A} = \frac{r_* k}{A^2}\left[\frac{1}{1+(k/A)^p} - \frac{1}{1+(r_* k/A)^p}\right] > 0 \qquad (r_*>1),$$
whence $\frac{\partial r_*}{\partial A} = -(\partial G/\partial A)/(\partial G/\partial r_*) < 0$. Since $A=\alpha^{1/(p-1)}$ increases strictly with $\alpha$, $r_*$ is strictly decreasing in $\alpha$. As $\alpha\to 0^+$, $F_A(s)\to P/2$ for every $s>0$ and $r_*\to 2j-1$; as $\alpha\to\infty$, $F_A(s)\to P$ and $r_*\to j$. $\square$

*Proof of Corollary \ref{cor:unrestricted}.* For any finite $\alpha>0$, Theorem \ref{thm:conditional} gives $\lambda_j(V)/\lambda_1(V) < r_*(k;\alpha,p,j)^p < (2j-1)^p$ for every $V\in L^1_+([0,1])$ with $\lambda_1(V)>\lambda_1(0)$, while at $V\equiv 0$ we have $r_*(k_{1,0})<2j-1$. To prove sharpness, pick a sequence $k_n\to\infty$, and for each $n$ choose $H_n$ sufficiently large in Theorem \ref{thm:conditional} so that $\lambda_j(V_{H_n})/\lambda_1(V_{H_n}) \ge r_*(k_n;\alpha,p,j)^p - 1/n$; by Theorem \ref{thm:monotonicity}, this ratio converges to $(2j-1)^p$ as $n\to\infty$. For $\alpha=0$ (Neumann at $x=1$), the Prüfer targets become $P/2$ and $(j-\frac12)P = T P/2$, so for $r\ge T$ comparing $r\theta_1$ against $\theta_j$ as in Theorem \ref{thm:conditional} gives $r P/2 \le T P/2$ (strictly for $V\not\equiv 0$), while $V\equiv 0$ attains $(2j-1)^p$. For Dirichlet ($\alpha=\infty$), the targets are $P$ and $jP$; if $r>j$, $r\theta_1$ reaches $jP$ strictly before $x=1$, forcing $\theta_j$ to cross $jP$ before $x=1$ (impossible), and if $r=j$ strict comparison rules out $V\not\equiv 0$, so $\lambda_j(V)/\lambda_1(V)\le j^p$ with equality if and only if $V\equiv 0$ (consistent with [CLLW13]). $\square$

# Formal verification and numerical certificates {#sec.checks}

## Lean 4 formalization {#sec.lean}

The standalone Lean 4 proof library `lean/RepulsivePLaplacian/Basic.lean` (Mathlib v4.36.0) builds cleanly (`lake build` and `lake env leanchecker RepulsivePLaplacian.Basic`, exit `0`, zero `sorry`, zero custom axioms) and is signature-matched against the compact statement-only boundary in `lean/Challenge.lean` (which uses `sorry` placeholders to separate statements from proofs). Table \ref{tab:lean} summarizes the six formalized abstract theorems, each verified to depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

| Lean theorem | Paper result | Content formalized |
|:------------------------------------|:-------------------------|:----------------------------------------|
| `reflected_chord_domination` | Theorem \ref{thm:domination} | Reflected chord bound $|S(rx)|\le r S(x)$ for $r\ge j\ge 2$ |
| `reflected_chord_domination_strict` | Theorem \ref{thm:domination} | Strict domination on $(0,jP/r)$ for $r\ge j\ge 2$ |
| `p_prufer_drift_comparison` | Section \ref{sec.conditional}, (24) | Pointwise $p$-Prüfer drift inequality |
| `implicit_root_exists_unique` | Theorem \ref{thm:conditional} (1) | Unique root $r_*\in(j,2j-1)$ in (8) |
| `implicit_root_strict_mono_k` | Theorem \ref{thm:monotonicity} (1) | Strict monotonicity of $r_*(k)$ in $k$ |
| `implicit_root_tendsto_top` | Theorem \ref{thm:monotonicity} (1) | Squeeze limit $r_*(k)\to 2j-1$ |

: Abstract theorems formalized in `lean/RepulsivePLaplacian/Basic.lean` (matched to statements in `lean/Challenge.lean`), modeling $\sin_p$ via $S:\mathbb R\to\mathbb R$ ($S(0)=0$ for weak domination, $S\ge 0$ and nondecreasing on $[0,P/2]$, $S>0$ on $(0,P/2]$, nonincreasing or strictly decreasing chord quotient $S(t)/t$ on $(0,P/2]$, reflection $S(P-t)=S(t)$, and folded minimality $|S(t)|=S(z)$ with $z\in[0,P/2]$ and $z\le|t-mP|$ for all $m\in\mathbb Z$) and $F:\mathbb R\to\mathbb R$ ($F(0)=P$, continuous on $(0,\infty)$, strictly decreasing on $[0,\infty)$, $F(s)>P/2$ for $s>0$, scaling inequality $F(ra)-F(rb)<r(F(a)-F(b))$ for $0\le a<b$ and $r>1$, and limit $F(s)\to P/2$).\label{tab:lean}

The ODE regularity, concrete construction of $\sin_p$, Carathéodory uniqueness, barrier shooting, and the $k^{1-p}$ asymptotic expansion remain analytic proofs in Sections \ref{sec.prufer}-\ref{sec.monotonicity} rather than Lean terms.

## Zero-libm C99 certificate and Python checks {#sec.c99}

To certify concrete numerical brackets without trusting floating-point or `libm` libraries, `code/certify_plap_dr.c` implements a pure integer (`__uint128_t`) outward-rounded midpoint quadrature at fixed-point scale $10^{12}$ (`N = 10000` subintervals, splitting $\arctan_3(x)$ at $t=1$ via $u=1/t$ for integrands $f(t):=(1+t^3)^{-1}$ and $g(u):=u(1+u^3)^{-1}$ on $[0,1]$ with explicit analytic second-derivative error bounds $|f''|\le 6$, $|g''|\le 12$ and exact monotonicity on the boundary sliver). Compiled with GCC 13.3.0 using `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin`, it produces `FMA=0`, zero `libm` dependencies (`readelf -d` across all three builds), and byte-identical output across `-O0`, `-O2`, and `-O1 -fsanitize=undefined` (SHA-256 digest prefix `6f9003f3c1a8e5eb`; full digest and compiler banner archived in `results/c99_cert.txt`):

- For $p=3, A=1, k=4$: $\pi_3 \in [2.418399138970,\, 2.418399168986]$ and
  $F(4) \in [1.240256127939,\, 1.240256172963]$;
- $G(292781/100000) \in [-9.127049,\, -8.920043]\times 10^{-6} < 0$ and $G(292782/100000) \in [3.300396,\, 3.507410]\times 10^{-6} > 0$, certifying $r_*(4;1,3,2)\in(2.92781,2.92782)\subset(2.9278,2.9279)$ and $L_2^{\sup}=128 r_*^3\in[3212.4667, 3212.4997]\subset(3212.4,3212.6)$;
- Paired `--selftest` passes the intact control and rejects all three sabotaged mutants (left-shifted bracket, right-shifted bracket, and wrong-quadrant $\arctan_3(4)$ phase).

In addition, `code/verify.py` verifies at 50-digit `mpmath` precision: (1) $\pi_3 = 2.4183991523122904675\dots$, $F(4) = 1.2402561495930748137\dots$, $r_* = 2.9278172609901989614\dots$, $L_2^{\sup} = 3212.4906342217979944\dots$ (residual $6.95\times 10^{-50}$), strict monotonicity in $(k,\alpha)$ and bracketing across 12 $(p,j)$ families, coarse ceiling tolerance across 12 families, and the two-term $O(k^{2-2p})$ expansion at $p=2$. Using standard IEEE-754 floating-point RK4 integration, `code/verify.py` also checks: (2) 7,960 interior points of Theorem \ref{thm:domination} across $p\in\{1.5,2,3,4\}$ and $j\in\{2,3\}$ (maximum quotient $0.99999999\le 1$); (3) RK4 barrier shooting split cleanly at the discontinuity interface $x=b_H$ for $p=3,\alpha=1,k=4$, where $(H, b_H, \lambda_2)$ climbs monotonically from $(500, 0.852448, 552.7603)$ through $(2000, 0.790483, 2038.5516)$ and $(10000, 0.748479, 3160.2357)$ to $(25000, 0.733043, 3198.1057) < 3212.4906$ as $b_H\to b_*=0.689936$; and (4) 24 generated nonnegative potential profiles across $p\in\{1.5,2,3,4\}$ and $j\in\{2,3\}$ (48 eigenvalue-ratio evaluations) with zero violations (maximum ratio $\lambda_j/\lambda_j^{\sup} = 0.999894$).

# Concluding remarks {#sec.concluding}

For the one-dimensional $p$-Laplacian on $[0,1]$ with Dirichlet left boundary condition and positive repulsive Robin parameter $\alpha>0$, the endpoint phase enters the second quadrant $(\pi_p/2,\pi_p)$, invalidating first-quadrant sine-chord bounds. The reflected $p$-sine domination lemma of Theorem \ref{thm:domination} restores sharp control across the full interval $[0,j\pi_p/r]$ for every $p>1$ and $r\ge j\ge 2$. Together with integrable $p$-Prüfer phase comparison and autonomous first-integral barrier asymptotics, this determines the exact fixed-ground conditional curve $L\,r_*(k;\alpha,p,j)^p$ above the free ground threshold $\lambda_1(0;\alpha,p)$ (unattained in $L^1_+([0,1])$, with unique equality at $V\equiv 0$ when $L=\lambda_1(0;\alpha,p)$) and its strict monotonicity in $k$ and $\alpha$. As $k\to\infty$, the fixed-ground bound $L\,r_*(k)^p$ diverges with $L$, while the sharp conditional ratio ceiling $r_*(k)^p$ climbs strictly toward $(2j-1)^p$ at rate $O(k^{1-p})$ (with remainder $O(k^{2-2p})$ in $r_*$), yielding the unrestricted ratio supremum $(2j-1)^p$ for every finite $\alpha\ge 0$ and a discontinuous drop to $j^p$ at the Dirichlet limit $\alpha=\infty$. Higher-dimensional domains, attractive Robin parameters ($\alpha<0$), and indefinite potentials lie outside the scope of this work.

# Code and data {#sec.code}

The release archive contains the Lean 4 proof library and `Challenge.lean` in `lean/`, the 50-digit `mpmath` and IEEE-754 RK4 verification and figure scripts (`code/verify.py`, `code/make_figures.py`, `code/common.py`), the zero-libm C99 rational certifier (`code/certify_plap_dr.c`, `code/build_c99.sh`), archived verification receipts in `results/`, the three figures in `figures/`, and a companion introduction in `intro/intro.md`. `make check` runs the Python suite, `make c99` runs the `-O0 == -O2 == UBSan` and `--selftest` C99 checks, `make figures` regenerates the plots, and `make lean` builds the Lean project.

The code and data are archived at https://github.com/mik-tf/repulsive-plaplacian-dirichlet-robin-conditional-curve (DOI: 10.5281/zenodo.25822569).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Árpád Elbert, whose foundational analysis of half-linear differential equations and generalized trigonometric functions in *Qualitative Theory of Differential Equations*, Vol. I, II [Elb79], is the starting point of the Prüfer-phase formulation on which this paper builds.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AB89]** M. S. Ashbaugh, R. D. Benguria, *Optimal lower bound for the gap between the first two eigenvalues of one-dimensional Schrödinger operators with symmetric single-well potentials*, Proc. Amer. Math. Soc. **105** (1989), no. 2, 419-424, doi:10.2307/2046959.
- **[BD03]** P. Binding, P. Drábek, *Sturm-Liouville theory for the $p$-Laplacian*, Studia Sci. Math. Hungar. **40** (2003), no. 4, 373-396, doi:10.1556/SScMath.40.2003.4.1.
- **[CLLW13]** C.-Z. Chen, C. K. Law, W.-C. Lian, W.-C. Wang, *Optimal upper bounds for the eigenvalue ratios of one-dimensional $p$-Laplacian*, Proc. Amer. Math. Soc. **141** (2013), no. 3, 883-893, doi:10.1090/S0002-9939-2012-11365-6.
- **[DM91]** M. A. del Pino, R. F. Manásevich, *Global bifurcation from the eigenvalues of the $p$-Laplacian*, J. Differential Equations **92** (1991), no. 2, 226-251, doi:10.1016/0022-0396(91)90048-E.
- **[Elb79]** Á. Elbert, *A half-linear second order differential equation*, Qualitative Theory of Differential Equations, Vol. I, II (Szeged, 1979), Colloq. Math. Soc. János Bolyai **30**, North-Holland, Amsterdam, 1981, 153-180.
- **[HB26]** J. Hedhly, W. Bouazizi, *The eigenvalue ratios and eigenvalue gaps of one-dimensional $p$-Laplacian problems*, Math. Nachr. (2026), doi:10.1002/mana.70320.
