---
title: "How Steep Can Higher Tones Climb Above a Fixed Ground State? Nonlinear Strings with a Clamped End, Repulsive Spring, and Nonnegative Stiffness"
description: "A plain-language introduction to eigenvalue ratio bounds for the nonlinear 1D p-Laplacian on an interval with one clamped end and one spring-loaded repulsive end."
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
header_title: "How steep can higher tones climb?"
---

**Abstract.** Picture a nonlinear vibrating string fixed at one end and attached to a boundary spring at the other, resting against a nonnegative background stiffness profile. Suppose you hold the lowest variational eigenvalue fixed above the free unperturbed threshold, and ask how high the second or any integer $j$-th eigenvalue ($j\ge 2$) can sit. When the boundary spring pulls inward (attractive), standard sine-chord bounds apply directly. When the boundary term is repulsive ($\alpha>0$), the fundamental wave finishes past its peak in the falling second quadrant, where simple chord bounds fail. This text explains how a reflected sine bound resolves that quadrant across every nonlinearity exponent $p>1$, yielding an exact curve for the highest possible higher mode above the free ground threshold and explaining why combining tall left barriers with high ground energy pushes the ratio toward $(2j-1)^p$ before dropping sharply to $j^p$ at the Dirichlet limit. It accompanies a research paper that contains the complete proofs.

**Keywords.** $p$-Laplacian, eigenvalue ratios, vibrating strings, Robin boundary condition, Prüfer phase.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822569](https://doi.org/10.5281/zenodo.25822569). This text is licensed under CC BY 4.0.*

# Fixed at one end, spring-loaded at the other {#sec.spring}

A classical taut string on $[0,1]$ has linear restoring force ($p=2$), where variational eigenvalues correspond to squared natural frequencies. When the tension depends nonlinearly on slope through power $p>1$, the standing waves obey the one-dimensional $p$-Laplacian equation with a background potential $V(x)\ge 0$. Fixing the left endpoint ($u(0)=0$) pins that displacement at zero while leaving its slope $u'(0)$ free, while a repulsive Robin condition at the right endpoint adds a positive boundary penalty $\alpha|u(1)|^p$ ($\alpha>0$) to the energy quotient.

The boundary value problem admits an unbounded sequence of variational eigenvalues $\lambda_1 < \lambda_2 < \dots < \lambda_j < \dots$; for each integer $j\ge 2$, the $j$-th eigenfunction (mode) has eigenvalue $\lambda_j$ and crosses zero $j-1$ times inside $(0,1)$. A natural inverse question asks: if we hold the ground eigenvalue $\lambda_1=L$ fixed above the unperturbed free threshold $\lambda_1(0)$ and place any nonnegative potential $V(x)\ge 0$ along the interval, how high can $\lambda_j$ be pushed?

# Why the second quadrant breaks simple bounds {#sec.quadrant}

For a free string ($V=0$), standing waves are built from the generalized sine function $\sin_p(x)$ of half-period $\pi_p$, following Elbert [Elb79]. At $p=2$, $\sin_2(x)=\sin(x)$ and $\pi_2=\pi$. Writing any positive eigenvalue in wavenumber coordinates $\lambda=(p-1)k^p$ ($k>0$), a classic tool tracks the wave's angle (Prüfer phase) $\theta(x)$, which starts at $\theta(0)=0$ and moves forward at rate $k$ minus a drag proportional to $V(x)|\sin_p(\theta(x))|^p$ (which can reverse the phase locally where $V(x)$ is large).

When the right end is clamped ($u(1)=0$), $\theta_1$ ends at $\pi_p$. When the right end is free ($\alpha=0$), $\theta_1$ stops at the peak $\pi_p/2$. A repulsive Robin condition ($\alpha>0$) places the endpoint angle $\theta_1(1)=F(k):=\pi_p-\arctan_p(k/\alpha^{1/(p-1)})$ strictly in the second quadrant $(\pi_p/2,\pi_p)$, past the peak of $\sin_p$. Earlier comparison arguments relied on $\sin_p(rx)\le r\sin_p(x)$ inside the first quadrant $[0,\pi_p/2]$, which can fail near $\pi_p$ for noninteger scales $r$.

The paper closes this gap with a reflected domination bound: measuring distance on $[0,\pi_p]$ to the nearest zero of $\sin_p$ by $d(x)=\min(x,\pi_p-x)$ and periodic distance to multiples of $\pi_p$ by $d_{\mathrm{per}}(t)=\min_{m\in\mathbb Z}|t-m\pi_p|$, any real scale $r\ge j\ge 2$ (for integer $j\ge 2$) satisfies $d_{\mathrm{per}}(rx)\le r\,d(x)$ on the entire range $[0, j\pi_p/r]$. Concavity of $\sin_p$ on $[0,\pi_p/2]$ then forces $|\sin_p(rx)|\le r\sin_p(x)$ throughout the repulsive band, as shown in Figure \ref{fig:intro_dom}.

![Reflected $p$-sine domination for $p=3$, $j=2$, and $r=2.6$. Left: $|\sin_3(rx)|$ (orange) remains strictly below $r\sin_3(x)$ (blue) across the shaded second-quadrant repulsive band $(\pi_3/2, j\pi_3/r]$. Right: the reflected sawtooth distance inequality driving the proof.\label{fig:intro_dom}](../figures/fig1_reflected_domination.png){width=90%}

<!-- audio-description
Figure 1 shows two side-by-side plots for p=3, j=2, r=2.6 against x/pi_3 in [0, 1]. Left panel: blue curve r*sin_3(x) rises to 2.6 at 0.5 and descends to 0 at 1.0, staying at or above the orange two-lobe curve |sin_3(rx)| (and strictly above on (0, j/r]), which terminates at j/r=0.769; light-blue shading highlights the repulsive band (0.5, j/r]. Right panel: blue tent r*d(x)/pi_3 coincides with the green periodic distance sawtooth d_per(rx)/pi_3 on the initial interval 0 <= x/pi_3 <= 1/(2r) = 0.1923 and stays strictly above it on (1/(2r), j/r].
-->

Notice how the second-quadrant shading highlights exactly where classical first-quadrant concavity alone would fail, while the folded distance envelope controls the scaled wave all the way to the cutoff.

# Pushing a wall from the left {#sec.wall}

Armed with reflected domination, comparing $r\theta_1(x)$ against $\theta_j(x)$ shows that for any fixed ground eigenvalue $\lambda_1=(p-1)k^p > \lambda_1(0)$ (that is, $V\not\equiv 0$), every nonnegative potential satisfies $\lambda_j < \lambda_1\, r_*(k)^p$, where $r_*(k)\in(j, 2j-1)$ solves
$$r\,F(k) = (j-1)\pi_p + F(rk),$$
while at the free threshold $\lambda_1=\lambda_1(0)$ ($V\equiv 0$), equality $\lambda_j(0)=\lambda_1(0)\,r_*(k_{1,0})^p$ holds (with $k_{1,0}=F(k_{1,0})$). For $\lambda_1>\lambda_1(0)$, no integrable potential attains the ceiling, because any nonzero $V$ loses strict phase drift where the wave is nonzero. Yet one can come arbitrarily close by concentrating $V$ into a tall flat barrier $H\mathbf{1}_{[0,b_H]}$ on the left.

As $H$ grows, the wave is expelled from $[0,b_H]$ and approaches the surviving free interval of asymptotic length $\ell = F(k)/k < 1$ (specifically $(F(k)-\theta_1(b_H))/k$ at finite $H$). Rescaling that free interval to unit length replaces the physical Robin coefficient $\alpha$ by the smaller dimensionless coefficient $\alpha\,\ell^{p-1}<\alpha$, reducing the relative boundary penalty and driving higher modes toward the Neumann-like limit on the compressed interval. At any fixed $k$, $\alpha\,\ell^{p-1}$ remains strictly positive, so approaching $(2j-1)^p$ also requires $k\to\infty$. Writing $k_1 := (\lambda_1/(p-1))^{1/p}$ for the ground wavenumber and $L_2^{\sup} := 128\,r_*(4;1,3,2)^3$ at $\lambda_1=128$, Figure \ref{fig:intro_bar} confirms this for $p=3$, $\alpha=1$, and $j=2$: as $H$ rises from $700$ to $40000$, $\lambda_2$ climbs monotonically from $749.31$ to $3204.94$ toward $L_2^{\sup}=3212.49$ (within an $O(H^{-1/3})$ gap), while all 24 sampled nonnegative potentials spanning approximately $\lambda_1\in[6.558,84.135]$ above $\lambda_1(0)\approx 5.8095$ (with ratios spanning approximately $[1.8314, 23.0412]$) lie strictly beneath $r_*(k_1)^3$.

![Convergence of left barrier potentials and sampled ratios for $p=3$, $\alpha=1$, $j=2$. Left: tuned barriers at $\lambda_1=128$ climb monotonically toward $L_2^{\sup}=3212.49$ against $H^{-1/3}$. Right: all 24 sampled potential profiles lie strictly beneath the conditional curve $r_*(k_1)^3$ (inset resolves the near-coincident pair around $\lambda_1\approx 25.5$).\label{fig:intro_bar}](../figures/fig3_barrier_convergence.png){width=90%}

<!-- audio-description
Figure 2 has two panels for p=3, alpha=1, j=2. Left panel plots lambda_2 against H^{-1/3}, showing six blue dots rising monotonically and nonlinearly from 749.31 to 3204.94 toward the orange star at L_2^sup=3212.49 on the vertical axis. Right panel plots lambda_2/lambda_1 against lambda_1 from 4.65 to 135, showing the solid orange conditional curve rising toward the dashed ceiling 27 while all 24 blue scatter points (ratios spanning approximately 1.8314 to 23.0412 over lambda_1 from 6.558 to 84.135, with a zoom inset separating the close points at lambda_1 = 25.31 and 25.75) are visibly plotted strictly underneath it.
-->

Across all twenty-four test potentials, every ratio stays strictly beneath the conditional curve while tuned left barriers trace out the upper envelope.

# The jump at an infinitely stiff wall {#sec.jump}

As the fixed ground wavenumber $k$ increases, the endpoint phase $F(k)$ drops toward $\pi_p/2$, so $r_*(k)$ climbs strictly toward $2j-1$. For $\alpha=0$, $V\equiv 0$ already realizes $(2j-1)^p$; for any finite positive $\alpha>0$, choosing a sequence $k_n\to\infty$ and then tall left barriers with height $H_n$ sufficiently large drives $\lambda_j/\lambda_1$ arbitrarily close to $(2j-1)^p$ (for example $3^3=27$ when $p=3, j=2$). At the exact Dirichlet limit ($\alpha=\infty$), however, the endpoint phase stays pinned at $\pi_p$, collapsing the ratio ceiling discontinuously down to $j^p$ ($2^3=8$ at $p=3, j=2$).

# Scope and verification {#sec.scope}

The theorem covers all exponents $p\in(1,\infty)$, nonnegative potentials $V\in L^1_+([0,1])$, and positive Robin parameters $\alpha>0$. Higher-dimensional domains, attractive negative $\alpha$, and sign-changing potentials lie outside the scope of this work.

The full proofs appear in the companion research paper. Six abstract structural lemmas (reflected chord domination, Prüfer drift comparison, and existence, monotonicity, and limit behavior of $r_*$) are proved without `sorry` in `lean/RepulsivePLaplacian/Basic.lean` and signature-matched against the compact statement-only boundary file `lean/Challenge.lean`, paired with a pure-integer C99 interval certificate, 50-digit `mpmath` root checks, and IEEE-754 RK4 shooting checks.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Árpád Elbert, whose foundational analysis of half-linear differential equations in *Qualitative Theory of Differential Equations*, Vol. I, II, led us to the Prüfer-phase framework on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Reflected p-Sine Domination and Sharp Conditional Eigenvalue Ratio Curves for the Repulsive Dirichlet-Robin 1D p-Laplacian with Nonnegative Potentials*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same bundle as this text). It contains the exact statements, the proofs, the Lean 4 project, the C99 certifier, and the verification scripts.

# References {#sec.refs .unnumbered}

- **[Elb79]** Á. Elbert, *A half-linear second order differential equation*, Qualitative Theory of Differential Equations, Vol. I, II (Szeged, 1979), Colloq. Math. Soc. János Bolyai **30**, North-Holland, Amsterdam, 1981, 153-180.
